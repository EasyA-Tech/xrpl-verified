import RootReplay

/-! Reconstruct an actual Record.Log with generated body bytes. The scheduling
    pass needs only flags and signed packets in this bounded profile. -/
namespace XRPL.RootLog
open SHAMap Pipeline Settlement RootView RootReplay Record
open scoped Classical
noncomputable section

def placeholder (item : Closure.Item) : Candidate := ⟨item.bytes,item.observations,[],[]⟩

def Small (xs : List Candidate) : Prop := ∀ x ∈ xs, (observations x).firstLarge = false

theorem placeholders (items : List Closure.Item) : Small (items.map placeholder) := by
  intro x hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  rfl

def hydrate (x : Candidate) (z : Mark) : Candidate := {x with original := z.body}

variable {e : Policy} {h : Hash} {height : Nat} {rs : List Receipt}
   {s u : State} {t : Tree} {ms ys : List Mark} {xs : List Candidate}
   {x : Candidate} {z : Mark} {items : List Closure.Item}

theorem measurements (small : (observations x).firstLarge = false) (gen : Produced z) :
    observations (hydrate x z) = observations x ∧
    Metadata.selectedNodes (hydrate x z).original (hydrate x z).retry = z.body := by
  obtain ⟨lo,hi⟩ := bounded gen
  have full : ¬918733 < z.body.length := by omega
  have short : ¬918733 < x.original.length := by simpa [observations,Metadata.measure] using small
  simp [observations,hydrate,Metadata.measure,Metadata.selectedNodes,full,short]

theorem no_size_code (l : Routing.Local) (f : Routing.Flags)
    (small : f.firstLarge = false) : (Routing.contractCode l f).toNat ≠ 145 := by
  simp only [Routing.contractCode,small,Bool.false_eq_true,if_false]
  repeat' first | split | decide | cases l

theorem no_oversize (log : Log e s xs ms u) (small : Small xs) :
    ∀ z ∈ ms, z.code ≠ 145 := by
  induction log with
  | nil => simp
  | skip _ _ ih => exact ih (fun _ hk => small _ (List.mem_cons_of_mem _ hk))
  | keep _ _ _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|mem
    · exact no_size_code _ _ (small _ List.mem_cons_self)
    exact ih (fun _ hk => small _ (List.mem_cons_of_mem _ hk)) _ mem

theorem replace (log : Log e s xs ms u) (small : Small xs)
    (same : ys.map Mark.receipt = ms.map Mark.receipt)
    (paired : ∀ y ∈ ys, Produced y ∧ ∀ z ∈ ms, y.receipt = z.receipt → y.code = z.code) :
    ∃ data, Log e s data ys u ∧ data.map item = xs.map item ∧ Small data := by
  induction log generalizing ys with
  | nil =>
    simp only [List.map_nil,List.map_eq_nil_iff] at same
    subst ys
    exact ⟨[],.nil _,rfl,small⟩
  | @skip s x xs ms t code n hd _ ih =>
    obtain ⟨rest,tail,eq,sz⟩ := ih (fun _ hk => small _ (List.mem_cons_of_mem _ hk)) same paired
    refine ⟨x::rest,.skip hd tail,by rw [List.map_cons,List.map_cons,eq],?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|mem
    · exact small _ List.mem_cons_self
    exact sz _ mem
  | @keep s x xs ms t u p a b r inputs taken _ ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at same
      obtain ⟨gen,eq⟩ := paired y List.mem_cons_self
      obtain ⟨measure,body⟩ := measurements (small _ List.mem_cons_self) gen
      have label := eq _ List.mem_cons_self same.1
      have rr : y.receipt = r := same.1
      have markEq : mark (hydrate x y) (Routing.localResult e s p a b) r = y := by
        rw [mark,body,measure]
        change y.code = (Routing.contractCode _ _).toNat at label
        rw [← label,← rr]
      obtain ⟨rest,tail,ident,sz⟩ := ih (fun _ hk => small _ (List.mem_cons_of_mem _ hk)) same.2
        (fun j hj => ⟨(paired j (List.mem_cons_of_mem _ hj)).1,
          fun l hl => (paired j (List.mem_cons_of_mem _ hj)).2 l (List.mem_cons_of_mem _ hl)⟩)
      refine ⟨hydrate x y :: rest,?_,?_,?_⟩
      · have kept := Log.keep (x := hydrate x y) (r := r) inputs (by rw [measure]; exact taken) tail
        rw [markEq] at kept
        exact kept
      · rw [List.map_cons,List.map_cons,ident,item,measure]
        rfl
      intro j hj
      rcases List.mem_cons.mp hj with rfl|mem
      · rw [measure]
        exact small _ List.mem_cons_self
      exact sz _ mem

/-- The bodies generated from the changing account tree can be used for
    dispatch without changing any scheduling observation or applied label. -/
theorem from_schedule (codec : CodecOK e) (width : height < 2^32)
    (m : Mirror e h height rs s t) (small : Small xs)
    (hr : Closure.run e s (xs.map item) = some (rs,u)) :
    ∃ code data ms v, Trace e h height code rs t rs u ms v ∧
      Log e s data ms u ∧ data.map item = xs.map item ∧ Small data := by
  obtain ⟨old,log,rfl⟩ := supported codec m.abstractOk hr
  have info := Closure.checked codec m.abstractOk hr
  obtain ⟨ms,v,tr⟩ := trace codec width m (fun _ mem => mem) info.chain (result old)
  have same : ∀ y ∈ ms, Produced y ∧ ∀ z ∈ old, y.receipt = z.receipt → y.code = z.code := by
    intro y hy
    obtain ⟨label,gen⟩ := tr.generated y hy
    refine ⟨gen,?_⟩
    intro z hz eq
    rw [label,eq,result,found info.distinct hz]
  obtain ⟨data,fresh,unchanged,sz⟩ := replace log small tr.receipts same
  exact ⟨_,data,ms,v,tr,fresh,unchanged,sz⟩

end
end XRPL.RootLog
