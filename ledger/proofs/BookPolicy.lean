import BookHistory

/-! The stored fee entry and the schedule seen by admission. Distinguish
    an absent row inheriting the prior from an occupied settings key. -/
namespace XRPL.BookPolicy
open SHAMap (Key Tree Blob lookup)
open SHAHalf (hash)
open Book (State Trace)
open LedgerPayment (Config modern smart)
open FeeSettings (Schedule)
open Validation (fees)
open BookChain (Path Batch Output parents)
open Record (Mark)
open Finality (Header)
open BookClose (Result)

noncomputable def entry (t : Tree) := lookup (FeeSettings.key hash) 0 t

def Separate (par : Header) :=
  SkipEntry.recentKey hash ≠ FeeSettings.key hash ∧
  (par.seq.val % 256 = 0 → SkipEntry.historyKey hash par.seq.val ≠ FeeSettings.key hash)

def Clear (par : Header) (ds : List Output) := ∀ h ∈ parents par ds, Separate h

variable {n : Nat} {c : Config} {par p : Header} {s v : State}
    {t w tx : Tree} {xs : Batch} {ms : List Mark} {q : Schedule} {bs : Blob}
    {clock : Seal.Timing} {drops : Fin (256^8)} {old hist : Option SkipEntry.Row}
    {b : Seal.Block} {batches : List Batch} {ds : List Output} {r : FeeSettings.Row}

theorem tag (r : FeeSettings.Row) : (FeeSettings.encode r)[2]? = some 115 := by
  cases r <;> rfl

theorem disjoint (r : FeeSettings.Row) :
    RootCodec.decode (FeeSettings.encode r) = none := by
  cases eq : RootCodec.decode (FeeSettings.encode r) with
  | none => rfl
  | some a =>
    have bad := congrArg (fun x => x[2]?) (RootCodec.decode_iff.mp eq).2
    simp only [tag] at bad
    change (some 115 : Option (Fin 256)) = some 97 at bad
    contradiction

theorem different (r : FeeSettings.Row) (a : SkipEntry.Row) :
    FeeSettings.encode r ≠ SkipEntry.encode a := by
  intro eq
  have bad := congrArg (fun x => x[2]?) eq
  simp only [tag] at bad
  change (some 115 : Option (Fin 256)) = some 104 at bad
  contradiction

theorem resolved (ok : fees c t = some q) :
    (entry t = none ∧ q = c.prior) ∨
    ∃ r, FeeSettings.Valid r ∧ entry t = some (FeeSettings.encode r) ∧
      FeeSettings.setup (modern c) (smart c) c.prior (some (FeeSettings.fields r)) = some q := by
  rw [fees,TreeUpdate.get_eq] at ok
  unfold entry
  cases hit : lookup (FeeSettings.key hash) 0 t with
  | none =>
    rw [hit] at ok
    exact .inl ⟨rfl,(Option.some.inj ok).symm⟩
  | some a =>
    rw [hit] at ok
    obtain ⟨r,decoded,setup⟩ := Option.bind_eq_some.mp ok
    obtain ⟨valid,eq⟩ := FeeSettings.decode_iff.mp decoded
    exact .inr ⟨_,valid,congrArg some eq,setup⟩

theorem hidden (ok : fees c t = some q) : RootView.read t (FeeSettings.key hash) = none := by
  rw [RootView.read]
  rcases resolved ok with ⟨absent,_⟩|⟨r,_,got,_⟩
  · rw [← entry,absent]; rfl
  rw [← entry,got]
  exact disjoint r

theorem schedule (eq : entry w = entry t) (cfg : Config) : fees cfg w = fees cfg t := by
  rw [fees,fees,TreeUpdate.get_eq,TreeUpdate.get_eq]
  unfold entry at eq
  rw [eq]

theorem loaded (tr : Trace n c par s xs ms v) (nonempty : xs ≠ []) :
    ∃ q f, fees c s.tree = some q ∧ FeeSettings.policyFees q = some f := by
  cases tr with
  | nil => contradiction
  | cons h _ =>
    obtain ⟨f,_,_,_,_,ready,_⟩ := h
    obtain ⟨q,seen,charged⟩ := Validation.fee_iff.mp ready.fee
    exact ⟨q,f,seen,charged⟩

theorem trace (tr : Trace n c par s xs ms v) : entry v.tree = entry s.tree := by
  by_cases empty : xs = []
  · subst xs
    cases tr
    rfl
  obtain ⟨_,_,read,_⟩ := loaded tr empty
  exact BookBalance.unrecognized tr (hidden read)

theorem stable (tr : Trace n c par s xs ms v) :
    fees c v.tree = fees c s.tree := schedule (trace tr) c

theorem available (tr : Trace n c par s xs ms v) (nonempty : xs ≠ []) :
    ∃ q f, fees c s.tree = some q ∧ fees c v.tree = some q ∧
      FeeSettings.policyFees q = some f ∧
      ∀ a : RootCodec.Row, StoredPolicy.reserve f a = q.reserve + q.increment * (a.owners : Int) := by
  obtain ⟨q,f,seen,adapt⟩ := loaded tr nonempty
  exact ⟨q,f,seen,(stable tr).trans seen,adapt,FeeSettings.account_reserve adapt⟩

theorem every_prefix (tr : Trace n c par s xs ms v) (nonempty : xs ≠ []) :
    ∃ q f, ∀ {u ys hs}, Trace n c par s ys hs u →
      fees c u.tree = some q ∧
      FeeSettings.read hash u.tree (modern c) (smart c) c.prior = some f := by
  obtain ⟨q,f,seen,adapt⟩ := loaded tr nonempty
  refine ⟨q,f,?_⟩
  intro u ys hs pre
  have same := (stable pre).trans seen
  exact ⟨same,Validation.fee_iff.mpr ⟨_,same,adapt⟩⟩

theorem separate_iff (par : Header) (old hist : Option SkipEntry.Row) :
    Separate par ↔ ∀ ed ∈ SkipClose.plan hash par old hist, ed.key ≠ FeeSettings.key hash := by
  by_cases due : par.seq.val % 256 = 0
  · simp [Separate,SkipClose.plan,SkipEntry.edits,due,SkipEntry.write_key,and_comm]
  simp [Separate,SkipClose.plan,SkipEntry.edits,due,SkipEntry.write_key]

theorem stored (res : Result par clock t tx drops old hist b)
    (seen : entry t = some (FeeSettings.encode r)) : Separate par := by
  apply (separate_iff par old hist).mpr
  intro ed mem same
  obtain ⟨a,prior⟩ := (PayMaintenance.known mem (HistoryPayment.present res.loaded)).1
  rw [same,← entry,seen] at prior
  cases a with
  | none => contradiction
  | some z => exact different r z (Option.some.inj prior)

theorem close (res : Result par clock t tx drops old hist b) (sep : Separate par) :
    entry b.state.tree = entry t :=
  res.frame _ ((separate_iff ..).mp sep)

theorem close_row (res : Result par clock t tx drops old hist b)
    (seen : entry t = some (FeeSettings.encode r)) :
    entry b.state.tree = some (FeeSettings.encode r) := (close res (stored res seen)).trans seen

theorem overwritten (res : Result par clock t tx drops old hist b) (same : ¬Separate par) :
    ∃ a, entry b.state.tree = some (SkipEntry.encode a) := by
  have affected : ∃ ed ∈ SkipClose.plan hash par old hist, ed.key = FeeSettings.key hash := by
    apply Classical.byContradiction
    intro no
    exact same ((separate_iff ..).mpr (fun ed mem eq => no ⟨ed,mem,eq⟩))
  obtain ⟨ed,mem,eq⟩ := affected
  obtain ⟨a,written⟩ := (PayMaintenance.known mem (HistoryPayment.present res.loaded)).2
  have found := (res.edits ed mem).1.trans written
  rw [eq] at found
  exact ⟨a,found⟩

theorem unreadable {a : SkipEntry.Row} (seen : entry t = some (SkipEntry.encode a))
    (cfg : Config) : fees cfg t = none := by
  cases ok : fees cfg t with
  | none => rfl
  | some s =>
    rcases resolved ok with ⟨no,_⟩|⟨r,_,yes,_⟩
    · rw [seen] at no; contradiction
    exact False.elim (different r a (Option.some.inj (yes.symm.trans seen)))

theorem close_iff (res : Result par clock t tx drops old hist b) (ok : fees c t = some q) :
    fees c b.state.tree = some q ↔ Separate par := by
  constructor
  · intro hit
    apply Classical.byContradiction
    intro fail
    obtain ⟨_,skip⟩ := overwritten res fail
    rw [unreadable skip] at hit
    contradiction
  exact fun sep => (schedule (close res sep) c).trans ok

theorem child (tr : Trace n c par s xs ms v)
    (res : Result par clock v.tree tx v.drops old hist b)
    (sep : Separate par) :
    entry b.state.tree = entry s.tree ∧ fees c b.state.tree = fees c s.tree :=
  ⟨(close res sep).trans (trace tr), (schedule (close res sep) c).trans (stable tr)⟩

theorem child_row (tr : Trace n c par s xs ms v)
    (res : Result par clock v.tree tx v.drops old hist b)
    (seen : entry s.tree = some (FeeSettings.encode r)) :
    entry b.state.tree = some (FeeSettings.encode r) ∧ fees c b.state.tree = fees c s.tree :=
  ⟨close_row res ((trace tr).trans seen), (child tr res (stored res ((trace tr).trans seen))).2⟩

theorem path (tr : Path n c par t batches ds p w) (sep : Clear par ds) : entry w = entry t := by
  induction tr with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨_,_,_,_,_,batch,_,res⟩ := h
    exact (ih (fun _ mem => sep _ (List.mem_cons_of_mem _ mem))).trans
      (child batch res (sep _ List.mem_cons_self)).1

theorem path_row (tr : Path n c par t batches ds p w) (seen : entry t = some (FeeSettings.encode r)) :
    Clear par ds ∧ entry w = some (FeeSettings.encode r) ∧ fees c w = fees c t := by
  induction tr with
  | nil => exact ⟨by simp [Clear,parents],seen,rfl⟩
  | cons h _ ih =>
    obtain ⟨_,_,_,_,_,batch,_,res⟩ := h
    have first := stored res ((trace batch).trans seen)
    obtain ⟨tail,final,eq⟩ := ih (close_row res ((trace batch).trans seen))
    exact ⟨by simpa only [Clear,parents,List.forall_mem_cons] using And.intro first tail,
      final,eq.trans (child batch res first).2⟩

theorem ends_defined (tr : Path n c par t batches ds p w) (ok : fees c w = some q) :
    Clear par ds ∧ entry w = entry t ∧ fees c t = some q := by
  induction tr with
  | nil => exact ⟨by simp [Clear,parents],rfl,ok⟩
  | cons h _ ih =>
    obtain ⟨_,_,_,_,_,batch,_,res⟩ := h
    obtain ⟨tail,final,mid⟩ := ih ok
    have first := Classical.byContradiction (fun fail => by
      obtain ⟨_,skip⟩ := overwritten res fail
      rw [unreadable skip] at mid
      contradiction)
    have step := child batch res first
    exact ⟨by simpa only [Clear,parents,List.forall_mem_cons] using And.intro first tail,
      final.trans step.1,step.2.symm.trans mid⟩

theorem exact_iff (tr : Path n c par t batches ds p w) :
    fees c w = some q ↔ Clear par ds ∧ fees c t = some q := by
  constructor
  · intro ok
    obtain ⟨clear,_,initial⟩ := ends_defined tr ok
    exact ⟨clear,initial⟩
  rintro ⟨clear,ok⟩
  exact (schedule (path tr clear) c).trans ok

theorem inherited (tr : Path n c par t batches ds p w) (absent : entry t = none) :
    (Clear par ds ∧ entry w = none ∧ fees c w = some c.prior) ∨
    (¬Clear par ds ∧ entry w ≠ none ∧ fees c w = none) := by
  have fallback {u : Tree} (missing : entry u = none) : fees c u = some c.prior := by
    rw [fees,TreeUpdate.get_eq,← entry,missing]
  by_cases ok : Clear par ds
  · have final := (path tr ok).trans absent
    exact .inl ⟨ok,final,fallback final⟩
  have failed : fees c w = none := by
    cases eq : fees c w with
    | none => rfl
    | some s => exact False.elim (ok ((exact_iff tr).mp eq).1)
  exact .inr ⟨ok,fun empty => Option.noConfusion ((fallback empty).symm.trans failed),failed⟩

theorem reused {rest : List Batch} {outs : List Output} {hdr : Header} {u : Tree}
    (tr : Path n c par t batches ds p w)
    (more : Path n c p w rest outs hdr u) (nonempty : rest.flatten ≠ []) :
    Clear par ds ∧ entry w = entry t ∧
    ∃ q f, fees c t = some q ∧ fees c w = some q ∧ FeeSettings.policyFees q = some f := by
  suffices ready : ∃ q f, fees c w = some q ∧ FeeSettings.policyFees q = some f by
    obtain ⟨sched,f,ok,cost⟩ := ready
    obtain ⟨clear,eq,initial⟩ := ends_defined tr ok
    exact ⟨clear,eq,sched,f,initial,ok,cost⟩
  clear tr
  induction more with
  | nil => contradiction
  | @cons par t xs ms b rest ds p w h tail ih =>
    obtain ⟨_,_,_,_,_,batch,_,res⟩ := h
    by_cases empty : xs = []
    · obtain ⟨sched,f,good,adapt⟩ := ih (by simpa [empty] using nonempty)
      have sep := Classical.byContradiction (fun fail => by
        obtain ⟨_,skip⟩ := overwritten res fail
        rw [unreadable skip] at good
        contradiction)
      exact ⟨sched,f,(child batch res sep).2.symm.trans good,adapt⟩
    exact loaded batch empty

theorem repeated (x sm : Bool) (prior : Schedule)
    (valid : FeeSettings.Valid r)
    (ok : FeeSettings.setup x sm prior (some (FeeSettings.fields r)) = some q) :
    FeeSettings.setup x sm q (some (FeeSettings.fields r)) = some q := by
  cases r with
  | blank =>
    rw [FeeSettings.blank] at ok ⊢
    rw [← Option.some.inj ok]
    cases sm <;> rfl
  | legacy b a i =>
    rw [FeeSettings.legacy valid] at ok ⊢
    rw [← Option.some.inj ok]
    cases sm <;> rfl
  | drops b a i =>
    rw [FeeSettings.drops] at ok ⊢
    split at ok
    · rename_i yes
      rw [if_pos yes,← Option.some.inj ok]
      cases sm <;> rfl
    contradiction

theorem reload (ok : fees c t = some q) (same : entry w = entry t) :
    fees {c with prior := q} w = some q := by
  rw [schedule same,fees,TreeUpdate.get_eq,← entry]
  rcases resolved ok with ⟨missing,_⟩|⟨r,valid,read,setup⟩
  · rw [missing]
  rw [read]
  simp only [Option.bind_eq_bind,FeeSettings.decode_encode valid,Option.some_bind]
  exact repeated _ _ _ valid setup

theorem carry (tr : Path n c par t batches ds p w) (ok : fees c t = some q)
    (clear : Clear par ds) :
    fees c w = some q ∧ fees {c with prior := q} w = some q :=
  ⟨(exact_iff tr).mpr ⟨clear,ok⟩,reload ok (path tr clear)⟩

end XRPL.BookPolicy
