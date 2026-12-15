import BridgePost

/-! Characterize the writes to an ordinary claim slot and native balances,
    including the outer transaction result after a soft payment failure. -/
namespace XRPL.BridgeStep
open BridgeManual (Context)
open BridgeIDs (Step Edit Claim update)
open BridgePost (Ledger Outcome manual automatic consume retain reject)
open BridgeFinalize (Input run ter Covers)
open BridgeTransfer (total drops)

variable {c : Context} {s : Ledger} {x : BridgeManual.Request} {a : BridgeAuto.Request}
    {p : BridgeAuto.Proof} {id : Nat} {v : BridgeAuto.Ready} {i : Input} {o : Outcome}

structure Correct (c : Context) (s : Ledger) (id : Nat) (o : Outcome) : Prop where
  effect : Step s.ids o.edit o.ledger.ids
  kind : o.edit = .skip ∨ o.edit = .amend id ∨ o.edit = .consume id
  rolled : o.code ≠ 0 → o.ledger = s ∧ o.edit = .skip
  paid : ∀ i, o.paid = some i → ter (run c.transfer s.balances i) = 0 ∧
    o = consume s id (run c.transfer s.balances i).accounts i
  idle : o.paid = none → o.ledger.balances = s.balances ∧ o.edit ≠ .consume id

theorem rejected (code : Int) : Correct c s id (reject s code) :=
  ⟨.skip _,.inl rfl,fun _ => ⟨rfl,rfl⟩,fun _ h => by contradiction,
    fun _ => ⟨rfl,by intro h; contradiction⟩⟩

theorem retained (ok : BridgeAuto.authorize c s.ids a p = .ok v) :
    Correct c s a.id (retain s a.id v) := by
  have info := BridgeAuto.accepted ok
  exact ⟨.amend _ _ _ _ info.1 info.2.2.2.2.2,.inr (.inl rfl),fun h => (h rfl).elim,
    fun _ h => by contradiction,fun _ => ⟨rfl,by intro h; contradiction⟩⟩

theorem posted {row : Claim} (hit : s.ids.slots id = some row)
    (ok : ter (run c.transfer s.balances i) = 0) :
    Correct c s id (consume s id (run c.transfer s.balances i).accounts i) := by
  refine ⟨.consume _ _ _ hit,.inr (.inr rfl),fun h => (h rfl).elim,?_,fun h => by contradiction⟩
  intro j h
  cases Option.some.inj h
  exact ⟨ok,rfl⟩

theorem by_owner (c : Context) (s : Ledger) (x : BridgeManual.Request) :
    Correct c s x.id (manual c s x) := by
  unfold manual
  split
  · exact rejected _
  rename_i v ready
  dsimp only
  split
  · rename_i yes
    exact posted (BridgeManual.origin ready).1 yes
  exact rejected _

theorem by_witness (c : Context) (s : Ledger) (a : BridgeAuto.Request) (p : BridgeAuto.Proof) :
    Correct c s a.id (automatic c s a p) := by
  unfold automatic
  split
  · exact rejected _
  rename_i v good
  split
  · exact retained good
  rename_i i tried
  have ready := BridgeAuto.accepted good
  have mode := BridgePost.ordinary tried
  rw [BridgePost.finish_eq mode.1 mode.2.1 ready.2.2.2.1]
  split
  · rename_i yes; exact posted ready.1 yes
  split
  · exact rejected _
  exact retained good

theorem paid_iff (h : Correct c s id o) : o.edit = .consume id ↔ o.paid.isSome = true := by
  cases hit : o.paid with
  | none => simp [(h.idle hit).2]
  | some i => rw [(h.paid _ hit).2]; simp [consume]

theorem one (h : Correct c s id o) (paid : o.paid = some i) :
    o.code = 0 ∧ o.edit = .consume id ∧ o.ledger.ids.slots id = none ∧
    (∀ k, k ≠ id → o.ledger.ids.slots k = s.ids.slots k) ∧
    (∀ k, drops o.ledger.balances k = drops s.balances k +
      ((if k = i.dst then i.amount else 0) - (if k = i.door then i.amount else 0)) +
      BridgeReward.net i.owner i.share k (run c.transfer s.balances i).events) := by
  obtain ⟨ok,rfl⟩ := h.paid _ paid
  exact ⟨rfl,rfl,BridgeIDs.here ..,fun _ ne => BridgeIDs.away _ _ ne,
    BridgeFinalize.settled ok⟩

theorem conserved {xs : List Nat} (h : Correct c s id o)
    (nd : xs.Nodup) (cover : ∀ i, o.paid = some i → Covers xs i) :
    total o.ledger.balances xs = total s.balances xs := by
  cases hit : o.paid with
  | none => rw [(h.idle hit).1]
  | some i =>
    have all := cover i hit
    rw [(h.paid i hit).2]
    exact BridgeFinalize.funds c.transfer s.balances nd all

theorem untouched (h : Correct c s id o) {k : Nat} (ne : k ≠ id) :
    o.ledger.ids.slots k = s.ids.slots k := by
  have st := h.effect
  have cases' := h.kind
  generalize e : o.edit = ev at st cases'
  generalize u : o.ledger.ids = next at st ⊢
  cases st with
  | skip => rfl
  | allocate => simp at cases'
  | amend j row vs _ _ =>
    have eq : j = id := by simpa using cases'
    subst j; exact BridgeIDs.away _ _ ne
  | consume j row _ =>
    have eq : j = id := by simpa using cases'
    subst j; exact BridgeIDs.away _ _ ne

end XRPL.BridgeStep
