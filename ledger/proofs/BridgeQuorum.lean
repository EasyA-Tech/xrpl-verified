import BridgeOrigin

/-! The counted votes remain bound to the recorded claim id and source
    in either redemption mode, even though those fields are stored separately. -/
namespace XRPL.BridgeQuorum
open BridgeOrigin (Evidence Provides Stored)
open BridgePath (apply Action)
open BridgePost (Ledger Outcome)
open BridgeManual (Context)
open BridgeSetup (Spec door)
open BridgeIDs (Valid)
open BridgeWitness (Vote Env Eligible Quorum Unique selected clean)
open BridgeFinalize (Input)

structure Counted (E : Evidence) (b : Spec) (d : Nat → Except Int Env)
    (id : Nat) (i : Input) (src : Nat) (lock : Bool) (e : Env) (vs : List Vote) : Prop where
  signerList : d i.door = .ok e
  side : i.door = door b (!lock)
  unique : Unique vs
  quorum : Quorum e vs i.rewards
  bound : ∀ z ∈ vs, Eligible e z ∧ E id src z ∧ z.fields.amount = i.amount ∧
    z.fields.locking = lock ∧ z.fields.asset = 0 ∧ z.fields.createReward = none ∧
    (i.bypass = false → z.fields.dst = some i.dst)

def Supported (E : Evidence) (b : Spec) (d : Nat → Except Int Env)
    (id : Nat) (i : Input) := ∃ src lock e vs, Counted E b d id i src lock e vs

variable {c : Context} {s : Ledger} {x : BridgeManual.Request} {a : BridgeAuto.Request}
    {p : BridgeAuto.Proof} {i : Input} {E : Evidence} {b : Spec}
    {action : Action} {id : Nat} {os : List Outcome} {as : List Action}
    {u : Ledger} {o : Outcome}

theorem manual (valid : Valid s.ids) (old : Stored E s.ids)
    (ok : (BridgePost.manual c s x).paid = some i) :
    Supported E c.bridge c.signers x.id i := by
  obtain ⟨v,h,rfl,_⟩ := BridgePost.manual_paid.mp ok
  have ready := BridgeManual.authorize_iff.mpr h
  obtain ⟨e,hit,q⟩ := BridgeManual.authorization ready
  obtain ⟨found,_,direction,_⟩ := BridgeManual.origin ready
  have nd := BridgeWitness.clean_unique e (valid.2 _ _ found).2.2
  refine ⟨v.row.source,v.locking,e,_,hit,direction,BridgeWitness.selected_unique _ _ nd,q,?_⟩
  intro z mem
  obtain ⟨counted,matchOK⟩ := BridgeWitness.selected_mem.mp mem
  obtain ⟨member,eligible⟩ := BridgeWitness.clean_mem.mp counted
  obtain ⟨amt,asset,pool,dir⟩ := BridgeWitness.manual_match.mp matchOK
  exact ⟨eligible,old _ _ found z member,amt,dir,asset,pool,by intro bad; contradiction⟩

theorem automatic (valid : Valid s.ids) (old : Stored E s.ids)
    (provided : BridgeAuto.flight p a = 0 → E a.id a.source (BridgeAuto.vote a))
    (ok : (BridgePost.automatic c s a p).paid = some i) :
    Supported E c.bridge c.signers a.id i := by
  obtain ⟨v,h,attempt,_⟩ := BridgePost.auto_paid.mp ok
  have ready := BridgeAuto.authorize_iff.mpr h
  obtain ⟨found,_,direction,_,_,distinct⟩ := BridgeAuto.accepted ready
  obtain ⟨e,rs,dst,hit,q,someDst,rfl⟩ := (BridgeAuto.attempted ready).mp attempt
  have nd := distinct (valid.2 _ _ found).2.2
  refine ⟨v.row.source,a.locking,e,_,hit,direction,BridgeWitness.selected_unique _ _ nd,q,?_⟩
  intro z mem
  obtain ⟨counted,matchOK⟩ := BridgeWitness.selected_mem.mp mem
  have proof := BridgeOrigin.revised valid old provided ready _ counted
  obtain ⟨amt,asset,pool,dir,toDst⟩ := BridgeWitness.strict_match.mp matchOK
  obtain ⟨_,r,e',_,auth,_,_,_,_,door',upd⟩ := h
  rw [door',auth] at hit
  cases hit
  rw [upd] at counted
  refine ⟨BridgeWitness.add_valid counted,proof,amt,dir,asset,?_,fun _ => toDst.trans someDst⟩
  change BridgeWitness.pool z.fields = none at pool
  simpa [BridgeWitness.pool] using pool

theorem payment (valid : Valid s.ids) (old : Stored E s.ids) (added : Provides E action)
    (used : (apply b s action).edit = .consume id)
    (paid : (apply b s action).paid = some i) :
    Supported E b action.1.signers id i := by
  rcases action with ⟨d,cmd⟩
  cases cmd with
  | reserve x before =>
    exact False.elim ((BridgePath.created b s d x before).2.2.2.2 id used)
  | owner x =>
    have eq := (BridgeStep.one (BridgeStep.by_owner (BridgePath.ctx b s d) s x) paid).2.1
    cases used.symm.trans eq
    exact manual (c := BridgePath.ctx b s d) (x := x) valid old paid
  | witness a pr =>
    have eq := (BridgeStep.one (BridgeStep.by_witness (BridgePath.ctx b s d) s a pr) paid).2.1
    cases used.symm.trans eq
    exact automatic (c := BridgePath.ctx b s d) (a := a) (p := pr) valid old added paid

theorem history (valid : Valid s.ids) (old : Stored E s.ids)
    (added : ∀ a ∈ as, Provides E a)
    (h : BridgePath.run b s as = (os,u)) :
    Stored E u.ids ∧ ∀ o ∈ os, ∀ k i, o.edit = .consume k → o.paid = some i →
      ∃ a ∈ as, Supported E b a.1.signers k i := by
  induction as generalizing s os with
  | nil => cases h; exact ⟨old,by simp⟩
  | cons a as ih =>
    cases tail : BridgePath.run b (apply b s a).ledger as with
    | mk rest v =>
      simp only [BridgePath.run,tail] at h
      cases h
      have first := added _ List.mem_cons_self
      have next := BridgeOrigin.step b valid old first
      have newValid := BridgeIDs.step valid (BridgePath.effect b s a)
      obtain ⟨stored,all⟩ := ih newValid next
        (fun a m => added _ (List.mem_cons_of_mem _ m)) tail
      refine ⟨stored,?_⟩
      intro y mem k i used paid
      rcases List.mem_cons.mp mem with rfl|later
      · exact ⟨a,List.mem_cons_self,payment valid old first used paid⟩
      obtain ⟨event,inside,yes⟩ := all y later k i used paid
      exact ⟨event,List.mem_cons_of_mem _ inside,yes⟩

theorem joined (l r : List Nat) : (l ++ r).sum = l.sum + r.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,Nat.add_assoc]

theorem amount_bound {α β κ : Type} {source : List α} {dest : List β}
    (cost : α → Nat) (value : β → Nat) (key : α → κ) (tag : β → κ)
    (unique : (dest.map tag).Nodup)
    (matchesAll : ∀ y ∈ dest, ∃ x ∈ source, key x = tag y ∧ value y ≤ cost x) :
    (dest.map value).sum ≤ (source.map cost).sum := by
  induction dest generalizing source with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨notLater,nd⟩ := List.nodup_cons.mp unique
    obtain ⟨x,mem,eq,le⟩ := matchesAll y List.mem_cons_self
    obtain ⟨l,r,rfl⟩ := List.append_of_mem mem
    have tail : (ys.map value).sum ≤ ((l++r).map cost).sum := by
      apply ih nd
      intro z later
      obtain ⟨a,found,same,good⟩ := matchesAll z (List.mem_cons_of_mem _ later)
      refine ⟨a,?_,same,good⟩
      rcases List.mem_append.mp found with left|right
      · exact List.mem_append_left _ left
      rcases List.mem_cons.mp right with rfl|inside
      · exact (notLater (List.mem_map.mpr ⟨z,later,same.symm.trans eq⟩)).elim
      exact List.mem_append_right _ inside
    simp only [List.map_cons,List.map_append,joined,List.sum_cons] at tail ⊢
    omega

def FaultBudget (e : Env) (faulty : List Nat) :=
  (faulty.map (fun k => (e.weight k).getD 0)).sum < e.quorum

theorem honest {e : Env} {vs : List Vote} {rs bad : List Nat}
    (ok : Quorum e vs rs) (nd : Unique vs) (small : FaultBudget e bad) :
    ∃ a ∈ vs, a.signer ∉ bad := by
  apply Classical.byContradiction
  intro no
  have bound := amount_bound (source := bad) (dest := vs)
    (fun k => (e.weight k).getD 0) (BridgeWitness.credit e) (fun k => k) Vote.signer nd
    (by
      intro a ha
      have fault : a.signer ∈ bad := Classical.byContradiction (fun h => no ⟨a,ha,h⟩)
      exact ⟨_,fault,rfl,Nat.le_refl _⟩)
  have le := Nat.le_trans ok.1 (Nat.mod_le _ _)
  exact Nat.not_lt.mpr (Nat.le_trans le bound) small

end XRPL.BridgeQuorum
