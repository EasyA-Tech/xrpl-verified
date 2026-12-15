import Pipeline

/-! A closed instance of the direct Payment model. Its artificial verifier
    recognizes one test tuple. No key derivation or signature security is assumed. -/
namespace XRPL.PipelineWitness

open PaymentPacket AccountJournal SHAMap Pipeline
open scoped Classical
noncomputable section

/-- The partial inverse of the counting code used by AccountJournal. -/
def recover (k : Key) (bs : Blob) : Option Account :=
  if h : ∃ a, witness k a = bs then some h.choose else none

theorem recover_iff (k : Key) (bs : Blob) (a : Account) :
    recover k bs = some a ↔ witness k a = bs := by
  unfold recover
  split
  · rename_i h
    constructor
    · intro eq
      rw [← Option.some.inj eq]
      exact h.choose_spec
    · intro eq
      exact congrArg some (witness_binding k _ _ (h.choose_spec.trans eq.symm))
  · rename_i h
    exact ⟨by intro eq; contradiction, fun eq => False.elim (h ⟨a,eq⟩)⟩

/-- A big-endian 256-bit test identifier, independent of any hash implementation. -/
def index (n : Nat) : Key :=
  fun i => ⟨n / 256^(31-i.val) % 256, Nat.mod_lt _ (by decide)⟩

theorem distinct_keys : index 1 ≠ index 2 := by
  intro eq
  have clash : (1 : Fin 256) = 2 := congrFun eq 31
  exact (by decide : (1 : Fin 256) ≠ 2) clash

def oracle (key sig message : List Nat) : Bool :=
  decide (key = fixture.key ∧ sig = fixture.sig ∧ message = signingBytes fixture)

theorem oracle_iff (key sig message : List Nat) :
    oracle key sig message = true ↔
      key = fixture.key ∧ sig = fixture.sig ∧ message = signingBytes fixture := by
  simp [oracle]

def policy : Policy where
  key := index
  pack := witness
  unpack := recover
  signer := fun key => if key = fixture.key then 1 else 0
  verify := oracle
  root := fun _ _ => ⟨false,none⟩
  reserve := fun _ _ => 1000000
  base := fun _ => 1000000
  needsTag := fun _ _ => false
  pseudo := fun _ _ => false
  restricted := fun _ _ => false
  approved := fun _ _ _ => false

theorem codec : CodecOK policy :=
  ⟨fun k a => (recover_iff k _ a).mpr rfl,fun k bs a => (recover_iff k bs a).mp⟩

def sender : Account := ⟨4000000,1,false⟩
def receiver : Account := ⟨2000000,3,true⟩
def senderNext : Account := ⟨2999988,2,false⟩
def receiverNext : Account := ⟨3000000,3,false⟩

theorem initial_tree :
    ∃ t, Mutation.canonical t ∧ lookup (index 1) 0 t = some (witness (index 1) sender) ∧
      lookup (index 2) 0 t = some (witness (index 2) receiver) :=
  existing_pair witness distinct_keys sender receiver

def initial : State := ⟨initial_tree.choose,6000000⟩

theorem before :
    Mutation.canonical initial.tree ∧
    readAt policy initial (index 1) = some sender ∧
    readAt policy initial (index 2) = some receiver := by
  obtain ⟨ok,hs,hd⟩ := initial_tree.choose_spec
  exact ⟨ok,(read_iff codec ..).mpr hs,(read_iff codec ..).mpr hd⟩

theorem checks : gate policy initial fixture sender receiver := by
  refine ⟨distinct_keys,(oracle_iff ..).mpr ⟨rfl,rfl,rfl⟩,?_,rfl,by decide,rfl,rfl,
    ?_,?_,by decide,by decide,by decide⟩
  · apply (Authorization.single_iff ..).mpr
    exact Or.inr ⟨rfl, by change 1 = if fixture.key = fixture.key then 1 else 0; rw [if_pos rfl]⟩
  · exact (allowed_iff ..).mpr (Or.inr (Or.inl rfl))
  · change (1000000 : Int) + max 1000000 12 ≤ 4000000
    decide

theorem succeeds : ∃ t, step policy initial fixtureBytes = some (fixture,t) := by
  rw [fixture_recognized.2]
  exact can_apply codec before.1 fixture_recognized.1 before.2.1 before.2.2 checks

def finalState : State := succeeds.choose

theorem successful_step : step policy initial fixtureBytes = some (fixture,finalState) :=
  succeeds.choose_spec

theorem applied : Applied policy initial fixtureBytes fixture finalState sender receiver := by
  obtain ⟨a,b,h⟩ := (step_iff ..).mp successful_step
  have ha : a = sender := Option.some.inj (h.source.symm.trans before.2.1)
  have hb : b = receiver := Option.some.inj (h.dest.symm.trans before.2.2)
  exact ha ▸ hb ▸ h

theorem after_step :
    Mutation.canonical finalState.tree ∧
    readAt policy finalState (index 1) = some senderNext ∧
    readAt policy finalState (index 2) = some receiverNext ∧
    finalState.supply = 5999988 ∧
    (∀ k, k ≠ index 1 → k ≠ index 2 → lookup k 0 finalState.tree = lookup k 0 initial.tree) ∧
    Mutation.commit finalState.tree (updates witness (index 1) (index 2) sender receiver) =
      some initial.tree := by
  obtain ⟨ok,hs,hd,frame,restore⟩ := effects codec before.1 applied
  exact ⟨ok,hs,hd,applied.burn,frame,restore⟩

theorem accounted :
    Accounting.Commit ⟨[.account 4000000,.account 2000000],6000000⟩
      ⟨[.account 2999988,.account 3000000],5999988⟩ 12 12 := by
  have h := (balances applied []).1
  rw [after_step.2.2.2.1] at h
  exact h

theorem changed : finalState.tree ≠ initial.tree := by
  intro eq
  have hit := after_step.2.1
  unfold readAt at hit
  rw [eq] at hit
  have clash : senderNext = sender := Option.some.inj (hit.symm.trans before.2.1)
  exact (by decide : senderNext ≠ sender) clash

/-- Completeness of both proof paths for this particular committed tree. -/
theorem proof_paths (h : Hash) :
    verifyProofPath h (index 1) (root h finalState.tree) (proofFor h finalState.tree (index 1)) =
      some (witness (index 1) senderNext) ∧
    verifyProofPath h (index 2) (root h finalState.tree) (proofFor h finalState.tree (index 2)) =
      some (witness (index 2) receiverNext) := by
  obtain ⟨a,b,_⟩ := payment_proofs before.1 checks.1 applied.writes h
  exact ⟨a,b⟩

/-- The oracle is a fixture matcher. Its restriction is made explicit. -/
theorem only_fixture {s t : State} {bs : List Nat} {p : Packet}
    (run : step policy s bs = some (p,t)) : bs = fixtureBytes ∧ p = fixture := by
  obtain ⟨_,_,ok⟩ := (step_iff ..).mp run
  obtain ⟨_,sig,msg⟩ := (oracle_iff ..).mp ok.checks.2.1
  have same := (signing_iff ok.valid fixture_recognized.1).mp msg
  have eq : p = fixture := by
    have restore := congrArg (fun x : Packet => {x with sig := fixture.sig}) same
    change {p with sig := fixture.sig} = fixture at restore
    rw [← sig] at restore
    exact restore
  exact ⟨ok.wire.trans ((congrArg PaymentPacket.encode eq).trans fixture_recognized.2.symm),eq⟩

theorem initial_result (bs : List Nat) :
    step policy initial bs = if bs = fixtureBytes then some (fixture,finalState) else none := by
  split
  · rename_i eq
    rw [eq,successful_step]
  · rename_i ne
    cases h : step policy initial bs with
    | none => rfl
    | some pair =>
      obtain ⟨p,t⟩ := pair
      exact False.elim (ne (only_fixture h).1)

/-- After the first payment, funds still suffice. The sequence is now stale. -/
theorem replay_rejected :
    fixture.amount + max (policy.reserve finalState.tree fixture.src) fixture.fee ≤
      senderNext.balance ∧
    fixture.seq ≠ senderNext.sequence ∧ step policy finalState fixtureBytes = none := by
  have stale : fixture.seq ≠ senderNext.sequence := by decide
  refine ⟨?_,stale,?_⟩
  · change (1000000 : Int) + max 1000000 12 ≤ 2999988
    decide
  · cases h : step policy finalState fixtureBytes with
    | none => rfl
    | some pair =>
      obtain ⟨p,t⟩ := pair
      obtain rfl := (only_fixture h).2
      obtain ⟨a,b,ok⟩ := (step_iff ..).mp h
      have eq : a = senderNext := Option.some.inj (ok.source.symm.trans after_step.2.1)
      exact False.elim (stale (ok.checks.2.2.2.1.trans (congrArg Account.sequence eq)))

def denying : Policy := {policy with verify := fun _ _ _ => false}

theorem verification_rejected (s : State) (bs : List Nat) : step denying s bs = none := by
  cases h : step denying s bs with
  | none => rfl
  | some pair =>
    obtain ⟨p,t⟩ := pair
    obtain ⟨a,b,ok⟩ := (step_iff ..).mp h
    have bad : false = true := ok.checks.2.1
    contradiction

theorem nonvacuous :
    ∃ s t, Mutation.canonical s.tree ∧ Mutation.canonical t.tree ∧
      step policy s fixtureBytes = some (fixture,t) ∧ t.tree ≠ s.tree ∧
      s.supply = 6000000 ∧ t.supply = 5999988 ∧
      step policy t fixtureBytes = none ∧ step denying s fixtureBytes = none :=
  ⟨initial,finalState,before.1,after_step.1,successful_step,changed,rfl,after_step.2.2.2.1,
    replay_rejected.2.2,verification_rejected ..⟩

end

#print axioms codec
#print axioms successful_step
#print axioms after_step
#print axioms accounted
#print axioms proof_paths
#print axioms only_fixture
#print axioms initial_result
#print axioms replay_rejected
#print axioms verification_rejected
#print axioms nonvacuous

end XRPL.PipelineWitness
