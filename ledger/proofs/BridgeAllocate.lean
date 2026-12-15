import BridgeIDs

/-! Ordinary claim reservation on the destination chain. Modeled inputs for
    account reserve and directory insertion are their observed results. -/
namespace XRPL.BridgeAllocate
open BridgeIDs (Claim State Valid Step next issue)
open BridgeSetup (Spec Store Row read)

structure Request where
  owner : Nat
  source : Nat
  reward : Int
  native : Bool
  legal : Bool
  deriving DecidableEq, Repr

structure Facts where
  balance : Option Int
  required : Int
  liveAccount : Bool
  liveBridge : Bool
  page : Option Nat
  deriving DecidableEq, Repr

structure Created where
  id : Nat
  row : Claim
  bridge : Row
  state : State
  ownerDelta : Nat

def flight (x : Request) : Int :=
  if !x.native || x.reward < 0 || !x.legal then -255 else 0

def preclaim (x : Request) (r : Option Row) (f : Facts) : Int :=
  match r with
  | none => 140
  | some b =>
    if x.reward ≠ b.reward then 177 else
    match f.balance with
    | none => -96
    | some bal => if bal < f.required then 141 else 0

def record (x : Request) (page : Nat) : Claim :=
  ⟨x.owner,x.source,x.reward,page,[]⟩

def make (x : Request) (r : Row) (s : State) (page : Nat) : Created :=
  let k := next r.claim
  ⟨k,record x page,{r with claim := k},issue {s with cursor := r.claim} (record x page),1⟩

def install (x : Request) (r : Row) (s : State) (f : Facts) : Except Int Created :=
  if !f.liveAccount || !f.liveBridge then .error 144 else
  let k := next r.claim
  if k = 0 then .error 144
  else if (s.slots k).isSome then .error 144
  else match f.page with
  | none => .error 121
  | some page => .ok (make x r s page)

def allocate (spec : Spec) (store : Store) (x : Request) (s : State) (f : Facts) :
    Except Int Created :=
  if flight x ≠ 0 then .error (flight x) else
  let r := read store spec
  if preclaim x r f ≠ 0 then .error (preclaim x r f) else
  match r with
  | none => .error 144
  | some row => install x row s f

variable {spec : Spec} {store : Store} {x : Request} {s : State} {r : Row} {f : Facts}
  {y : Created}

theorem flight_iff : flight x = 0 ↔ x.native = true ∧ 0 ≤ x.reward ∧ x.legal = true := by
  simp [flight,Int.not_lt,and_assoc]

theorem preclaim_iff {row : Option Row} : preclaim x row f = 0 ↔
    ∃ b bal, row = some b ∧ x.reward = b.reward ∧ f.balance = some bal ∧ f.required ≤ bal := by
  cases row with
  | none => simp [preclaim]
  | some r =>
    cases eq : f.balance <;> by_cases h : x.reward = r.reward <;> simp [preclaim,eq,h,Int.not_lt]

theorem install_iff : install x r s f = .ok y ↔
    f.liveAccount = true ∧ f.liveBridge = true ∧ next r.claim ≠ 0 ∧
    s.slots (next r.claim) = none ∧ ∃ page, f.page = some page ∧ y = make x r s page := by
  cases ep : f.page <;> cases es : s.slots (next r.claim) <;>
    by_cases h : next r.claim = 0 <;>
    simp [install,ep,es,h,Bool.not_eq_true',eq_comm (a := y)] <;> split <;> simp_all
  intro a b; simp_all

theorem allocate_iff : allocate spec store x s f = .ok y ↔
    x.native = true ∧ 0 ≤ x.reward ∧ x.legal = true ∧
    ∃ row bal, read store spec = some row ∧ x.reward = row.reward ∧
    f.balance = some bal ∧ f.required ≤ bal ∧ f.liveAccount = true ∧
    f.liveBridge = true ∧ next row.claim ≠ 0 ∧ s.slots (next row.claim) = none ∧
    ∃ page, f.page = some page ∧ y = make x row s page := by
  constructor
  · intro h
    unfold allocate at h
    split at h
    · contradiction
    rename_i passed
    dsimp only at h
    split at h
    · contradiction
    rename_i pre
    obtain ⟨a,b,c⟩ := flight_iff.mp (Decidable.of_not_not passed)
    obtain ⟨row,bal,hit,fee,seen,ok⟩ := preclaim_iff.mp (Decidable.of_not_not pre)
    rw [hit] at h
    exact ⟨a,b,c,_,_,hit,fee,seen,ok,install_iff.mp h⟩
  rintro ⟨a,b,c,row,bal,hit,fee,seen,ok,rest⟩
  have pre := preclaim_iff.mpr ⟨row,bal,hit,fee,seen,ok⟩
  rw [hit] at pre
  simp only [allocate,flight_iff.mpr ⟨a,b,c⟩,ne_eq,not_true,if_false,pre,hit]
  exact install_iff.mpr rest

theorem allocated (ok : allocate spec store x s f = .ok y)
    (same : ∀ r, read store spec = some r → r.claim = s.cursor) :
    Step s (.allocate y.id) y.state ∧ y.row.owner = x.owner ∧ y.row.source = x.source ∧
    y.row.reward = x.reward ∧ y.row.votes = [] ∧ y.state.slots y.id = some y.row ∧
    y.ownerDelta = 1 ∧ y.bridge.claim = y.id ∧ y.state.cursor = y.id := by
  obtain ⟨_,_,_,row,_,hit,_,_,_,_,_,good,free,page,_,rfl⟩ := allocate_iff.mp ok
  have eq := same _ hit
  simp only [make,eq] at good free ⊢
  exact ⟨.allocate _ _ good free rfl,rfl,rfl,rfl,rfl,BridgeIDs.here ..,trivial,trivial,rfl⟩

theorem grows (ok : Valid s) (hit : allocate spec store x s f = .ok y)
    (same : ∀ r, read store spec = some r → r.claim = s.cursor) :
    y.id = s.cursor+1 ∧ y.id < 2^32 ∧ Valid y.state ∧
    ∀ k, k ≠ y.id → y.state.slots k = s.slots k := by
  have h := (allocated hit same).1
  have valid := BridgeIDs.step ok h
  generalize he : y.id = id at h ⊢
  generalize hu : y.state = u at h valid ⊢
  cases h with
  | allocate _ good _ _ =>
    exact ⟨BridgeIDs.increment ok.1 good,valid.1,valid,fun _ ne => BridgeIDs.away _ _ ne⟩

theorem capacity (bound : s.cursor < 2^32) (full : s.cursor = 2^32-1)
    (sync : r.claim = s.cursor) : install x r s f = .error 144 := by
  simp [install,sync,(BridgeIDs.exhausted bound).mpr full]
end XRPL.BridgeAllocate
