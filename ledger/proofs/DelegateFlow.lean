import DelegateRights
import CredProof
import OracleHistory

/-! Select ordinary attempts against the retained grant table at that
    position. Local execution and final retention are separate decisions. -/
namespace XRPL.DelegateFlow
open DelegateRights
open CredStore (Meta)

inductive Use where
  | credential (e : CredBook.Event) (m : Meta)
  | domain (q : GateDispatch.Request) (v : CommonFlight.Validity)
      (e : CredDomainBook.Event) (m : Meta)
  | oracle (e : OracleLedger.Event)

def packet : Use → DelegateTypes.Packet
  | .credential e _ => DelegateTypes.credential e.rules e.request e.validity e.x
  | .domain q v e _ => DelegateTypes.domain q v e
  | .oracle e => DelegateTypes.oracle e

inductive Action where
  | change (e : DelegateBook.Event)
  | send (u : Use)

abbrev Grants := List DelegateBook.Event
abbrev Batch := List Action

def changes : Batch → Grants
  | [] => []
  | .change e::xs => e::changes xs
  | .send _::xs => changes xs

def admits (past : Grants) (u : Use) :=
  !(packet u).q.dry && check past (packet u) == 0

def choose (past : Grants) : Batch → List Use
  | [] => []
  | .change e::xs => choose (past ++ [e]) xs
  | .send u::xs => if admits past u then u :: choose past xs else choose past xs

def item : Use → Option (CredAccess.Event × Meta)
  | .credential e m => some (.credential e,m)
  | .domain _ _ e m => some (.domain e,m)
  | .oracle _ => none

def oracle : Use → Option OracleLedger.Event
  | .oracle e => some e
  | _ => none

def items (xs : Batch) : CredBuild.Items := (choose [] xs).filterMap item
def actions (xs : Batch) := CredBuild.actions (items xs)
def reports (xs : Batch) := (choose [] xs).filterMap oracle

variable {past : Grants} {xs ys : Batch} {u : Use}

theorem changes_append (xs ys : Batch) :
    changes (xs ++ ys) = changes xs ++ changes ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [changes,ih]

theorem choose_append (past : Grants) (xs ys : Batch) :
    choose past (xs ++ ys) = choose past xs ++ choose (past ++ changes xs) ys := by
  induction xs generalizing past with
  | nil => simp [choose,changes]
  | cons x xs ih =>
    cases x with
    | change e => simp [choose,changes,ih]
    | send u =>
      cases h : admits past u <;> simp [choose,changes,h,ih]

theorem position (xs ys : Batch) (u : Use) :
    choose [] (xs ++ .send u :: ys) =
      choose [] xs ++ (if admits (changes xs) u then [u] else []) ++ choose (changes xs) ys := by
  rw [choose_append,List.nil_append,choose]
  cases admits (changes xs) u <;> simp

theorem occurrence : u ∈ choose past xs ↔ ∃ a b,
    xs = a ++ Action.send u :: b ∧ admits (past ++ changes a) u = true := by
  constructor
  · induction xs generalizing past with
    | nil => simp [choose]
    | cons x xs ih =>
      cases x with
      | change e =>
        intro mem
        obtain ⟨a,b,rfl,hit⟩ := ih (past := past ++ [e]) mem
        exact ⟨.change e :: a,b,rfl,by simpa [changes] using hit⟩
      | send v =>
        rw [choose]
        split
        · next h =>
          intro mem
          rcases List.mem_cons.mp mem with rfl | m
          · exact ⟨[],xs,rfl,by simpa [changes] using h⟩
          obtain ⟨a,b,rfl,hit⟩ := ih m
          exact ⟨.send v :: a,b,rfl,hit⟩
        · intro mem
          obtain ⟨a,b,rfl,hit⟩ := ih mem
          exact ⟨.send v :: a,b,rfl,hit⟩
  · rintro ⟨a,b,rfl,hit⟩
    rw [choose_append,choose,if_pos hit]
    exact List.mem_append_right _ List.mem_cons_self

def Certified (past : Grants) (p : DelegateTypes.Packet) :=
  p.q.dry = false ∧ GateDispatch.check p.r p.q p.c = 0 ∧
  ∀ d, p.q.tx.delegate = some d →
    Activation.Active p.r AmendmentTable.featurePermissionDelegationV1_1.id ∧
    DelegateRegistry.delegable p.r (p.q.tx.kind+1) = true ∧ d ≠ p.q.tx.src ∧
    Authorization past (p.q.tx.src,d) (p.q.tx.kind+1)

theorem admit_iff : admits past u = true ↔ Certified past (packet u) := by
  simp only [admits,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq]
  exact ⟨fun h => ⟨h.1,(exact_pass.mp h.2).1,fun _ sent => use_grant sent h.2⟩,
    fun h => ⟨h.1,exact_pass.mpr ⟨h.2.1,fun d sent => (h.2.2 d sent).2.2.2⟩⟩⟩

def Prior (xs : Batch) (u : Use) :=
  ∃ a b, xs = a ++ Action.send u :: b ∧ Certified (changes a) (packet u)

theorem chosen : u ∈ choose [] xs ↔ Prior xs u := by
  simp only [occurrence,List.nil_append,admit_iff,Prior]

theorem denied (no : ¬ Certified (changes xs) (packet u)) :
    choose [] (xs ++ .send u :: ys) = choose [] (xs ++ ys) := by
  rw [position,if_neg (mt admit_iff.mp no),List.append_nil,choose_append,List.nil_append]

theorem revoked {e : DelegateBook.Event} {d : Nat}
    (sent : (packet u).q.tx.delegate = some d)
    (last : DelegateBook.Latest DelegateBook.empty ((packet u).q.tx.src,d) (changes xs) e)
    (removed : (packet u).q.tx.kind+1 ∉ e.x.permissions) :
    choose [] (xs ++ .send u :: ys) = choose [] (xs ++ ys) := by
  apply denied
  intro yes
  exact removed ((after_change last).mp (yes.2.2 d sent).2.2.2)

theorem admitted_credential {e : CredBook.Event} :
    CredAccess.Event.credential e ∈ actions xs ↔ ∃ m, Prior xs (.credential e m) := by
  unfold actions CredBuild.actions items
  constructor
  · intro mem
    obtain ⟨z,inItems,eq⟩ := List.mem_map.mp mem
    obtain ⟨u,hit,which⟩ := List.mem_filterMap.mp inItems
    cases u <;> simp [item] at which <;> subst z <;> simp at eq
    subst_vars
    exact ⟨_,chosen.mp hit⟩
  · rintro ⟨m,h⟩
    exact List.mem_map.mpr ⟨(_,m),List.mem_filterMap.mpr ⟨_,chosen.mpr h,rfl⟩,rfl⟩

theorem admitted_domain {e : CredDomainBook.Event} :
    CredAccess.Event.domain e ∈ actions xs ↔ ∃ q v m, Prior xs (.domain q v e m) := by
  unfold actions CredBuild.actions items
  constructor
  · intro mem
    obtain ⟨z,inItems,eq⟩ := List.mem_map.mp mem
    obtain ⟨u,hit,which⟩ := List.mem_filterMap.mp inItems
    cases u <;> simp [item] at which <;> subst z <;> simp at eq
    subst_vars
    exact ⟨_,_,_,chosen.mp hit⟩
  · rintro ⟨q,v,m,h⟩
    exact List.mem_map.mpr ⟨(_,m),List.mem_filterMap.mpr ⟨_,chosen.mpr h,rfl⟩,rfl⟩

theorem admitted_oracle {o : OracleLedger.Event} :
    o ∈ reports xs ↔ Prior xs (.oracle o) := by
  unfold reports
  constructor
  · intro mem
    obtain ⟨u,hit,h⟩ := List.mem_filterMap.mp mem
    cases u <;> simp [oracle] at h
    subst_vars
    exact chosen.mp hit
  · intro h
    exact List.mem_filterMap.mpr ⟨_,chosen.mpr h,rfl⟩


end XRPL.DelegateFlow
