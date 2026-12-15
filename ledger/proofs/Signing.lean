import SHAMap

/- Signature messages and a per-ID two-slot cache for ordinary signing checks.
   The input body is the already serialized object without signing fields. -/
namespace XRPL.Signing
open XRPL.SHAMap

inductive Role where
  | transaction
  | counterparty
  | sponsor
  deriving DecidableEq

abbrev Account := Fin 20 → Fin 256

structure Request where
  role : Role
  body : Blob
  signer : Option Account

def tag : Role → Bool → Blob
  | .transaction, false => [83,84,88,0]   -- STX
  | .transaction, true => [83,77,84,0]    -- SMT
  | .counterparty, false => [67,80,84,0]  -- CPT
  | .counterparty, true => [67,80,77,0]   -- CPM
  | .sponsor, false => [83,80,78,0]       -- SPN
  | .sponsor, true => [83,80,77,0]        -- SPM

def asRole (enabled : Bool) (r : Role) : Role :=
  if enabled then r else .transaction

def suffix : Option Account → Blob
  | none => []
  | some a => List.ofFn a

def message (enabled : Bool) (x : Request) :=
  tag (asRole enabled x.role) x.signer.isSome ++ (x.body ++ suffix x.signer)

theorem tag_length (r : Role) (b : Bool) : (tag r b).length = 4 := by
  cases r <;> cases b <;> rfl

theorem tag_unique {r s : Role} {b c : Bool} (h : tag r b = tag s c) :
    r = s ∧ b = c := by
  cases r <;> cases s <;> cases b <;> cases c <;> simp [tag] at *

theorem suffix_unique {x y : Option Account} {a b : Blob}
    (kind : x.isSome = y.isSome) (same : a ++ suffix x = b ++ suffix y) :
    a = b ∧ x = y := by
  cases x <;> cases y <;> simp [suffix] at kind same ⊢
  · exact same
  · have lens := congrArg List.length same
    simp at lens
    obtain ⟨h1,h2⟩ := List.append_inj same lens
    exact ⟨h1,ofFn_unique h2⟩

/-- Characterization across either setting of fixCleanup3_4_0. -/
theorem message_iff (e f : Bool) (x y : Request) :
    message e x = message f y ↔
      asRole e x.role = asRole f y.role ∧ x.body = y.body ∧ x.signer = y.signer := by
  constructor
  · intro h
    unfold message at h
    obtain ⟨front,back⟩ := List.append_inj h (by simp [tag_length])
    obtain ⟨role,kind⟩ := tag_unique front
    exact ⟨role,suffix_unique kind back⟩
  · rintro ⟨role,body,who⟩
    unfold message
    rw [role,body,who]

theorem enabled_binding (x y : Request) : message true x = message true y ↔ x = y := by
  cases x
  cases y
  simp [message_iff,asRole]

theorem ordinary_unchanged (x : Request) (h : x.role = .transaction) (e f : Bool) :
    message e x = message f x := by
  simp [message_iff,asRole,h]

/- Each request stands for one signature check. A transaction's key material
   and signatures are fixed. The verifier can be any deterministic function
   of the list of messages. -/
abbrev Verifier := List Blob → Bool
abbrev Cache := Bool → Option Bool

def slot (xs : List Request) (e : Bool) :=
  !e && xs.any (fun x => decide (x.role ≠ .transaction))

def verdict (xs : List Request) (v : Verifier) (e : Bool) :=
  v (xs.map (message e))

theorem slot_compatible (xs : List Request) (e f : Bool) (h : slot xs e = slot xs f) :
    xs.map (message e) = xs.map (message f) := by
  apply List.map_congr_left
  intro x hx
  by_cases role : x.role = .transaction
  · exact ordinary_unchanged x role e f
  · have any : xs.any (fun y => decide (y.role ≠ .transaction)) = true :=
      List.any_eq_true.mpr ⟨x,hx,by simp [role]⟩
    simp only [slot,any,Bool.and_true] at h
    simp at h
    rw [h]

def sound (xs : List Request) (v : Verifier) (c : Cache) :=
  ∀ e b, c (slot xs e) = some b → b = verdict xs v e

def check (xs : List Request) (v : Verifier) (c : Cache) (e : Bool) : Bool × Cache :=
  match c (slot xs e) with
  | some b => (b,c)
  | none =>
    let b := verdict xs v e
    (b,fun s => if s = slot xs e then some b else c s)

theorem check_sound (xs : List Request) (v : Verifier) (c : Cache) (e : Bool)
    (ok : sound xs v c) :
    (check xs v c e).1 = verdict xs v e ∧ sound xs v (check xs v c e).2 := by
  unfold check
  split
  · rename_i b hb
    exact ⟨ok e b hb,ok⟩
  · refine ⟨rfl,?_⟩
    intro f b h
    change (if slot xs f = slot xs e then some (verdict xs v e) else c (slot xs f)) = some b at h
    split at h
    · rename_i same
      obtain rfl := Option.some.inj h
      unfold verdict
      rw [slot_compatible xs f e same]
    · exact ok f b h

def run (xs : List Request) (v : Verifier) (c : Cache) : List Bool → List Bool
  | [] => []
  | e :: es => (check xs v c e).1 :: run xs v (check xs v c e).2 es

theorem run_exact (xs : List Request) (v : Verifier) (c : Cache)
    (ok : sound xs v c) (es : List Bool) : run xs v c es = es.map (verdict xs v) := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨current,next⟩ := check_sound xs v c e ok
    simp only [run,List.map_cons,current,ih _ next]

theorem empty_cache_exact (xs : List Request) (v : Verifier) (es : List Bool) :
    run xs v (fun _ => none) es = es.map (verdict xs v) :=
  run_exact xs v _ (by simp [sound]) es

#print axioms enabled_binding
#print axioms empty_cache_exact
end XRPL.Signing
