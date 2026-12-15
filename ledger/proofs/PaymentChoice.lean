import PaymentApply
import PaymentMinimum
import ApplyPaymentRoute
import LegacyMptResult

namespace XRPL.PaymentChoice
open PaymentApply
open ApplyPayment (Packet Prefix prepare route direct maxSource)
open Activation (Rules)
variable {r : Rules} {x : Packet} {f : Facts} {p : Prefix}

def path (x : Packet) (f : Facts) :=
  PaymentBranch.run f.paths (call x f.paths.isOpen) x.deliverMin

def old (r : Rules) (x : Packet) (f : Facts) :=
  LegacyMpt.run (LegacyMpt.ofRules r) (request x) f.legacy

theorem dispatch (r : Rules) (x : Packet) (f : Facts) :
    (prepare r x f.common).route = route r x := by
  unfold prepare
  dsimp only
  split
  · rfl
  split
  · rfl
  unfold ApplyPayment.create
  (repeat' split) <;> rfl

theorem preempt (bad : (prepare r x f.common).code ≠ 0) :
    run r x f = ⟨prepare r x f.common,(prepare r x f.common).code,false,none,none,none,none⟩ := by
  rw [run,execute,if_pos bad]

theorem path_run (start : (prepare r x f.common).code = 0) (next : route r x = .ripple) :
    run r x f = ⟨prepare r x f.common,(path x f).code,(path x f).threw,(path x f).delivered,
      some (path x f),none,none⟩ := by
  rw [run,execute,if_neg (by simp [start]),dispatch,next]
  rfl

theorem legacy_run (start : (prepare r x f.common).code = 0) (next : route r x = .legacy) :
    run r x f = ⟨prepare r x f.common,(old r x f).code,(old r x f).threw,
      (old r x f).delivered.map (legacyAmount x),none,some (old r x f),none⟩ := by
  rw [run,execute,if_neg (by simp [start]),dispatch,next]
  rfl

theorem native_run (start : (prepare r x f.common).code = 0) (next : route r x = .native) :
    let a := direct x f.common (prepare r x f.common)
    run r x f = ⟨prepare r x f.common,a.code,false,none,none,none,some a⟩ := by
  rw [run,execute,if_neg (by simp [start]),dispatch,next]

theorem unique (r : Rules) (x : Packet) (f : Facts) :
    let z := run r x f
    z.ripple.isSome.toNat + z.legacy.isSome.toNat + z.native.isSome.toNat =
      if (prepare r x f.common).code = 0 then 1 else 0 := by
  by_cases a : (prepare r x f.common).code = 0
  · cases b : route r x with
    | ripple => rw [path_run a b,if_pos a]; rfl
    | legacy => rw [legacy_run a b,if_pos a]; rfl
    | native => rw [native_run a b,if_pos a]; rfl
  rw [preempt a,if_neg a]; rfl

theorem exact (r : Rules) (x : Packet) (f : Facts) :
    Accepted (run r x f) ↔ (prepare r x f.common).code = 0 ∧
    match route r x with
    | .ripple => PaymentBranch.Accepted (path x f)
    | .legacy => (old r x f).applied = true
    | .native => (direct x f.common (prepare r x f.common)).code = 0 := by
  by_cases a : (prepare r x f.common).code = 0
  · cases b : route r x with
    | ripple => rw [path_run a b];simp [a,Accepted,PaymentBranch.Accepted]
    | legacy => rw [legacy_run a b];simp [a,Accepted,old,LegacyMptResult.code_iff]
    | native => rw [native_run a b];simp [a,Accepted]
  simp [preempt a,Accepted,a]

theorem has_value {v : OfferCreate.Amount} (hit : (run r x f).delivered = some v) :
    Accepted (run r x f) ∧ route r x ≠ .native := by
  by_cases a : (prepare r x f.common).code = 0
  · rw [exact]
    cases b : route r x with
    | ripple =>
      rw [path_run a b] at hit
      exact ⟨⟨a,(PaymentDecision.metadata.mp hit).1⟩,by decide⟩
    | legacy =>
      rw [legacy_run a b] at hit
      obtain ⟨n,k,_⟩ := Option.map_eq_some.mp hit
      exact ⟨⟨a,(LegacyMptResult.delivered_iff.mp k).1⟩,by decide⟩
    | native => rw [native_run a b] at hit;contradiction
  rw [preempt a] at hit
  contradiction

end XRPL.PaymentChoice
