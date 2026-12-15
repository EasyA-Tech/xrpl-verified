import OfferCreate
import OfferCancel

/-! Ordered return codes and exact stage criteria through OfferCreate::preclaim. -/
namespace XRPL.OfferAdmission
open OfferCreate
open Activation (Rules enabled Active enabled_iff)
open AmendmentTable (featureMPTokensV2 featurePermissionedDEX fixCleanup3_2_0)
open CommonFlight (first first_iff)

variable {r : Rules} {x : Packet} {f : Facts} {seq : Nat}

theorem first_error {stages : List Int} {e : Int} (bad : e ≠ 0) :
    first stages = e ↔ ∃ earlier later, stages = earlier ++ e :: later ∧
      ∀ a ∈ earlier, a = 0 := by
  constructor
  · induction stages with
    | nil => simp [first,Ne.symm bad]
    | cons a t ih =>
      by_cases zero : a = 0
      · simp only [first,zero,if_true]
        intro h
        obtain ⟨xs,ys,he,ok⟩ := ih h
        exact ⟨a::xs,ys,by rw [he,zero];rfl,List.forall_mem_cons.mpr ⟨zero,ok⟩⟩
      · simp only [first,zero,if_false]
        intro h
        exact ⟨[],t,by rw [h];rfl,by simp⟩
  · rintro ⟨earlier,later,rfl,ok⟩
    exact CommonFlight.first_failure earlier later e bad ok

theorem flight_error {e : Int} (bad : e ≠ 0) : flight r x = e ↔
    ∃ earlier later, tests r x = earlier ++ e :: later ∧ ∀ a ∈ earlier, a = 0 :=
  first_error bad

theorem claim_error {e : Int} (bad : e ≠ 0) : claim r x f = e ↔
    (f.sequence = none ∧ e = -96) ∨ (∃ n earlier later, f.sequence = some n ∧
      checks r x f n = earlier ++ e :: later ∧ ∀ a ∈ earlier, a = 0) := by
  cases root : f.sequence <;> simp [claim,root,first_error bad,eq_comm (a := e)]

theorem extra_iff : extra r x = true ↔
    (x.domain ≠ none → Active r featurePermissionedDEX.id) ∧
    (x.pays.asset.token = true ∨ x.gets.asset.token = true → Active r featureMPTokensV2.id) := by
  simp [extra,← enabled_iff]
  cases x.domain <;> cases x.pays.asset.token <;> cases x.gets.asset.token <;> simp

def Good (r : Rules) (x : Packet) : Prop :=
  (flag x 0x100000 = true → x.domain ≠ none) ∧
  (Active r fixCleanup3_2_0.id → x.domain ≠ some 0) ∧
  (flag x 0x20000 = true → flag x 0x40000 = false) ∧
  x.expiration ≠ some 0 ∧ x.cancel ≠ some 0 ∧ x.pays.legal = true ∧ x.gets.legal = true ∧
  (x.pays.asset.native = true → x.gets.asset.native = false) ∧
  x.pays.positive = true ∧ x.gets.positive = true ∧ x.pays.asset ≠ x.gets.asset ∧
  x.pays.asset.bad = false ∧ x.gets.asset.bad = false ∧ x.pays.issuerOK = true ∧
  x.gets.issuerOK = true

theorem flight_iff : flight r x = 0 ↔ Good r x := by
  simp [flight,tests,first_iff,Good,Asset.same,enabled_iff,not_and,and_assoc]
  intro _ _ _ _ _ _ _ native _ _ _ _ _ _ _
  exact native

def Ready (r : Rules) (x : Packet) (f : Facts) (seq : Nat) : Prop :=
  f.frozenPays = 0 ∧ f.frozenGets = 0 ∧ (bypass x = false → f.funded = true) ∧
  (∀ n, x.cancel = some n → n < seq) ∧ (∀ n, x.expiration = some n → f.close < n) ∧
  (x.pays.asset.native = false → accept r f.retry x.account x.pays.asset f.accept = 0) ∧
  domainCheck r x f = 0 ∧ f.tradePays = 0 ∧ f.tradeGets = 0

theorem checks_iff : first (checks r x f seq) = 0 ↔ Ready r x f seq := by
  cases h : x.cancel <;> cases g : x.expiration <;>
    simp [checks,Ready,first_iff,not_and,Nat.not_le,h,g]

theorem claim_iff : claim r x f = 0 ↔ ∃ n, f.sequence = some n ∧ Ready r x f n := by
  cases h : f.sequence <;> simp [claim,h,checks_iff]

theorem valid_spend (pass : flight r x = 0) : 0 ≤ maxSpend x ∧ maxSpend x ≤ 10^17 ∧
    (0 < maxSpend x ↔ x.gets.asset.native = true) := by
  obtain ⟨_,_,_,_,_,_,legal,_,_,pos,_⟩ := flight_iff.mp pass
  cases h : x.gets.asset.native <;>
    simp [maxSpend,Amount.legal,Amount.positive,h] at legal pos ⊢
  rw [pos.1]
  simp
  omega

theorem assets (pass : flight r x = 0) :
    x.pays.asset ≠ x.gets.asset ∧
    (x.pays.asset.native = true ↔ x.pays.asset.issuer = 0) ∧
    (x.gets.asset.native = true ↔ x.gets.asset.issuer = 0) ∧
    x.pays.asset.bad = false ∧ x.gets.asset.bad = false := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,different,p,g,ip,ig⟩ := flight_iff.mp pass
  simp only [Amount.issuerOK,beq_iff_eq] at ip ig
  simp [different,p,g,ip,ig]

theorem cancel (pass : flight r x = 0) (ok : claim r x f = 0)
    {n : Nat} (prior : x.cancel = some n) :
    OfferCancel.flight ⟨x.account,n⟩ = 0 ∧
    OfferCancel.claim ⟨x.account,n⟩ f.sequence = 0 := by
  obtain ⟨_,_,_,_,pos,_⟩ := flight_iff.mp pass
  obtain ⟨seq,seen,_,_,_,lt,_⟩ := claim_iff.mp ok
  rw [prior] at pos
  exact ⟨OfferCancel.flight_iff.mpr (Nat.pos_of_ne_zero (fun h => pos (congrArg some h))),
    OfferCancel.claim_iff.mpr ⟨_,seen,lt _ prior⟩⟩

theorem expiry (ok : claim r x f = 0) {n : Nat} (exp : x.expiration = some n) :
    f.close < n := by
  obtain ⟨_,_,_,_,_,_,fresh,_⟩ := claim_iff.mp ok
  exact fresh _ exp

theorem funded (ok : claim r x f = 0) (empty : f.funded = false) :
    ∃ s, x.gets.asset = .mpt s x.account := by
  obtain ⟨_,_,_,_,must,_⟩ := claim_iff.mp ok
  cases h : x.gets.asset <;> simp [bypass,h,Asset.token,Asset.issuer,empty] at must ⊢
  exact must

theorem expire_equal (root : f.sequence = some seq) (left : f.frozenPays = 0)
    (right : f.frozenGets = 0) (funds : bypass x = false → f.funded = true)
    (prior : ∀ n, x.cancel = some n → n < seq) (exp : x.expiration = some f.close) :
    claim r x f = 148 := by
  have skip : (!bypass x && !f.funded) = false := by simpa using funds
  have allowed : x.cancel.any (fun n => decide (seq ≤ n)) = false := by
    cases h : x.cancel with
    | none => rfl
    | some n => simp [Nat.not_le.mpr (prior n h)]
  simp only [claim,root,checks,left,right,skip,allowed,exp,first,if_true,Bool.false_eq_true,if_false]
  simp


end XRPL.OfferAdmission
