import CrossingPrice

/-! Arguments passed to flow and the direction of a passive quality change. -/
namespace XRPL.CrossingRequest
open Crossing
open CrossingPrice
open OfferCreate (Packet Amount Asset flag)
open Activation (Rules enabled)
open AmendmentTable (fixCleanup3_5_0)
variable {r : Rules} {x : Packet} {m : Math} {f : Facts} {p : Plan}
  {a b : Amount} {q : Nat} {fixed : Bool}

theorem decrement (k q : Nat) (nonzero : 0 < q) (fit : q < k) :
    (q+k-1)%k + 1 = q := by
  have e : q+k-1 = q-1+k := by omega
  rw [e,Nat.add_mod_right,Nat.mod_eq_of_lt (show q-1 < k by omega)]
  omega

theorem pass_word (v : BitVec 64) :
    passive false true v.toNat = (v - 1).toNat := by
  rw [BitVec.toNat_sub,show (1 : BitVec 64).toNat = 1 by rfl,passive,
    if_pos (show (true && !(false && v.toNat == 0)) = true by simp)]
  apply congrArg (· % 2^64)
  omega

theorem strict (nonzero : 0 < q) (bounded : q < 2^64) :
    passive fixed true q + 1 = q := by
  have cond : q ≠ 0 := Nat.ne_of_gt nonzero
  have test : (true && !(fixed && q == 0)) = true := by simp [cond]
  rw [passive,if_pos test]
  exact decrement _ _ nonzero bounded

theorem zero : passive true true 0 = 0 ∧ passive false true 0 = 2^64-1 := by decide

theorem difference : passive true true q ≠ passive false true q ↔ q = 0 := by
  by_cases z : q = 0
  · subst q; decide
  have test : (true && !(true && q == 0)) = true := by simp [z]
  rw [passive,if_pos test,passive,if_pos (show (true && !(false && q == 0)) = true by simp)]
  exact iff_of_false (fun h => h rfl) z

theorem active (fixed : Bool) (q : Nat) : passive fixed false q = q := by simp [passive]

theorem bounded (fixed on : Bool) (fit : q < 2^64) : passive fixed on q < 2^64 := by
  unfold passive; split
  · exact Nat.mod_lt _ (by decide)
  · exact fit

theorem positive (a : Amount) : 0 < signed a ↔ a.positive = true := by
  have nz : 0 < 10^(a.exponent+100).toNat := Nat.pow_pos (by decide)
  cases sign : a.negative <;> simp only [signed,Amount.positive,sign,if_true,
    Bool.false_eq_true,if_false,Bool.not_true,Bool.not_false,Bool.true_and,Bool.false_and,
    bne_iff_ne]
  · change 0 < ((a.mantissa * 10^(a.exponent+100).toNat : Nat) : Int) ↔ _
    rw [Int.ofNat_pos]
    exact ⟨fun h eq => by simp [eq] at h,fun h => Nat.mul_pos (Nat.pos_of_ne_zero h) nz⟩
  · have nonneg := Int.ofNat_nonneg (a.mantissa * 10^(a.exponent+100).toNat)
    change 0 < -((a.mantissa * 10^(a.exponent+100).toNat : Nat) : Int) ↔ False
    exact iff_of_false (fun pos => (Int.not_le.mpr pos) (Int.neg_nonpos_of_nonneg nonneg)) id

theorem minimum (a b : Amount) : signed (cap a b) = min (signed a) (signed b) := by
  unfold cap
  split <;> omega

theorem deliver (a : Amount) :
    (maximum a).asset = a.asset ∧ (maximum a).positive = true ∧
      (a.asset.native = true → (maximum a).mantissa = 9000000000000000000) ∧
      (a.asset.token = true → (maximum a).mantissa = 4611686018427387903) ∧
      (a.asset.native = false → a.asset.token = false →
        (maximum a).mantissa = 4999999999999999 ∧ (maximum a).exponent = 80) := by
  cases e : a.asset with
  | mpt => simp [maximum,e,Asset.native,Asset.token,Amount.positive]
  | issue c i =>
    by_cases h : c = 0 <;> simp [maximum,e,Asset.native,Asset.token,h,Amount.positive]

theorem launch (started : plan r x m f = .ok p) :
    (run r x m f).request = some p.request := by
  cases h : f.response <;> simp [run,started,invoke,h]

theorem requested {request : Request} : (run r x m f).request = some request ↔
    ∃ p, Launch r x m f p ∧ p.request = request := by
  simp only [← launch_iff]
  cases h : plan r x m f with
  | error c => simp [run,h]
  | ok p => simp [launch h]

theorem settings (started : plan r x m f = .ok p) :
    let a := p.request
    a.source = x.account ∧ a.destination = x.account ∧
    a.defaultPath = true ∧ a.ownerPays = true ∧ a.domain = x.domain ∧
    (a.viaXRP = true ↔ x.gets.asset.native = false ∧ x.pays.asset.native = false) ∧
    (a.partialPayment = true ↔ flag x 0x40000 = false) ∧
    a.sell = flag x 0x80000 ∧ a.deliver = (if a.sell then maximum x.pays else x.pays) := by
  obtain ⟨_,_,_,_,_,_,h⟩ := launch_iff.mp started
  rw [h]
  simp [ask]

theorem price_before_cap (started : plan r x m f = .ok p) (bal : f.start = some a) :
    ∃ quote, price r x m a p.rate = some quote ∧
      p.request.threshold =
        passive (enabled r fixCleanup3_5_0.id) (flag x 0x10000) quote.quality ∧
      signed p.request.sendMax = min (signed quote.gross) (signed a) := by
  obtain ⟨b,quote,h,_,_,result,out⟩ := launch_iff.mp started
  obtain rfl := Option.some.inj (h.symm.trans bal)
  refine ⟨quote,result,?_⟩
  rw [out]
  simp [ask,minimum]

theorem limit (started : plan r x m f = .ok p) (bal : f.start = some a) :
    signed p.request.sendMax ≤ signed a := by
  obtain ⟨_,_,_,low⟩ := price_before_cap started bal
  rw [low]
  exact Int.min_le_right _ _

theorem fallback (started : plan r x m f = .ok p) (bal : f.start = some a)
    (charge : p.rate ≠ one) (excess : m.gross x.gets p.rate = .overflow) :
    p.request.sendMax = a := by
  obtain ⟨b,quote,h,_,_,result,out⟩ := launch_iff.mp started
  obtain rfl := Option.some.inj (h.symm.trans bal)
  have gross := (recovered charge excess result).1
  rw [out]
  simp [ask,gross,cap]

theorem normal_price (started : plan r x m f = .ok p) (fee : p.rate = one) :
    p.request.threshold = passive (enabled r fixCleanup3_5_0.id) (flag x 0x10000)
      (m.quality x.pays x.gets) := by
  obtain ⟨a,_,h,_,_,_,_⟩ := launch_iff.mp started
  obtain ⟨quote,result,threshold,_⟩ := price_before_cap started h
  rw [fee,CrossingPrice.identity] at result
  obtain rfl := Option.some.inj result
  exact threshold

end XRPL.CrossingRequest
