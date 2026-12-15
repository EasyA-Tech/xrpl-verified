import Std

/-! rippled 3.5.0, Payment::checkGranularSemantics. The IOU order model
    uses canonical same-currency amounts in units of 10^(-96). -/
namespace XRPL.GranularPayment

structure Decimal where
  negative : Bool
  exponent : Int
  mantissa : Nat
  zeroSign : mantissa = 0 → negative = false
  bounds : mantissa ≠ 0 → 10^15 ≤ mantissa ∧ mantissa < 10^16 ∧
    -96 ≤ exponent ∧ exponent ≤ 80

namespace Decimal

def shift (x : Decimal) := (x.exponent + 96).toNat
def mag (x : Decimal) := x.mantissa * 10^x.shift
def value (x : Decimal) : Int := if x.negative then -Int.ofNat x.mag else Int.ofNat x.mag

def negate (x : Decimal) : Decimal :=
  if h : x.mantissa = 0 then x
  else {x with negative := !x.negative, zeroSign := fun z => False.elim (h z)}

def pos (x : Decimal) : Bool := x.mantissa != 0 && !x.negative
def neg (x : Decimal) : Bool := x.mantissa != 0 && x.negative

/-- STAmount::operator< after the comparability check. -/
def less (x y : Decimal) : Bool :=
  if x.negative != y.negative then x.negative
  else if x.mantissa = 0 then if y.negative then false else y.mantissa != 0
  else if y.mantissa = 0 then false
  else if x.exponent > y.exponent then x.negative
  else if x.exponent < y.exponent then !x.negative
  else if x.mantissa > y.mantissa then x.negative
  else if x.mantissa < y.mantissa then !x.negative
  else false

def le (x y : Decimal) : Bool := !less y x

end Decimal
open Decimal

theorem mag_zero (x : Decimal) (h : x.mantissa = 0) : x.mag = 0 := by
  simp [mag,h]

theorem mag_pos (x : Decimal) (h : x.mantissa ≠ 0) : 0 < x.mag :=
  Nat.mul_pos (Nat.pos_of_ne_zero h) (Nat.pow_pos (by decide))

theorem sign (x : Decimal) :
    (x.pos = true ↔ 0 < x.value) ∧ (x.neg = true ↔ x.value < 0) := by
  by_cases z : x.mantissa = 0
  · simp [pos,neg,value,z,mag_zero x z]
  · have p := mag_pos x z
    cases e : x.negative <;> simp [pos,neg,value,z,e] <;> omega

theorem negate_value (x : Decimal) : x.negate.value = -x.value := by
  by_cases z : x.mantissa = 0
  · simp [negate,z,value,mag_zero x z]
  · cases e : x.negative <;> simp [negate,z,value,e,mag,shift]

theorem mag_exp {x y : Decimal} (hx : x.mantissa ≠ 0) (hy : y.mantissa ≠ 0)
    (h : x.exponent < y.exponent) : x.mag < y.mag := by
  obtain ⟨_,small,lo,_⟩ := x.bounds hx
  obtain ⟨big,_,_,_⟩ := y.bounds hy
  have step : x.shift + 1 ≤ y.shift := by unfold shift; omega
  calc
    x.mag < 10^16 * 10^x.shift := Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (by decide))
    _ = 10^15 * 10^(x.shift+1) := by
      rw [Nat.pow_succ 10 x.shift, Nat.mul_comm (10^x.shift) 10, ← Nat.mul_assoc]
    _ ≤ y.mag := Nat.mul_le_mul big (Nat.pow_le_pow_right (by decide) step)

theorem mag_same {x y : Decimal} (h : x.exponent = y.exponent) :
    x.mag < y.mag ↔ x.mantissa < y.mantissa := by
  have e : x.shift = y.shift := by simp [shift,h]
  simp only [mag,e,Nat.mul_lt_mul_right (Nat.pow_pos (by decide : 0 < 10))]

theorem less_iff (x y : Decimal) : less x y = true ↔ x.value < y.value := by
  by_cases zx : x.mantissa = 0
  · by_cases zy : y.mantissa = 0
    · simp [less,value,zx,zy,x.zeroSign zx,y.zeroSign zy,mag_zero x zx,mag_zero y zy]
    · have py := mag_pos y zy
      cases ey : y.negative <;>
        simp [less,value,zx,zy,x.zeroSign zx,ey,mag_zero x zx] <;> omega
  have px := mag_pos x zx
  by_cases zy : y.mantissa = 0
  · cases ex : x.negative <;>
      simp [less,value,zx,zy,y.zeroSign zy,ex,mag_zero y zy] <;> omega
  have py := mag_pos y zy
  have forward := mag_exp zx zy
  have reverse := mag_exp zy zx
  have xy : x.exponent = y.exponent → (x.mag < y.mag ↔ x.mantissa < y.mantissa) :=
    fun h => mag_same h
  have yx : x.exponent = y.exponent → (y.mag < x.mag ↔ y.mantissa < x.mantissa) :=
    fun h => mag_same h.symm
  cases ex : x.negative <;> cases ey : y.negative <;>
    simp [less,value,zx,zy,ex,ey] <;> omega

theorem le_iff (x y : Decimal) : le x y = true ↔ x.value ≤ y.value := by
  simp [le, Bool.eq_false_iff,less_iff]

structure Rights where
  mint : Bool
  burn : Bool

structure Line where
  raw : Decimal
  lowLimit : Decimal
  highLimit : Decimal

/-- Oriented balance. A positive value is an amount held by the source. -/
def balance (low : Bool) (l : Line) : Int :=
  if low then l.raw.value else -l.raw.value

def destLimit (low : Bool) (l : Line) : Decimal :=
  if low then l.highLimit else l.lowLimit

def canMint (r : Rights) (limit : Int) : Prop := r.mint = true ∧ 0 < limit

/-- The two obligations are simultaneous when a redemption would cross zero
    with the cleanup amendment enabled. -/
def Required (fix : Bool) (r : Rights) (bal limit amount : Int) : Prop :=
  (0 < bal → r.burn = true) ∧
  ((bal ≤ 0 ∨ (fix = true ∧ bal < amount)) → canMint r limit)

def ok : Int := 0
def denied : Int := -85

/-- The body reached after locating the trust line. -/
def lineCheck (fix low : Bool) (r : Rights) (l : Line) (d : Decimal) : Int :=
  let accountIsHolder := if low then l.raw.pos else l.raw.neg
  let mayIssue := r.mint && (destLimit low l).pos
  if mayIssue && !accountIsHolder then ok
  else if r.burn && accountIsHolder then
    if fix then
      let held := if low then l.raw else l.raw.negate
      if d.le held || mayIssue then ok else denied
    else ok
  else denied

theorem oriented (low : Bool) (l : Line) :
    ((if low then l.raw.pos else l.raw.neg) = true ↔ 0 < balance low l) ∧
    (if low then l.raw else l.raw.negate).value = balance low l := by
  cases low <;> simp [balance,(sign l.raw).1,(sign l.raw).2,negate_value]

theorem line_iff (fix low : Bool) (r : Rights) (l : Line) (d : Decimal) :
    lineCheck fix low r l d = ok ↔
      Required fix r (balance low l) (destLimit low l).value d.value := by
  obtain ⟨holder,held⟩ := oriented low l
  have p := (sign (destLimit low l)).1
  have hd : (if low then l.raw.pos else l.raw.neg) = decide (0 < balance low l) := by
    apply Bool.eq_iff_iff.mpr
    simp only [holder,decide_eq_true_eq]
  simp only [lineCheck, hd, Required, canMint, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, p, le_iff, held]
  by_cases h : 0 < balance low l
  · have z : ¬balance low l ≤ 0 := by omega
    cases fix <;> cases b : r.burn <;> simp [h,z,ok,denied]
  · have z : balance low l ≤ 0 := by omega
    simp [h,z,ok,denied]

def mirror (l : Line) : Line := ⟨l.raw.negate,l.highLimit,l.lowLimit⟩

theorem orientation_invariant (fix low : Bool) (r : Rights) (l : Line) (d : Decimal) :
    lineCheck fix (!low) r (mirror l) d = ok ↔ lineCheck fix low r l d = ok := by
  cases low <;> simp [line_iff,mirror,balance,destLimit,negate_value]

inductive Asset where
  | xrp
  | mpt (sequence issuer : Nat)
  | iou (currency issuer : Nat)
  deriving DecidableEq, Repr

structure Request where
  src : Nat
  dst : Nat
  asset : Asset
  sendMax : Option Asset
  -- Used only for the IOU branch.
  delivered : Decimal
  line : Option Line

def Direct (q : Request) : Prop := q.sendMax = none ∨ q.sendMax = some q.asset

def iouCheck (fix : Bool) (r : Rights) (q : Request) (issuer : Nat) : Int :=
  if issuer ≠ q.src ∧ issuer ≠ q.dst then denied
  else match q.line with
    | none => denied
    | some l => lineCheck fix (decide (q.src < q.dst)) r l q.delivered

def check (fix : Bool) (r : Rights) (q : Request) : Int :=
  if q.sendMax.isSome && decide (q.sendMax ≠ some q.asset) then denied
  else match q.asset with
    | .xrp => denied
    | .mpt _ issuer =>
      if r.mint && decide (issuer = q.src) then ok
      else if r.burn && decide (issuer = q.dst) then ok
      else denied
    | .iou _ issuer => iouCheck fix r q issuer

def Allowed (fix : Bool) (r : Rights) (q : Request) : Prop :=
  Direct q ∧
    match q.asset with
    | .xrp => False
    | .mpt _ issuer =>
        (r.mint = true ∧ issuer = q.src) ∨ (r.burn = true ∧ issuer = q.dst)
    | .iou _ issuer =>
        (issuer = q.src ∨ issuer = q.dst) ∧
        ∃ l, q.line = some l ∧
          let low := decide (q.src < q.dst)
          Required fix r (balance low l) (destLimit low l).value q.delivered.value

theorem check_iff (fix : Bool) (r : Rights) (q : Request) :
    check fix r q = ok ↔ Allowed fix r q := by
  have nodeny : denied ≠ ok := by decide
  have direct : (q.sendMax.isSome && decide (q.sendMax ≠ some q.asset)) = true ↔
      ¬Direct q := by cases h : q.sendMax <;> simp [Direct,h]
  unfold check Allowed
  by_cases h : Direct q
  · rw [if_neg (fun z => direct.mp z h)]
    simp only [h,true_and]
    cases q.asset with
    | xrp => simp [nodeny]
    | mpt _ issuer =>
      by_cases m : r.mint = true ∧ issuer = q.src
      · simp [m]
      · simp [m,nodeny]
    | iou _ issuer =>
      by_cases a : issuer = q.src
      · cases el : q.line <;> simp [iouCheck,a,el,nodeny,line_iff]
      · by_cases b : issuer = q.dst <;>
          cases el : q.line <;> simp [iouCheck,a,b,el,nodeny,line_iff]
  · rw [if_pos (direct.mpr h)]
    simp [h,nodeny]

theorem cleanup_refines {r : Rights} {q : Request} (h : check true r q = ok) :
    check false r q = ok := by
  rw [check_iff] at h ⊢
  refine ⟨h.1, ?_⟩
  have body := h.2
  cases t : q.asset <;> simp only [t] at body ⊢
  · exact body
  obtain ⟨endpoint,l,entry,burn,mint⟩ := body
  exact ⟨endpoint,l,entry,burn,fun condition => mint (.inl (by simpa using condition))⟩

theorem check_codes (fix : Bool) (r : Rights) (q : Request) :
    check fix r q = ok ∨ check fix r q = denied := by
  simp only [check,iouCheck,lineCheck]
  repeat' first | exact .inl rfl | exact .inr rfl | split

theorem denied_iff (fix : Bool) (r : Rights) (q : Request) :
    check fix r q = denied ↔ ¬Allowed fix r q := by
  rw [← check_iff]
  have h := check_codes fix r q
  unfold denied ok at *
  omega

/-- Exact mathematical split in the same decimal units. No rounding or
    ledger update is performed. -/
def redeemed (bal amount : Int) := min amount (max bal 0)
def issued (bal amount : Int) := amount - redeemed bal amount

theorem split_amount {amount : Int} (positive : 0 < amount) (bal : Int) :
    0 ≤ redeemed bal amount ∧ 0 ≤ issued bal amount ∧
    redeemed bal amount + issued bal amount = amount ∧
    (0 < redeemed bal amount ↔ 0 < bal) ∧ (0 < issued bal amount ↔ bal < amount) := by
  unfold issued redeemed
  omega

theorem cleanup_iff {amount : Int} (positive : 0 < amount) (r : Rights) (bal limit : Int) :
    Required true r bal limit amount ↔
    (0 < redeemed bal amount → r.burn = true) ∧
    (0 < issued bal amount → canMint r limit) := by
  obtain ⟨_,_,_,burn,mint⟩ := split_amount positive bal
  have h : bal ≤ 0 ∨ bal < amount ↔ bal < amount := by omega
  simp [burn,mint,Required,h]

theorem crossing_iff {amount bal : Int} (holder : 0 < bal) (cross : bal < amount)
    (fix : Bool) (r : Rights) (limit : Int) :
    Required fix r bal limit amount ↔
    r.burn = true ∧ (fix = true → r.mint = true ∧ 0 < limit) := by
  have z : ¬bal ≤ 0 := by omega
  simp [Required,canMint,holder,cross,z]

theorem within_iff {amount bal : Int} (holder : 0 < bal) (within : amount ≤ bal)
    (fix : Bool) (r : Rights) (limit : Int) :
    Required fix r bal limit amount ↔ r.burn = true := by
  have z : ¬bal ≤ 0 := by omega
  simp [Required,holder,Int.not_lt.mpr within,z]

theorem issuance_iff {bal : Int} (h : bal ≤ 0) (fix : Bool) (r : Rights)
    (limit amount : Int) :
    Required fix r bal limit amount ↔ r.mint = true ∧ 0 < limit := by
  simp [Required,canMint,h,Int.not_lt.mpr h]

theorem exact_change (r : Rights) (bal limit amount : Int) :
    Required false r bal limit amount ∧ ¬Required true r bal limit amount ↔
    0 < bal ∧ bal < amount ∧ r.burn = true ∧ ¬canMint r limit := by
  by_cases h : 0 < bal
  · by_cases c : bal < amount
    · simp [crossing_iff h c,h,c,canMint]
      exact fun b => .inl b
    · simp [within_iff h (Int.not_lt.mp c),c]
  · simp [issuance_iff (Int.not_lt.mp h),h]

theorem iou_iff {q : Request} {currency issuer : Nat} (asset : q.asset = .iou currency issuer)
    (direct : Direct q) (endpoint : issuer = q.src ∨ issuer = q.dst)
    {l : Line} (line : q.line = some l) (fix : Bool) (r : Rights) :
    check fix r q = ok ↔
    let low := decide (q.src < q.dst)
    Required fix r (balance low l) (destLimit low l).value q.delivered.value := by
  simp [check_iff,Allowed,asset,direct,endpoint,line]

theorem issuer_alias {x y : Request} {currency i j : Nat}
    (a : x.asset = .iou currency i) (b : y.asset = .iou currency j)
    (ei : i = x.src ∨ i = x.dst) (ej : j = y.src ∨ j = y.dst)
    (dx : Direct x) (dy : Direct y)
    (src : x.src = y.src) (dst : x.dst = y.dst) (line : x.line = y.line)
    (amount : x.delivered = y.delivered) (fix : Bool) (r : Rights) :
    check fix r x = ok ↔ check fix r y = ok := by
  rw [check_iff,check_iff]
  simp only [Allowed,a,b,dx,dy,ei,ej,true_and]
  rw [src,dst,line,amount]

theorem cleanup_change_iff (r : Rights) (q : Request) :
    check false r q = ok ∧ check true r q = denied ↔
    Direct q ∧ ∃ currency issuer l, q.asset = .iou currency issuer ∧
      (issuer = q.src ∨ issuer = q.dst) ∧ q.line = some l ∧
      let low := decide (q.src < q.dst)
      0 < balance low l ∧ balance low l < q.delivered.value ∧ r.burn = true ∧
      ¬canMint r (destLimit low l).value := by
  rw [check_iff,denied_iff]
  by_cases hd : Direct q
  · cases asset : q.asset with
    | xrp => simp [Allowed,asset]
    | mpt =>
      constructor
      · rintro ⟨a,b⟩
        exact (b (by simpa only [Allowed,asset] using a)).elim
      · simp [asset]
    | iou currency issuer =>
      by_cases e : issuer = q.src ∨ issuer = q.dst
      · cases line : q.line <;> simp [Allowed,asset,hd,line,e,exact_change,and_assoc]
      · simp [Allowed,asset,hd,e]
  · simp [Allowed,hd]

/-- Inputs supplied by delegate and permission lookup. A successful
    transaction-level check takes priority over the granular sandbox. -/
structure Caller where
  delegated : Bool
  entry : Bool
  txPermission : Bool
  granularSupported : Bool
  sandbox : Bool

def invoke (c : Caller) (fix : Bool) (r : Rights) (q : Request) : Int :=
  if !c.delegated then ok
  else if !c.entry then denied
  else if c.txPermission then ok
  else if !c.granularSupported then denied
  else if !(r.mint || r.burn) then denied
  else if !c.sandbox then denied
  else check fix r q

theorem invoke_iff (c : Caller) (fix : Bool) (r : Rights) (q : Request) :
    invoke c fix r q = ok ↔
    c.delegated = false ∨ c.entry = true ∧
      (c.txPermission = true ∨ (c.granularSupported = true ∧
        (r.mint = true ∨ r.burn = true) ∧ c.sandbox = true ∧ Allowed fix r q)) := by
  have nodeny : denied ≠ ok := by decide
  cases a : c.delegated <;> simp [invoke,a]
  cases b : c.entry <;> simp [b,nodeny]
  cases t : c.txPermission <;> simp [t]
  cases g : c.granularSupported <;> simp [g,nodeny]
  cases m : r.mint <;> cases z : r.burn <;> cases s : c.sandbox <;>
    simp [m,z,s,nodeny,check_iff]

end XRPL.GranularPayment

