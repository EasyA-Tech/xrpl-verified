import OracleSeries

/-! OracleSet and OracleDelete after decoding and keyed ledger reads.
    Times in the transaction and stored record are Unix seconds. The close
    time supplied to preclaim is in NetClock seconds. -/
namespace XRPL.OracleCheck

structure Packet where
  account : Nat
  doc : Nat
  time : Nat
  provider : Option (List Nat)
  uri : Option (List Nat)
  assetClass : Option (List Nat)
  data : List OracleSeries.Entry
  deriving DecidableEq, Repr

structure Row where
  owner : Nat
  doc : Option Nat
  time : Nat
  provider : List Nat
  uri : Option (List Nat)
  assetClass : List Nat
  data : List OracleSeries.Entry
  page : Nat
  deriving DecidableEq, Repr

def gate (enabled : Bool) : Int := if enabled then 0 else -273

def validLength (field : Option (List Nat)) (limit : Nat) : Bool :=
  match field with
  | none => true
  | some v => decide (0 < v.length ∧ v.length ≤ limit)

def flight (x : Packet) : Int :=
  if x.data.isEmpty then -253
  else if x.data.length > 10 then -252
  else if validLength x.provider 256 && validLength x.uri 256 &&
          validLength x.assetClass 16 then 0
  else -299

def deleteFlight : Int := 0

def deleteClaim (account : Nat) (old : Option Row) (hasAccount : Bool) : Int :=
  if !hasAccount then -96
  else match old with
    | none => 140
    | some r => if account ≠ r.owner then 144 else 0

def timeCheck (time close : Nat) : Int :=
  if time < 946684800 then 188
  else if close < 300 then 144
  else if time - 946684800 < close - 300 ∨ time - 946684800 > close + 300 then 188
  else 0

def series (x : Packet) (old : Option Row) : OracleSeries.Plan :=
  OracleSeries.plan ((old.map Row.data).getD []) x.data

def delta (x : Packet) (old : Option Row) : Int :=
  (OracleSeries.reserve (series x old).count : Int) -
    (match old with
    | none => 0
    | some r => (OracleSeries.reserve r.data.length : Int))

def consistent (field : Option (List Nat)) (v : List Nat) : Bool :=
  field.isNone || field == some v

def policy (x : Packet) (old : Option Row) : Int :=
  match old with
  | some r =>
    if x.time ≤ r.time then 188
    else if !(consistent x.provider r.provider && consistent x.assetClass r.assetClass) then -299
    else if (series x old).miss then 189
    else 0
  | none => if x.provider.isSome && x.assetClass.isSome then 0 else -299

def assess (x : Packet) (old : Option Row) (b : Int) (reserve : Int → Int) : Int :=
  if (series x old).count = 0 then 190
  else if (series x old).count > 10 then 191
  else if b < reserve (delta x old) then 141
  else 0

def claim (x : Packet) (old : Option Row) (close : Nat) (balance : Option Int)
    (reserve : Int → Int) : Int :=
  match balance with
  | none => -96
  | some b =>
    if timeCheck x.time close ≠ 0 then timeCheck x.time close
    else if !(OracleSeries.test old.isSome x.data) then -299
    else if policy x old ≠ 0 then policy x old
    else assess x old b reserve

theorem gate_iff {enabled : Bool} : gate enabled = 0 ↔ enabled = true := by
  cases enabled <;> decide

variable {x : Packet} {r : Row} {old : Option Row} {close time account : Nat}
  {balance : Option Int} {reserve : Int → Int} {b t : Int} {hasAccount : Bool}

theorem gate_disabled {enabled : Bool} : gate enabled = -273 ↔ enabled = false := by
  cases enabled <;> decide

def Size (v : Option (List Nat)) (n : Nat) : Prop :=
  ∀ s, v = some s → 0 < s.length ∧ s.length ≤ n

theorem validLength_iff {v : Option (List Nat)} {n : Nat} :
    validLength v n = true ↔ Size v n := by
  cases v <;> simp [validLength,Size]

def Fields (x : Packet) : Prop :=
  Size x.provider 256 ∧ Size x.uri 256 ∧ Size x.assetClass 16

theorem fields_iff :
    (validLength x.provider 256 && validLength x.uri 256 && validLength x.assetClass 16)
      = true ↔ Fields x := by
  simp only [Fields,Bool.and_eq_true,validLength_iff,and_assoc]

theorem branch (p : Prop) [Decidable p] (a b t : Int) :
    (if p then a else b) = t ↔ (p ∧ a = t) ∨ (¬p ∧ b = t) := by
  by_cases h : p <;> simp [h]

theorem flight_iff : flight x = 0 ↔
    0 < x.data.length ∧ x.data.length ≤ 10 ∧
    Size x.provider 256 ∧ Size x.uri 256 ∧ Size x.assetClass 16 := by
  simp only [flight,branch,fields_iff,Fields,List.isEmpty_iff]
  rw [← List.length_eq_zero_iff]
  simp [Nat.pos_iff_ne_zero]

theorem deleteClaim_iff :
    deleteClaim account old hasAccount = 0 ↔
    hasAccount = true ∧ ∃ row, old = some row ∧ account = row.owner := by
  cases hasAccount <;> cases old <;> simp [deleteClaim,branch]

theorem timeCheck_iff :
    timeCheck time close = 0 ↔
      300 ≤ close ∧ close + 946684500 ≤ time ∧ time ≤ close + 946685100 := by
  simp only [timeCheck,branch]
  simp
  omega

theorem consistent_iff {v : Option (List Nat)} {w : List Nat} :
    consistent v w = true ↔ v = none ∨ v = some w := by
  simp [consistent]

theorem policy_none :
    policy x none = 0 ↔ x.provider ≠ none ∧ x.assetClass ≠ none := by
  simp [policy,branch,Option.isSome_iff_ne_none]

theorem policy_some :
    policy x (some r) = 0 ↔
    r.time < x.time ∧ (x.provider = none ∨ x.provider = some r.provider) ∧
    (x.assetClass = none ∨ x.assetClass = some r.assetClass) ∧
    (series x (some r)).miss = false := by
  simp [policy,branch,consistent_iff,and_assoc]

theorem assess_iff : assess x old b reserve = 0 ↔
    0 < (series x old).count ∧ (series x old).count ≤ 10 ∧ reserve (delta x old) ≤ b := by
  simp only [assess,branch]
  simp
  omega

theorem claim_iff : claim x old close balance reserve = 0 ↔
    ∃ value, balance = some value ∧ timeCheck x.time close = 0 ∧
      OracleSeries.test old.isSome x.data = true ∧ policy x old = 0 ∧
      0 < (series x old).count ∧ (series x old).count ≤ 10 ∧ reserve (delta x old) ≤ value := by
  cases balance <;> simp [claim,branch,assess_iff]

theorem claim_some_iff : claim x old close (some b) reserve = 0 ↔
    timeCheck x.time close = 0 ∧ OracleSeries.test old.isSome x.data = true ∧
    policy x old = 0 ∧ 0 < (series x old).count ∧ (series x old).count ≤ 10 ∧
    reserve (delta x old) ≤ b := by
  simp [claim_iff]

theorem flight_result : flight x = t ↔
    (x.data = [] ∧ -253 = t) ∨
    (x.data.length > 10 ∧ -252 = t) ∨
    (0 < x.data.length ∧ x.data.length ≤ 10 ∧
      ((Fields x ∧ 0 = t) ∨ (¬Fields x ∧ -299 = t))) := by
  simp only [flight,branch,fields_iff,List.isEmpty_iff,← List.length_eq_zero_iff]
  by_cases h : x.data.length = 0
  · simp [h]
  by_cases g : x.data.length > 10
  · simp [h,g,Nat.not_le.mpr g]
  · simp [h,g,Nat.le_of_not_gt g,Nat.pos_of_ne_zero h]

theorem delete_result : deleteClaim account old hasAccount = t ↔
    (hasAccount = false ∧ -96 = t) ∨
    (hasAccount = true ∧ ((old = none ∧ 140 = t) ∨
      ∃ row, old = some row ∧
        ((account ≠ row.owner ∧ 144 = t) ∨ (account = row.owner ∧ 0 = t)))) := by
  cases hasAccount <;> cases old <;> simp [deleteClaim,branch,or_comm]

theorem time_result : timeCheck time close = t ↔
    (time < 946684800 ∧ 188 = t) ∨
    (946684800 ≤ time ∧ close < 300 ∧ 144 = t) ∨
    (946684800 ≤ time ∧ 300 ≤ close ∧
      (time < close + 946684500 ∨ close + 946685100 < time) ∧ 188 = t) ∨
    (300 ≤ close ∧ close + 946684500 ≤ time ∧ time ≤ close + 946685100 ∧ 0 = t) := by
  simp only [timeCheck,branch]
  omega

theorem boundary (h : 300 ≤ close) :
    timeCheck (close + 946684500) close = 0 ∧
    timeCheck (close + 946685100) close = 0 ∧
    timeCheck (close + 946684499) close = 188 ∧
    timeCheck (close + 946685101) close = 188 := by
  refine ⟨timeCheck_iff.mpr (by omega),timeCheck_iff.mpr (by omega),?_,?_⟩
  · apply time_result.mpr
    by_cases e : close = 300
    · exact .inl ⟨by omega,rfl⟩
    · exact .inr (.inr (.inl ⟨by omega,h,.inl (by omega),rfl⟩))
  · apply time_result.mpr
    exact .inr (.inr (.inl ⟨by omega,h,.inr (by omega),rfl⟩))

theorem last_close :
    (∃ stamp : Nat, stamp < 2^32 ∧ timeCheck stamp close = 0) ↔
    300 ≤ close ∧ close ≤ 3348282795 := by
  simp only [timeCheck_iff]
  constructor
  · rintro ⟨_,_,_,_,_⟩
    omega
  · intro g
    exact ⟨close + 946684500,by omega⟩

def Fresh (x : Packet) (old : Option Row) : Prop :=
  ∀ row, old = some row → row.time < x.time

def Metadata (x : Packet) (old : Option Row) : Prop :=
  match old with
  | some row => (x.provider = none ∨ x.provider = some row.provider) ∧
                (x.assetClass = none ∨ x.assetClass = some row.assetClass)
  | none => x.provider ≠ none ∧ x.assetClass ≠ none

def Found (x : Packet) (old : Option Row) : Prop :=
  old = none ∨ (series x old).miss = false

theorem policy_result : policy x old = t ↔
    (¬Fresh x old ∧ 188 = t) ∨
    (Fresh x old ∧ ((¬Metadata x old ∧ -299 = t) ∨
      (Metadata x old ∧ ((¬Found x old ∧ 189 = t) ∨ (Found x old ∧ 0 = t))))) := by
  cases old with
  | none =>
    simp [policy,branch,Fresh,Metadata,Found,Option.isSome_iff_ne_none,or_comm]
  | some row =>
    simp only [policy,branch,Fresh,Metadata,Found]
    rw [← consistent_iff,← consistent_iff]
    cases a : consistent x.provider row.provider <;>
      cases b : consistent x.assetClass row.assetClass <;> simp

theorem assess_result : assess x old b reserve = t ↔
    ((series x old).count = 0 ∧ 190 = t) ∨
    (0 < (series x old).count ∧ (((series x old).count > 10 ∧ 191 = t) ∨
      ((series x old).count ≤ 10 ∧
        ((b < reserve (delta x old) ∧ 141 = t) ∨ (reserve (delta x old) ≤ b ∧ 0 = t))))) := by
  simp [assess,branch,Nat.pos_iff_ne_zero]

theorem claim_result : claim x old close balance reserve = t ↔
    (balance = none ∧ -96 = t) ∨
    ∃ value, balance = some value ∧
      ((timeCheck x.time close ≠ 0 ∧ timeCheck x.time close = t) ∨
       (timeCheck x.time close = 0 ∧
        ((OracleSeries.test old.isSome x.data = false ∧ -299 = t) ∨
         (OracleSeries.test old.isSome x.data = true ∧
          ((policy x old ≠ 0 ∧ policy x old = t) ∨
           (policy x old = 0 ∧ assess x old value reserve = t)))))) := by
  cases balance <;> simp [claim,branch,or_comm]

theorem claim_failure (h : t ≠ 0) : claim x old close balance reserve = t ↔
    (balance = none ∧ -96 = t) ∨
    ∃ value, balance = some value ∧
      (timeCheck x.time close = t ∨ (timeCheck x.time close = 0 ∧
        ((OracleSeries.test old.isSome x.data = false ∧ -299 = t) ∨
         (OracleSeries.test old.isSome x.data = true ∧
          (policy x old = t ∨ (policy x old = 0 ∧ assess x old value reserve = t)))))) := by
  have nz (n : Int) : (n ≠ 0 ∧ n = t) ↔ n = t :=
    ⟨And.right,fun g => ⟨g.symm ▸ h,g⟩⟩
  simp only [claim_result,nz]

theorem claim_no_account : claim x old close balance reserve = -96 ↔ balance = none := by
  simp [claim_failure,time_result,policy_result,assess_result]

theorem claim_internal : claim x old close balance reserve = 144 ↔
    balance ≠ none ∧ 946684800 ≤ x.time ∧ close < 300 := by
  cases balance <;> simp [claim_failure,time_result,policy_result,assess_result]

theorem claim_bad_time : claim x old close balance reserve = 188 ↔
    balance ≠ none ∧ (timeCheck x.time close = 188 ∨
      (timeCheck x.time close = 0 ∧ OracleSeries.test old.isSome x.data = true ∧ ¬Fresh x old)) := by
  cases balance <;> simp [claim_failure,policy_result,assess_result]

theorem claim_malformed : claim x old close balance reserve = -299 ↔
    balance ≠ none ∧ timeCheck x.time close = 0 ∧
    (OracleSeries.test old.isSome x.data = false ∨
      (OracleSeries.test old.isSome x.data = true ∧ Fresh x old ∧ ¬Metadata x old)) := by
  cases balance <;> simp [claim_failure,time_result,policy_result,assess_result]

theorem claim_missing : claim x old close balance reserve = 189 ↔
    balance ≠ none ∧ timeCheck x.time close = 0 ∧
    OracleSeries.test old.isSome x.data = true ∧
    Fresh x old ∧ Metadata x old ∧ ¬Found x old := by
  cases balance <;> simp [claim_failure,time_result,policy_result,assess_result]

def Ready (x : Packet) (old : Option Row) (close : Nat) : Prop :=
  timeCheck x.time close = 0 ∧ OracleSeries.test old.isSome x.data = true ∧ policy x old = 0

theorem claim_empty : claim x old close balance reserve = 190 ↔
    balance ≠ none ∧ Ready x old close ∧ (series x old).count = 0 := by
  cases balance <;> simp [claim_failure,time_result,policy_result,assess_result,Ready,and_assoc]

theorem claim_large : claim x old close balance reserve = 191 ↔
    balance ≠ none ∧ Ready x old close ∧ 10 < (series x old).count := by
  cases balance <;> simp [claim_failure,time_result,policy_result,assess_result,Ready,and_assoc]
  omega

theorem claim_low : claim x old close balance reserve = 141 ↔
    ∃ value, balance = some value ∧ Ready x old close ∧
      0 < (series x old).count ∧ (series x old).count ≤ 10 ∧ value < reserve (delta x old) := by
  cases balance <;> simp [claim_failure,time_result,policy_result,assess_result,Ready,and_assoc]


variable {ys prior : List OracleSeries.Entry}

theorem flight_perm (p : x.data.Perm ys) : flight x = flight {x with data := ys} := by
  have em : x.data.isEmpty = ys.isEmpty :=
    Bool.eq_iff_iff.mpr (by simp only [List.isEmpty_iff,← List.length_eq_zero_iff,p.length_eq])
  simp only [flight,em,p.length_eq]

theorem test_perm_eq (existsRow : Bool) (p : x.data.Perm ys) :
    OracleSeries.test existsRow x.data = OracleSeries.test existsRow ys :=
  Bool.eq_iff_iff.mpr ⟨fun h => OracleSeries.test_perm h p,fun h => OracleSeries.test_perm h p.symm⟩

theorem claim_create_perm (p : x.data.Perm ys) :
    claim x none close balance reserve = claim {x with data := ys} none close balance reserve := by
  have eq := test_perm_eq false p
  cases good : OracleSeries.test false x.data with
  | false =>
    have no := eq.symm.trans good
    cases balance <;> simp [claim,good,no]
  | true =>
    have count : (series x none).count = (series {x with data := ys} none).count :=
      (OracleSeries.create_plan good).trans (p.length_eq.trans
        (OracleSeries.create_plan (eq.symm.trans good)).symm)
    cases balance <;> simp only [claim,Option.isSome_none,eq,policy,assess,delta,count]

theorem claim_update_perm (ok : OracleSeries.Distinct r.data)
    (q : r.data.Perm prior) (p : x.data.Perm ys) :
    claim x (some r) close balance reserve =
      claim {x with data := ys} (some {r with data := prior}) close balance reserve := by
  have eq := test_perm_eq true p
  cases good : OracleSeries.test true x.data with
  | false =>
    have no := eq.symm.trans good
    cases balance <;> simp [claim,good,no]
  | true =>
    have invariant := OracleSeries.plan_invariant ok good q p
    have count : (series x (some r)).count =
        (series {x with data := ys} (some {r with data := prior})).count := invariant.1
    have miss : (series x (some r)).miss =
        (series {x with data := ys} (some {r with data := prior})).miss := invariant.2
    cases balance <;>
      simp only [claim,Option.isSome_some,eq,policy,assess,delta,count,miss,q.length_eq]

theorem claim_perm (ok : ∀ row, old = some row → OracleSeries.Distinct row.data)
    (p : x.data.Perm ys) :
    claim x old close balance reserve = claim {x with data := ys} old close balance reserve := by
  cases old with
  | none => exact claim_create_perm p
  | some row => exact claim_update_perm (ok row rfl) (List.Perm.refl _) p

theorem claim_deletion (ok : OracleSeries.Distinct r.data) :
    claim x (some r) close balance reserve = 189 ↔
      balance ≠ none ∧ timeCheck x.time close = 0 ∧
      OracleSeries.test true x.data = true ∧ r.time < x.time ∧ Metadata x (some r) ∧
      ∃ e ∈ x.data, e.price = none ∧ OracleSeries.key e ∉ OracleSeries.keys r.data := by
  rw [claim_missing]
  simp only [Option.isSome_some]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun g => ?_
  have noMiss : Found x (some r) ↔
      ∀ e ∈ x.data, e.price = none → OracleSeries.key e ∈ OracleSeries.keys r.data := by
    simp [Found,series,OracleSeries.miss_iff ok (OracleSeries.test_distinct g)]
  simp [noMiss,Fresh,Classical.not_forall]


end XRPL.OracleCheck
