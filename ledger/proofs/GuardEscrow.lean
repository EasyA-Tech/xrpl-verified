import InvariantEscrow
import GuardLines

/-! Relate the generated word-level NoZeroEscrow result to the typed visitor
    for each accumulator and both amendment settings. -/
namespace XRPL.GuardEscrow
open InvariantCleanup (source target)
open InvariantAmounts
open InvariantEscrow (oldAmount newAmount Positive Good)
open InvariantWords (fits word)
open GuardLines (encode tag)
open Accounting (cap)

def isMPT : Amount → Bool
  | .token (.mpt ..) => true
  | _ => false

def invalidCurrency : Amount → Bool
  | .token (.iou c ..) => c == badCurrency
  | _ => false

/-- For IOUs the adapter compares only with zero. Use the actual signum
    to avoid rounding a decimal mantissa to an integer. -/
def scalar : Amount → Int
  | .xrp n => n
  | .token (.iou c b m e) => sign (.iou c b m e)
  | .token (.mpt b m) => mptValue b m

def Width (v : Row) : Prop :=
  (source v.1 = some 117 → fits (scalar (oldAmount v))) ∧
  (target v.1 = 117 → fits (scalar (newAmount v)))

def postWord (v : Row) : Word :=
  if target v.1 == 126 then v.2.outstanding
  else if target v.1 == 127 then v.2.mptAmount.getD 0
  else word (scalar (newAmount v))

def result (fixed prior : Bool) (v : Row) : Word :=
  GuardTerms.escrow_check prior fixed
    (source v.1).isNone (encode ((source v.1).getD 0))
    (native (oldAmount v)) (isMPT (oldAmount v)) (invalidCurrency (oldAmount v))
    (word (scalar (oldAmount v)))
    (encode (target v.1)) (native (newAmount v)) (isMPT (newAmount v))
    (invalidCurrency (newAmount v)) v.2.locked.isSome (postWord v) (v.2.locked.getD 0)

def step (fixed prior : Bool) (v : Row) : Bool := result fixed prior v == 0

def finalizer (fixed : Bool) (rs : List Row) : Bool := !(rs.foldl (step fixed) false)

def reject (a : Amount) (w : Word) : Bool :=
  w.sle 0#64 || (if native a then (100000000000000000#64).sle w
    else !isMPT a && invalidCurrency a)

variable {v : Row} {rs : List Row}

theorem tokens_fit (t : Token) : fits (scalar (.token t)) := by
  cases t with
  | iou c b m e =>
    simp only [scalar,sign,signum,fits]
    split <;> first | decide | split <;> decide
  | mpt b m =>
    have h := mpt_in_range b m
    unfold maximum at h
    simp only [fits,scalar]
    omega

theorem sign_exact (a : Amount) :
    scalar a ≤ 0 ↔ signed a ≤ 0 := by
  cases a with
  | xrp => rfl
  | token t =>
    cases t with
    | iou c b m e =>
      rw [← Int.not_lt,← Int.not_lt]
      exact not_congr (sign_iff (.iou c b m e)).2
    | mpt b m => rw [scalar,mpt_signed]; rfl

theorem precise (a : Amount) (h : fits (scalar a)) :
    reject a (word (scalar a)) = InvariantEscrow.bad a := by
  have supply : (100000000000000000#64).toInt = cap := by decide
  apply Bool.eq_iff_iff.mpr
  simp only [reject,Bool.or_eq_true,BitVec.sle_iff_toInt_le,
    BitVec.toInt_zero,InvariantWords.exact_word h,supply]
  cases a with
  | xrp n =>
    change fits n at h
    simp [native,scalar,InvariantEscrow.bad,BitVec.sle_iff_toInt_le,InvariantWords.exact_word h,supply]
  | token t =>
    cases t with
    | iou c b m e =>
      simp [native,scalar,isMPT,invalidCurrency,InvariantEscrow.bad]
    | mpt b m =>
      have bound := (mpt_in_range b m).2
      have pos := (sign_iff (.mpt b m)).2
      simp only [native,scalar,isMPT,invalidCurrency,InvariantEscrow.bad,
        Bool.false_eq_true,if_false,Bool.and_false,or_false,mpt_signed] 
      split <;> simp_all only [gt_iff_lt,decide_eq_true_eq,mpt_signed,iff_true] <;> omega

theorem check_word (w : Word) : w.slt 0#64 = checkAmount w := by
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.slt_iff_toInt_lt,BitVec.toInt_zero,← Bool.not_eq_false,checked_iff,
    ← signed_nonnegative,Int.not_le]

theorem compare_word (x y : Word) : x.ult y = decide (x.toNat < y.toNat) := by rfl

theorem old_selector (v : Row) :
    (!(source v.1).isNone && (encode ((source v.1).getD 0) == 117#16)) =
      (source v.1 == some 117) := by
  cases h : source v.1 with
  | none => rfl
  | some n =>
    change (encode n == 117#16) = (n == 117)
    exact tag _ _ (by decide)

theorem old_check (h : Width v) :
    (!(source v.1).isNone && ((encode ((source v.1).getD 0) == 117#16) &&
      reject (oldAmount v) (word (scalar (oldAmount v))))) =
    ((source v.1 == some 117) && InvariantEscrow.bad (oldAmount v)) := by
  rw [← Bool.and_assoc,old_selector]
  by_cases tagOld : source v.1 = some 117
  · rw [precise _ (h.1 tagOld)]
  · simp [beq_eq_false_iff_ne.mpr tagOld]

theorem new_check (h : Width v) :
    ((encode (target v.1) == 117#16) && reject (newAmount v) (postWord v)) =
      ((target v.1 == 117) && InvariantEscrow.bad (newAmount v)) := by
  have eq : (encode (target v.1) == 117#16) = (target v.1 == 117) := tag _ _ (by decide)
  rw [eq]
  by_cases tagNew : target v.1 = 117
  · simp [postWord,tagNew,precise _ (h.2 tagNew)]
  · simp [beq_eq_false_iff_ne.mpr tagNew]

theorem updated (prior : Bool) (v : Row) :
    (prior || ((source v.1 == some 117) && InvariantEscrow.bad (oldAmount v)) ||
      ((target v.1 == 117) && InvariantEscrow.bad (newAmount v))) =
    InvariantEscrow.escrowVisit prior v := by
  cases old : source v.1 == some 117 <;> cases new : target v.1 == 117 <;>
    simp only [InvariantEscrow.escrowVisit,old,new,Bool.false_and,Bool.true_and,Bool.or_false,
      Bool.false_eq_true,if_false,if_true]

def finishWord (fixed prior : Bool) (v : Row) : Bool :=
  let u := encode (target v.1)
  let w := postWord v
  let has := v.2.locked.isSome
  let lock := v.2.locked.getD 0
  let tested := prior || (((u == 126#16) || (u == 127#16)) &&
     (w.slt 0#64 || (has && lock.slt 0#64)))
  if (u == 126#16) && has then (fixed && tested) || w.ult lock else tested

theorem finish (fixed prior : Bool) (v : Row) :
    finishWord fixed prior v =
      (let issued := if target v.1 == 126 then InvariantEscrow.issuance fixed prior v.2 else prior
       if target v.1 == 127 then InvariantEscrow.holding issued v.2 else issued) := by
  have issue : (encode (target v.1) == 126#16) = (target v.1 == 126) := tag _ _ (by decide)
  have holder : (encode (target v.1) == 127#16) = (target v.1 == 127) := tag _ _ (by decide)
  simp only [finishWord,issue,holder,check_word,compare_word]
  by_cases issuance : target v.1 = 126
  · cases eq : v.2.locked <;> cases fixed <;>
      simp [issuance,postWord,InvariantEscrow.issuance,eq,Bool.or_assoc]
  · have i := beq_eq_false_iff_ne.mpr issuance
    by_cases token : target v.1 = 127
    · cases eq : v.2.locked <;>
        simp [token,postWord,InvariantEscrow.holding,eq,Bool.or_assoc]
    · have t := beq_eq_false_iff_ne.mpr token
      simp [i,t]

theorem returns (h : Width v) (fixed prior : Bool) :
    result fixed prior v = if !InvariantEscrow.visit fixed prior v then 1#64 else 0#64 := by
  let pre := !(source v.1).isNone && ((encode ((source v.1).getD 0) == 117#16) &&
      reject (oldAmount v) (word (scalar (oldAmount v))))
  let post := (encode (target v.1) == 117#16) && reject (newAmount v) (postWord v)
  change (if !finishWord fixed (prior || pre || post) v then 1#64 else 0#64) = _
  dsimp only [pre,post]
  rw [old_check h,new_check h,updated,finish]
  rfl

theorem steps (h : Width v) (fixed prior : Bool) :
    step fixed prior v = InvariantEscrow.visit fixed prior v := by
  rw [step,returns h,GuardLines.zero]

theorem fold (fixed : Bool) (rs : List Row) (prior : Bool) (h : ∀ v ∈ rs, Width v) :
    rs.foldl (step fixed) prior = rs.foldl (InvariantEscrow.visit fixed) prior := by
  induction rs generalizing prior with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.foldl_cons,steps (h v List.mem_cons_self)]
    exact ih _ (fun w hw => h w (List.mem_cons_of_mem v hw))

theorem finalizers (fixed : Bool) (rs : List Row) (h : ∀ v ∈ rs, Width v) :
    finalizer fixed rs = InvariantEscrow.run fixed rs := by
  rw [finalizer,fold _ _ _ h]; rfl

/-- Exact representability hypotheses on the mathematical native amounts.
    The issuance, holding, lock and IOU inputs need no numeric range
    hypotheses beyond their definitions. -/
def Before (c : Accounting.Change) : Prop :=
  ∀ n, c.before = some (.escrow (some n)) → fits n

def After (c : Accounting.Change) : Prop :=
  ∀ n, c.after = .escrow (some n) → fits n

def Retained (c : Accounting.Change) : Prop := c.deleted = true → After c

theorem width_iff (v : Row) : Width v ↔ Before v.1.edit ∧ After v.1.edit := by
  constructor
  · intro h
    constructor
    · intro n eq
      have fit := h.1 (by simp [source,eq,InvariantCleanup.tag])
      simpa [oldAmount,eq,InvariantEscrow.amount,scalar] using fit
    · intro n eq
      have fit := h.2 (by simp [target,eq,InvariantCleanup.tag])
      simpa [newAmount,eq,InvariantEscrow.amount,scalar] using fit
  · rintro ⟨pre,post⟩
    constructor
    · intro _
      cases eq : v.1.edit.before with
      | none => simpa only [oldAmount,eq,Option.getD_none,InvariantEscrow.amount] using
          tokens_fit v.2.oldToken
      | some e =>
        simp only [oldAmount,eq,Option.getD_some]
        cases e with
        | escrow value =>
          cases value with
          | none => exact tokens_fit _
          | some n => exact pre n eq
        | _ => exact tokens_fit _
    · intro _
      simp only [newAmount]
      cases eq : v.1.edit.after with
      | escrow value =>
        cases value with
        | none => exact tokens_fit _
        | some n => exact post n eq
      | _ => exact tokens_fit _

theorem qualified (ok : Good v) : Width v := by
  rw [width_iff]
  constructor
  · intro n eq
    have range := InvariantEscrow.xrp_before ok eq
    unfold fits
    unfold cap at range
    omega
  · intro n eq
    have range := InvariantEscrow.xrp_after ok eq
    unfold fits
    unfold cap at range
    omega

theorem bounded_iff (ok : Accounting.bounded v.1.edit) : Width v ↔ Retained v.1.edit := by
  rw [width_iff]
  constructor
  · exact fun h _ => h.2
  · intro clean
    have range := InvariantWords.limits ok
    constructor
    · intro n eq
      simpa [Accounting.debit,Accounting.held,eq] using range.1
    · cases del : v.1.edit.deleted with
      | true => exact clean del
      | false =>
        intro n eq
        simpa [Accounting.credit,Accounting.held,eq,del] using range.2

theorem fixed_iff (h : ∀ x ∈ rs, Width x) :
    finalizer true rs = true ↔ ∀ x ∈ rs, Good x := by
  rw [finalizers _ _ h,InvariantEscrow.run_fixed]

theorem legacy_iff (h : ∀ x ∈ rs, Width x) :
    finalizer false rs = true ↔ InvariantEscrow.Legacy rs := by
  rw [finalizers _ _ h,InvariantEscrow.run_legacy]

theorem sufficient (ok : ∀ x ∈ rs, Good x) (fixed : Bool) :
    finalizer fixed rs = true := by
  rw [finalizers _ _ (fun x hx => qualified (ok x hx))]
  have all := InvariantEscrow.run_fixed.mpr ok
  cases fixed
  · exact InvariantEscrow.fixed_implies_legacy all
  · exact all

open InvariantView (Context Attempt Ready changes)
open SHAMap (Key)

variable {x : Context} {t : Attempt} {rc fee : Int}

theorem rows_width (ok : Ready x t rc fee) (read : Key → Fields) :
    (∀ v ∈ rows x t read, Width v) ↔ ∀ c ∈ changes x t, Retained c := by
  have covered : ∀ v ∈ rows x t read, v.1.edit ∈ changes x t := by
    intro e h
    rw [← edits_eq x t read]
    exact List.mem_map_of_mem h
  constructor
  · intro good c mem
    rw [← edits_eq x t read] at mem
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mem
    exact (bounded_iff (ok.fields _ (covered w hw))).mp (good w hw)
  · intro holds w hw
    exact (bounded_iff (ok.fields _ (covered w hw))).mpr (holds _ (covered w hw))

theorem callbacks (ok : Ready x t rc fee) (read : Key → Fields)
    (erased : ∀ c ∈ changes x t, Retained c) :
    finalizer (Activation.enabled x.rules AmendmentTable.fixCleanup3_1_3.id) (rows x t read) =
      InvariantEscrow.check x.rules (rows x t read) :=
  finalizers _ _ ((rows_width ok read).mpr erased)

theorem no_deletions (ok : Ready x t rc fee) (read : Key → Fields)
    (live : ∀ c ∈ changes x t, c.deleted = false) :
    finalizer (Activation.enabled x.rules AmendmentTable.fixCleanup3_1_3.id) (rows x t read) =
      InvariantEscrow.check x.rules (rows x t read) :=
  callbacks ok read (fun c hc h => by rw [live c hc] at h; contradiction)

theorem fixed_on_keys (ok : Ready x t rc fee) (read : Key → Fields)
    (erased : ∀ c ∈ changes x t, Retained c) :
    finalizer true (rows x t read) = true ↔ ∀ k c,
      StateCell.visit (x.base k) (t.table.item k) = some c →
      Good (⟨c,t.lookups k⟩,read k) := by
  rw [fixed_iff ((rows_width ok read).mpr erased)]
  constructor
  · intro all k c hit
    exact all _ ((member_iff x t read ok.execution _).mpr ⟨k,c,hit,rfl⟩)
  · intro all e mem
    obtain ⟨k,c,hit,rfl⟩ := (member_iff x t read ok.execution e).mp mem
    exact all k c hit

/-- Scalar adapter tag. The summands have disjoint support. The term
    generator passes the five Boolean selectors separately to escrow_check. -/
def bit (b : Bool) : Word := if b then 1#64 else 0#64

def pack (kind : BitVec 16) (xrp mpt currency locked absent : Bool) : Word :=
  kind.zeroExtend 64 + (bit xrp <<< 16) + (bit mpt <<< 17) + (bit currency <<< 18) +
    (bit locked <<< 19) + (bit absent <<< 20)

theorem bit_count (b : Bool) : (bit b).toNat = b.toNat := by cases b <;> rfl

theorem packed_nat (kind : BitVec 16) (xrp mpt currency locked absent : Bool) :
    (pack kind xrp mpt currency locked absent).toNat =
      kind.toNat + xrp.toNat*2^16 + mpt.toNat*2^17 + currency.toNat*2^18 +
      locked.toNat*2^19 + absent.toNat*2^20 := by
  have k := kind.isLt
  have a := xrp.toNat_le
  have b := mpt.toNat_le
  have c := currency.toNat_le
  have d := locked.toNat_le
  have e := absent.toNat_le
  simp only [pack,BitVec.toNat_add,BitVec.toNat_shiftLeft,bit_count,
    Nat.shiftLeft_eq,BitVec.zeroExtend,BitVec.toNat_setWidth]
  omega

theorem bit_read (w : Word) (i : Nat) (b : Bool) :
    w.getLsbD i = b ↔ w.toNat / 2^i % 2 = b.toNat := by
  rw [BitVec.getLsbD,Nat.testBit_to_div_mod]
  cases b <;> simp <;> omega

theorem unpack (kind : BitVec 16) (xrp mpt currency locked absent : Bool) :
    let tagWord := pack kind xrp mpt currency locked absent
    tagWord.extractLsb 15 0 = kind ∧ tagWord.getLsbD 16 = xrp ∧
    tagWord.getLsbD 17 = mpt ∧ tagWord.getLsbD 18 = currency ∧
    tagWord.getLsbD 19 = locked ∧ tagWord.getLsbD 20 = absent ∧
    tagWord.extractLsb 63 21 = 0 := by
  have k := kind.isLt
  have a := xrp.toNat_le
  have b := mpt.toNat_le
  have c := currency.toNat_le
  have d := locked.toNat_le
  have e := absent.toNat_le
  simp only [BitVec.toNat_eq,BitVec.extractLsb_toNat,Nat.shiftRight_eq_div_pow,
    bit_read,packed_nat,show (0 : BitVec (63-21+1)).toNat = 0 by rfl]
  omega

def oldTag (v : Row) :=
  pack (encode ((source v.1).getD 0)) (native (oldAmount v)) (isMPT (oldAmount v))
    (invalidCurrency (oldAmount v)) false (source v.1).isNone

def newTag (v : Row) :=
  pack (encode (target v.1)) (native (newAmount v)) (isMPT (newAmount v))
    (invalidCurrency (newAmount v)) v.2.locked.isSome false

def invoke (prior fixed : Bool) (t a u c d : Word) :=
  GuardTerms.escrow_check prior fixed (t.getLsbD 20) (t.extractLsb 15 0)
    (t.getLsbD 16) (t.getLsbD 17) (t.getLsbD 18) a (u.extractLsb 15 0)
    (u.getLsbD 16) (u.getLsbD 17) (u.getLsbD 18) (u.getLsbD 19) c d

def packed (fixed prior : Bool) (v : Row) : Word :=
  invoke prior fixed (oldTag v) (word (scalar (oldAmount v))) (newTag v) (postWord v)
    (v.2.locked.getD 0)

theorem packed_eq (fixed prior : Bool) (v : Row) : packed fixed prior v = result fixed prior v := by
  obtain ⟨a,b,c,d,_,e,_⟩ := unpack (encode ((source v.1).getD 0)) (native (oldAmount v))
    (isMPT (oldAmount v)) (invalidCurrency (oldAmount v)) false (source v.1).isNone
  obtain ⟨f,g,h,i,j,_,_⟩ := unpack (encode (target v.1)) (native (newAmount v))
    (isMPT (newAmount v)) (invalidCurrency (newAmount v)) v.2.locked.isSome false
  simp only [packed,invoke,oldTag,newTag,a,b,c,d,e,f,g,h,i,j,result]

theorem packed_result (h : Width v) (fixed prior : Bool) :
    packed fixed prior v = if !InvariantEscrow.visit fixed prior v then 1#64 else 0#64 := by
  rw [packed_eq,returns h]

theorem packed_fold (fixed : Bool) (rs : List Row) (prior : Bool) (h : ∀ v ∈ rs, Width v) :
    rs.foldl (fun prev v => packed fixed prev v == 0) prior =
      rs.foldl (InvariantEscrow.visit fixed) prior := by
  simp only [packed_eq]
  exact fold _ _ _ h

/-- A successful fixed-mode typed visit itself entails every needed native
    width bound, including retained terminal amounts on deletion. -/
theorem fixed_pass (typed : InvariantEscrow.run true rs = true) :
    ∀ v ∈ rs, Width v ∧ ∀ prior, packed true prior v = if !prior then 1#64 else 0#64 := by
  intro v mem
  have valid := InvariantEscrow.run_fixed.mp typed v mem
  refine ⟨qualified valid,fun prior => ?_⟩
  have same : InvariantEscrow.visit true prior v = prior := by
    apply Bool.eq_iff_iff.mpr
    rw [← Bool.not_eq_false,InvariantEscrow.visit_fixed]
    simp [valid]
  rw [packed_result (qualified valid),same]

theorem accepted_fixed (typed : InvariantEscrow.check x.rules rs = true)
    (on : Activation.enabled x.rules AmendmentTable.fixCleanup3_1_3.id = true) :
    finalizer true rs = true :=
  sufficient ((InvariantEscrow.fixed_iff on).mp typed) true

/-- A larger unchanged accounting frame produces the identical order of
    adapter calls. This matters when the earlier assignment semantics apply. -/
theorem same_calls (hit : StateTable.run x.base t.ops = some t.table)
    (read : Key → Fields) (extra : List Key) :
    let cs := StateTable.events x.base t.table (StateTable.domain t.ops extra)
    cs.map (fun kc => ((⟨kc.2,t.lookups kc.1⟩,read kc.1) : Row)) = rows x t read := by
  simp only [rows,StateJournal.same_events hit extra []]

def NativeRange (b : StateTable.Base) (k : Key) : Prop :=
  ∀ n, b k = some (.escrow (some n)) → 0 < n ∧ n < cap

theorem selected_range (ok : Ready x t rc fee) (read : Key → Fields)
    (erased : ∀ c ∈ changes x t, Retained c)
    (pass : finalizer true (rows x t read) = true) (k : Key) :
    NativeRange (StateTable.result x.base t.table) k ↔ NativeRange x.base k := by
  cases h : StateCell.visit (x.base k) (t.table.item k) with
  | none =>
    unfold NativeRange StateTable.result
    rw [(StateCell.silent h).2]
  | some c =>
    have proven := (fixed_on_keys ok read erased).mp pass k c h
    obtain ⟨pre,after,_⟩ := StateCell.before_entry
      ((StateTable.run_valid ok.execution).1 k) h
    change Accounting.liveAfter c = StateTable.result x.base t.table k at after
    constructor
    · intro _ n eq
      exact InvariantEscrow.xrp_before proven (pre.trans eq)
    · intro _ n eq
      have live := after.trans eq
      refine InvariantEscrow.xrp_after proven ?_
      cases d : c.deleted <;> simp [Accounting.liveAfter,d] at live
      exact live

theorem word_edges :
    checkAmount (0#64) = false ∧ checkAmount (0x7fffffffffffffff#64) = false ∧
    checkAmount (0x8000000000000000#64) = true ∧ checkAmount (0xffffffffffffffff#64) = true ∧
    InvariantEscrow.holding false {} = false ∧
    InvariantEscrow.holding false {mptAmount := some 0,locked := some 0} = false ∧
    InvariantEscrow.issuance true false {outstanding := 1, locked := some 1} = false ∧
    InvariantEscrow.issuance true false {outstanding := 1, locked := some 2} = true := by decide

theorem escrow_edges :
    InvariantEscrow.bad (.xrp 0) = true ∧
    InvariantEscrow.bad (.xrp 1) = false ∧
    InvariantEscrow.bad (.xrp (cap-1)) = false ∧
    InvariantEscrow.bad (.xrp cap) = true ∧
    InvariantEscrow.bad (.token (.iou badCurrency false 1000000000000000 (-15))) = true ∧
    InvariantEscrow.bad (.token (.mpt false 0)) = true ∧
    InvariantEscrow.bad (.token (.mpt false 0x7fffffffffffffff)) = false := by decide

end XRPL.GuardEscrow
