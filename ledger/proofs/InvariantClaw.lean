import ClawAmount
import InvariantPseudo
import InvariantView

/-! ValidClawback. Before counters and both references are independent.
    Deletions leave the previous terminal reference untouched. -/
namespace XRPL.InvariantClaw
open SHAMap (Hash Key Blob zeroDigest)
open InvariantCleanup (Event target source)
open Activation (Rules enabled)
open ClawAmount (Decimal signum units negate)
open TreeUpdate (sameKey sameKey_iff)

abbrev Account := BitVec 160
abbrev Currency := BitVec 160
abbrev ID := BitVec 192

structure Token where
  account : Account := 0
  issuance : ID := 0
  balance : BitVec 64 := 0

structure Fields where
  oldBalance : Decimal := {}
  newBalance : Decimal := {}
  oldToken : Token := {}
  newToken : Token := {}

abbrev Row := Key × Event × Fields

inductive Asset where
  | iou (holder : Account) (currency : Currency) (amount : Decimal)
  | mpt (id : ID) (negative : Bool) (mantissa : BitVec 64)

structure Env where
  issuer : Account := 0
  asset : Asset := .iou 0 0 {}
  holder : Option Account := none
  hash : Hash := fun _ => zeroDigest
  readLine : Key → Option Decimal := fun _ => none
  hook : Account → Account → Decimal → Decimal := fun _ _ x => x
  subtract : ClawAmount.Subtract := fun _ _ => {}

def clawback : Nat := 30
def line : Nat := 114
def mpt : Nat := 127
def mode (r : Rules) := enabled r AmendmentTable.featureMPTokensV2.id

def input (a b : Account) (c : Currency) : Blob :=
  TxMap.bytes (InvariantPseudo.lineInput a.toNat b.toNat c.toNat)

def key (env : Env) (holder : Account) (currency : Currency) :=
  env.hash (input holder env.issuer currency)

def orient (h i : Account) (x : Decimal) :=
  if h > i then negate x else x

/-- Simple balance, IgnoreFreeze, nonnative currency. The hook is called
    even on the zero returned for a missing line. -/
def accountHolds (env : Env) (h : Account) (c : Currency) : Decimal :=
  let raw := (env.readLine (key env h c)).getD {}
  env.hook h env.issuer (orient h env.issuer raw)

structure Slot where
  count : BitVec 32 := 0
  prior : Option Row := none
  live : Option Row := none

def was (tag : Nat) (e : Row) := source e.2.1 == some tag
def remains (tag : Nat) (e : Row) := !e.2.1.edit.deleted && target e.2.1 == tag

def update (tag : Nat) (s : Slot) (e : Row) : Slot :=
  ⟨if was tag e then s.count + 1 else s.count,
    if was tag e then some e else s.prior,
    if remains tag e then some e else s.live⟩

structure Acc where
  iou : Slot := {}
  token : Slot := {}

def visit (s : Acc) (e : Row) : Acc :=
  ⟨update line s.iou e,update mpt s.token e⟩

def balance (env : Env) (h : Account) (c : Currency) (before : Bool) :
    Option Row → Option Decimal
  | none => some {}
  | some e =>
    let tag := if before then was line e else target e.2.1 == line
    if !tag || !sameKey e.1 (key env h c) then none
    else some (orient h env.issuer (if before then e.2.2.oldBalance else e.2.2.newBalance))

def issued (v2 : Bool) (env : Env) (s : Slot) (h : Account) (c : Currency) (q : Decimal) :=
  if signum (accountHolds env h c) < 0 then false
  else if s.prior.isNone then !v2
  else match balance env h c true s.prior, balance env h c false s.live with
    | some b,some a => if ClawAmount.iou env.subtract b a q then true else !v2
    | _,_ => !v2

def matchesToken (h : Account) (id : ID) (x : Token) :=
  x.account == h && x.issuance == id

def tokens (v2 : Bool) (env : Env) (s : Slot) (id : ID) (neg : Bool) (q : BitVec 64) :=
  match env.holder with
  | none => !v2
  | some h => match s.prior,s.live with
    | some b,some a =>
      let x := b.2.2.oldToken
      let y := a.2.2.newToken
      if !matchesToken h id x || !matchesToken h id y then !v2
      else if ClawAmount.token x.balance y.balance q neg then true else !v2
    | _,_ => !v2

def assetCheck (v2 : Bool) (env : Env) (s : Acc) :=
  match env.asset with
  | .iou h c q => issued v2 env s.iou h c q
  | .mpt id neg q => tokens v2 env s.token id neg q

def finalize (r : Rules) (tx : Nat) (rc : Int) (env : Env) (s : Acc) : Bool :=
  if tx ≠ clawback then true
  else if rc = 0 then
    if s.iou.count > 1 then false
    else if s.token.count > 1 then false
    else if s.iou.count ≠ 0 ∧ s.token.count ≠ 0 ∧ mode r then false
    else if s.iou.count = 1 ∨ (mode r = true ∧ s.token.count = 1) then assetCheck (mode r) env s
    else true
  else if s.iou.count ≠ 0 then false
  else if s.token.count ≠ 0 then false
  else true

def check (r : Rules) (tx : Nat) (rc : Int) (env : Env) (rs : List Row) : Bool :=
  finalize r tx rc env (rs.foldl visit {})

def attach (x : InvariantView.Context) (t : InvariantView.Attempt) (fields : Key → Fields) :
    List Row :=
  (StateTable.events x.base t.table (StateTable.domain t.ops [])).map
    fun kc => (kc.1,⟨kc.2,t.lookups kc.1⟩,fields kc.1)

theorem aligned (x : InvariantView.Context) (t : InvariantView.Attempt) (fields : Key → Fields) :
    (attach x t fields).map (fun e => e.2.1) = InvariantView.records x t ∧
      ((attach x t fields).map Prod.fst).Nodup := by
  simp only [attach,List.map_map]
  exact ⟨rfl,StateTable.event_unique ..⟩

theorem narrow {x : InvariantView.Context} {t : InvariantView.Attempt} {rc fee : Int}
    (ok : InvariantView.Ready x t rc fee) (fields : Key → Fields) :
    (attach x t fields).length < 2^32 := by
  have len := congrArg List.length (aligned x t fields).1
  rw [List.length_map,InvariantView.records_count] at len
  rw [len]
  exact ok.size

theorem input_bytes (a b : Account) (c : Currency) :
    (input a b c).map Fin.val = InvariantPseudo.lineInput a.toNat b.toNat c.toNat := by
  apply TxMap.bytes_exact
  simp only [InvariantPseudo.lineInput,List.forall_mem_append,List.forall_mem_cons]
  exact ⟨⟨⟨⟨by decide,by decide,by simp⟩,NativeWire.putBE_bytes _ _⟩,
    NativeWire.putBE_bytes _ _⟩,NativeWire.putBE_bytes _ _⟩

theorem input_iff {a b x y : Account} {c z : Currency} :
    input a b c = input x y z ↔
      ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) ∧ c = z := by
  have aux := InvariantPseudo.line_exact (x := a.toNat) (y := b.toNat) (c := c.toNat)
    (u := x.toNat) (w := y.toNat) (d := z.toNat) a.isLt b.isLt c.isLt x.isLt y.isLt z.isLt
  simp only [← BitVec.toNat_eq] at aux
  constructor
  · intro eq
    apply aux.mp
    rw [← input_bytes,← input_bytes,eq]
  intro h
  rw [input,input,aux.mpr h]

theorem orient_units (a b : Account) (v : Decimal) :
    units (orient a b v) = if a > b then -units v else units v := by
  unfold orient; split <;> simp [ClawAmount.negate_units]

def priorRows (tag : Nat) (rs : List Row) := rs.filter (was tag)
def liveRows (tag : Nat) (rs : List Row) := rs.filter (remains tag)
def summary (tag : Nat) (rs : List Row) : Slot :=
  ⟨BitVec.ofNat 32 (priorRows tag rs).length,
    (priorRows tag rs).getLast?,(liveRows tag rs).getLast?⟩
def snapshot (rs : List Row) : Acc := ⟨summary line rs,summary mpt rs⟩

variable {r : Rules} {env : Env} {rs : List Row} {e : Row} {tag tx : Nat} {rc : Int}

theorem summary_step (tag : Nat) (rs : List Row) (e : Row) :
    summary tag (rs ++ [e]) = update tag (summary tag rs) e := by
  cases hb : was tag e <;> cases ha : remains tag e <;>
    simp [summary,update,priorRows,liveRows,hb,ha,List.getLast?_append,BitVec.ofNat_add]

theorem scan (rs : List Row) : rs.foldl visit {} = snapshot rs := by
  have general (xs : List Row) : ∀ ys, xs.foldl visit (snapshot ys) = snapshot (ys ++ xs) := by
    induction xs with
    | nil => simp
    | cons e es ih =>
      intro ys
      have step : visit (snapshot ys) e = snapshot (ys ++ [e]) := by
        simp only [visit,snapshot,summary_step]
      rw [List.foldl_cons,step,ih,List.append_assoc,List.singleton_append]
  exact general rs []

theorem was_iff : was tag e = true ↔ source e.2.1 = some tag := by simp [was]

theorem remains_iff : remains tag e = true ↔
    e.2.1.edit.deleted = false ∧ target e.2.1 = tag := by simp [remains]

theorem prior_mem (h : (summary tag rs).prior = some e) :
    e ∈ rs ∧ source e.2.1 = some tag := by
  obtain ⟨xs,eq⟩ := List.getLast?_eq_some_iff.mp h
  have yes : e ∈ priorRows tag rs := by simp [eq]
  exact ⟨(List.mem_filter.mp yes).1,was_iff.mp (List.mem_filter.mp yes).2⟩

theorem live_mem (h : (summary tag rs).live = some e) :
    e ∈ rs ∧ e.2.1.edit.deleted = false ∧ target e.2.1 = tag := by
  obtain ⟨xs,eq⟩ := List.getLast?_eq_some_iff.mp h
  have yes : e ∈ liveRows tag rs := by simp [eq]
  exact ⟨(List.mem_filter.mp yes).1,remains_iff.mp (List.mem_filter.mp yes).2⟩

theorem count_eq (tag : Nat) (size : rs.length < 2^32) :
    (summary tag rs).count.toNat = (priorRows tag rs).length := by
  have lt : (priorRows tag rs).length < 2^32 :=
    Nat.lt_of_le_of_lt (List.length_filter_le ..) size
  simp [summary,Nat.mod_eq_of_lt lt]

theorem prior_none : (summary tag rs).prior = none ↔ priorRows tag rs = [] :=
  List.getLast?_eq_none_iff

theorem live_none : (summary tag rs).live = none ↔ liveRows tag rs = [] :=
  List.getLast?_eq_none_iff

def IOUExact (env : Env) (s : Slot) (h : Account) (c : Currency) (q : Decimal) : Prop :=
  0 ≤ units (accountHolds env h c) ∧ s.prior ≠ none ∧
    ∃ b a, balance env h c true s.prior = some b ∧ balance env h c false s.live = some a ∧
      0 < units q ∧ ClawAmount.less b a = false ∧
      a = env.subtract b (ClawAmount.minimum b q)

def TokenExact (env : Env) (s : Slot) (id : ID) (neg : Bool) (q : BitVec 64) : Prop :=
  ∃ h b a, env.holder = some h ∧ s.prior = some b ∧ s.live = some a ∧
    b.2.2.oldToken.account = h ∧ a.2.2.newToken.account = h ∧
    b.2.2.oldToken.issuance = id ∧ a.2.2.newToken.issuance = id ∧
    neg = false ∧ q ≠ 0 ∧ a.2.2.newToken.balance.toNat = b.2.2.oldToken.balance.toNat - q.toNat

def Exact (env : Env) (s : Acc) : Prop :=
  match env.asset with
  | .iou h c q => IOUExact env s.iou h c q
  | .mpt id neg q => TokenExact env s.token id neg q

def Legacy (env : Env) : Prop :=
  match env.asset with
  | .iou h c _ => 0 ≤ units (accountHolds env h c)
  | .mpt .. => True

variable {s : Slot} {h : Account} {c : Currency} {q : Decimal}
  {id : ID} {neg : Bool} {n : BitVec 64}

theorem issued_iff : issued true env s h c q = true ↔ IOUExact env s h c q := by
  have pos : ¬signum (accountHolds env h c) < 0 ↔ 0 ≤ units (accountHolds env h c) := by
    rw [(ClawAmount.sign_exact _).1,Int.not_lt]
  cases prior : s.prior with
  | none => simp [issued,IOUExact,prior]
  | some v =>
    unfold issued IOUExact
    rw [prior]
    cases balance env h c true (some v) <;> cases balance env h c false s.live <;>
      simp [ClawAmount.iou_iff,pos,(ClawAmount.sign_exact _).1]

theorem tokens_iff : tokens true env s id neg n = true ↔ TokenExact env s id neg n := by
  cases holder : env.holder <;> cases old : s.prior <;> cases live : s.live <;>
    simp [tokens,TokenExact,holder,old,live,matchesToken,ClawAmount.token_iff, -Prod.exists]
  simp [and_assoc,and_left_comm,and_comm]

theorem exact_iff (env : Env) (state : Acc) : assetCheck true env state = true ↔ Exact env state := by
  cases kind : env.asset <;> simp [assetCheck,Exact,kind,issued_iff,tokens_iff]

theorem legacy_iff (env : Env) (state : Acc) : assetCheck false env state = true ↔ Legacy env := by
  cases kind : env.asset with
  | iou h c q =>
    simp only [assetCheck,Legacy,kind,issued,(ClawAmount.sign_exact _).1]
    split
    · rename_i low; simp [Int.not_le.mpr low]
    rename_i ok
    simp only [Int.not_lt.mp ok]
    split <;> simp
    split <;> rfl
  | mpt id neg n =>
    cases holder : env.holder <;> cases old : state.token.prior <;> cases live : state.token.live <;>
      simp [assetCheck,Legacy,kind,tokens,holder,old,live]

/-- Ignore a different transaction. With the feature disabled, token-only
    observations cannot enter the amount check and a mixed pair can. -/
def Allowed (r : Rules) (tx : Nat) (rc : Int) (env : Env) (state : Acc) (lines tokens : Nat) :
    Prop :=
  tx = clawback →
    if rc ≠ 0 then lines = 0 ∧ tokens = 0
    else if mode r then lines + tokens = 0 ∨ (lines + tokens = 1 ∧ Exact env state)
    else lines ≤ 1 ∧ tokens ≤ 1 ∧ (lines = 1 → Legacy env)

theorem zero_word (w : BitVec 32) : w = 0#32 ↔ w.toNat = 0 := BitVec.toNat_eq
theorem one_word (w : BitVec 32) : w = 1#32 ↔ w.toNat = 1 := BitVec.toNat_eq

theorem final_iff (state : Acc) : finalize r tx rc env state = true ↔
    Allowed r tx rc env state state.iou.count.toNat state.token.count.toNat := by
  by_cases isClaw : tx = clawback
  · subst tx
    by_cases success : rc = 0
    · subst rc
      by_cases lines : state.iou.count > 1
      · have hi : 1 < state.iou.count.toNat := BitVec.lt_def.mp lines
        cases bit : mode r <;> simp [finalize,Allowed,lines,bit,BitVec.le_def,BitVec.lt_def] <;> omega
      by_cases toks : state.token.count > 1
      · have hi : 1 < state.token.count.toNat := BitVec.lt_def.mp toks
        cases bit : mode r <;> simp [finalize,Allowed,lines,toks,bit,BitVec.le_def,BitVec.lt_def] <;> omega
      have l : state.iou.count.toNat = 0 ∨ state.iou.count.toNat = 1 := by
        have hi := mt (BitVec.lt_def (x := 1#32) (y := state.iou.count)).mpr lines
        change ¬1 < state.iou.count.toNat at hi
        omega
      have m : state.token.count.toNat = 0 ∨ state.token.count.toNat = 1 := by
        have hi := mt (BitVec.lt_def (x := 1#32) (y := state.token.count)).mpr toks
        change ¬1 < state.token.count.toNat at hi
        omega
      cases bit : mode r <;> rcases l with l|l <;> rcases m with m|m <;>
        simp [finalize,Allowed,lines,toks,bit,Ne,zero_word,one_word,l,m,exact_iff,legacy_iff,BitVec.le_def,BitVec.lt_def]
    simp [finalize,Allowed,success,Ne,zero_word]
  simp [finalize,Allowed,isClaw]

theorem check_iff : check r tx rc env rs = true ↔
    Allowed r tx rc env (snapshot rs)
      ((priorRows line rs).length % 2^32) ((priorRows mpt rs).length % 2^32) := by
  rw [check,scan,final_iff]
  simp [snapshot,summary]

theorem check_bounded_iff (size : rs.length < 2^32) :
    check r tx rc env rs = true ↔ Allowed r tx rc env (snapshot rs)
      (priorRows line rs).length (priorRows mpt rs).length := by
  rw [check,scan,final_iff]
  simp only [snapshot,count_eq _ size]

theorem bypass (other : tx ≠ clawback) : check r tx rc env rs = true := by
  simp [check_iff,Allowed,other]

theorem failed_iff (size : rs.length < 2^32) (failure : rc ≠ 0) :
    check r clawback rc env rs = true ↔
      priorRows line rs = [] ∧ priorRows mpt rs = [] := by
  simp [check_bounded_iff size,Allowed,failure]

theorem legacy_success (size : rs.length < 2^32) (off : mode r = false) :
    check r clawback 0 env rs = true ↔ (priorRows line rs).length ≤ 1 ∧
      (priorRows mpt rs).length ≤ 1 ∧ ((priorRows line rs).length = 1 → Legacy env) := by
  simp [check_bounded_iff size,Allowed,off]

theorem v2_success (size : rs.length < 2^32) (onBit : mode r = true) :
    check r clawback 0 env rs = true ↔
      (priorRows line rs).length + (priorRows mpt rs).length = 0 ∨
      ((priorRows line rs).length + (priorRows mpt rs).length = 1 ∧ Exact env (snapshot rs)) := by
  simp [check_bounded_iff size,Allowed,onBit]

def Untouched (rs : List Row) : Prop :=
  priorRows line rs = [] ∧ priorRows mpt rs = []

theorem no_prior (tag : Nat) : priorRows tag rs = [] ↔
    ∀ e ∈ rs, source e.2.1 ≠ some tag := by
  simp [priorRows,List.filter_eq_nil_iff,was]

theorem untouched (size : rs.length < 2^32) (no : Untouched rs) :
    check r tx rc env rs = true := by
  simp [check_bounded_iff size,Allowed,no.1,no.2]

theorem prior_single (total : (priorRows tag rs).length ≤ 1) (hit : (summary tag rs).prior = some e) :
    priorRows tag rs = [e] := by
  obtain ⟨tail,eq⟩ := List.getLast?_eq_some_iff.mp hit
  simp [eq] at total
  simp [eq,total]

theorem exact_line (kind : env.asset = .iou h c q) (exactOK : Exact env (snapshot rs))
    (total : (priorRows line rs).length + (priorRows mpt rs).length = 1) :
    priorRows mpt rs = [] ∧ ∃ b, priorRows line rs = [b] ∧
      b.1 = key env h c ∧ 0 ≤ units (accountHolds env h c) ∧
      ∃ a, balance env h c false (summary line rs).live = some a ∧
        ClawAmount.iou env.subtract (orient h env.issuer b.2.2.oldBalance) a q = true := by
  rw [Exact,kind] at exactOK
  change IOUExact env (summary line rs) h c q at exactOK
  obtain ⟨nonneg,before,x,a,hit,live,arithmetic⟩ := exactOK
  cases old : (summary line rs).prior with
  | none => exact (before old).elim
  | some b =>
    have one := prior_single (by omega) old
    have no : priorRows mpt rs = [] := by simp [one] at total; exact total
    have isLine := was_iff.mpr (prior_mem old).2
    simp [old,balance,isLine,sameKey_iff] at hit
    obtain ⟨identity,rfl⟩ := hit
    exact ⟨no,b,one,identity,nonneg,a,live,ClawAmount.iou_iff.mpr arithmetic⟩

theorem exact_token (kind : env.asset = .mpt id neg n) (exactOK : Exact env (snapshot rs))
    (total : (priorRows line rs).length + (priorRows mpt rs).length = 1) :
    priorRows line rs = [] ∧ ∃ h b a,
      env.holder = some h ∧ priorRows mpt rs = [b] ∧ (summary mpt rs).live = some a ∧
      b.2.2.oldToken.account = h ∧ a.2.2.newToken.account = h ∧
      b.2.2.oldToken.issuance = id ∧ a.2.2.newToken.issuance = id ∧
      ClawAmount.token b.2.2.oldToken.balance a.2.2.newToken.balance n neg = true := by
  rw [Exact,kind] at exactOK
  change TokenExact env (summary mpt rs) id neg n at exactOK
  obtain ⟨h,b,a,holder,old,live,hb,ha,ib,ia,debit⟩ := exactOK
  have one := prior_single (by omega) old
  have no : priorRows line rs = [] := by simp [one] at total; exact total
  exact ⟨no,h,b,a,holder,one,live,hb,ha,ib,ia,ClawAmount.token_iff.mpr debit⟩

theorem active_exact (size : rs.length < 2^32) (onBit : mode r = true)
    (yes : check r clawback 0 env rs = true) (active : ¬ Untouched rs) :
    (priorRows line rs).length + (priorRows mpt rs).length = 1 ∧ Exact env (snapshot rs) := by
  rcases (v2_success size onBit).mp yes with zero | hit
  · simp at zero; exact (active zero).elim
  exact hit

theorem stronger {old : Rules} (size : rs.length < 2^32) (onBit : mode r = true)
    (off : mode old = false) (yes : check r tx rc env rs = true) :
    check old tx rc env rs = true := by
  by_cases txOK : tx = clawback
  · subst tx
    by_cases success : rc = 0
    · subst rc
      by_cases no : Untouched rs
      · exact untouched size no
      obtain ⟨total,exactOK⟩ := active_exact size onBit yes no
      apply (legacy_success size off).mpr
      refine ⟨by omega,by omega,?_⟩
      intro _
      cases kind : env.asset with
      | mpt => simp [Legacy,kind]
      | iou h c q =>
        rw [Exact,kind] at exactOK
        rw [Legacy,kind]
        exact exactOK.1
    exact (failed_iff size success).mpr ((failed_iff size success).mp yes)
  exact bypass txOK

/-- Extra hypothesis used to pair the saved references, separately
    discharged for a typed change set with no inserts of this kind. -/
def Stable (tag : Nat) (rs : List Row) : Prop :=
  ∀ e ∈ rs, target e.2.1 = tag ↔ source e.2.1 = some tag

theorem stable_of_types (types : ∀ e ∈ rs, InvariantCleanup.typeOK e.2.1 = true)
    (noNew : ∀ e ∈ rs, target e.2.1 = tag → e.2.1.edit.before.isSome = true) :
    Stable tag rs := by
  intro e mem
  have typed := ((InvariantCleanup.type_iff _).mp (types e mem)).1
  constructor
  · intro eq
    have old := noNew e mem eq
    cases before : e.2.1.edit.before with
    | none => simp [before] at old
    | some v =>
      have trueSource : source e.2.1 = some (InvariantCleanup.tag e.2.1.facts.oldOther v) := by
        simp [source,before]
      exact trueSource.trans (congrArg some ((typed _ trueSource).trans eq))
  intro wasTag
  exact (typed _ wasTag).symm

theorem live_filter (stable : Stable tag rs) :
    liveRows tag rs = (priorRows tag rs).filter fun a => !a.2.1.edit.deleted := by
  unfold liveRows priorRows
  rw [List.filter_filter]
  apply List.filter_congr
  intro e mem
  apply Bool.eq_iff_iff.mpr
  simp [remains,was,stable e mem,and_comm]

theorem paired (stable : Stable tag rs) (one : priorRows tag rs = [e]) :
    (summary tag rs).live = if e.2.1.edit.deleted then none else some e := by
  cases gone : e.2.1.edit.deleted <;> simp [summary,live_filter stable,one,gone]

theorem token_effect (size : rs.length < 2^32) (onBit : mode r = true)
    (yes : check r clawback 0 env rs = true) (active : ¬ Untouched rs)
    (kind : env.asset = .mpt id neg n) (stable : Stable mpt rs) :
    priorRows line rs = [] ∧ neg = false ∧ n ≠ 0 ∧
    ∃ h b, env.holder = some h ∧ priorRows mpt rs = [b] ∧ liveRows mpt rs = [b] ∧
      b.2.1.edit.deleted = false ∧ b.2.2.oldToken.account = h ∧ b.2.2.newToken.account = h ∧
      b.2.2.oldToken.issuance = id ∧ b.2.2.newToken.issuance = id ∧
      b.2.2.newToken.balance.toNat = b.2.2.oldToken.balance.toNat - n.toNat ∧
      b.2.2.newToken.balance.toNat + min b.2.2.oldToken.balance.toNat n.toNat =
        b.2.2.oldToken.balance.toNat ∧ (b.2.2.newToken.balance = 0 ↔ b.2.2.oldToken.balance ≤ n) ∧
      (b.2.2.newToken.balance < b.2.2.oldToken.balance ↔ b.2.2.oldToken.balance ≠ 0) := by
  obtain ⟨total,exactOK⟩ := active_exact size onBit yes active
  obtain ⟨no,h,b,a,holder,one,live,hb,ha,ib,ia,ok⟩ := exact_token kind exactOK total
  rw [paired stable one] at live
  cases del : b.2.1.edit.deleted
  · simp [del] at live
    subst a
    obtain ⟨sign,pos,debit⟩ := ClawAmount.token_iff.mp ok
    exact ⟨no,sign,pos,h,b,holder,one,by simp [live_filter stable,one,del],del,hb,ha,ib,ia,debit,
      (ClawAmount.exact_debit ok).2⟩
  simp [del] at live

def beforeValue (env : Env) (h : Account) (e : Row) := orient h env.issuer e.2.2.oldBalance

def afterValue (env : Env) (h : Account) (e : Row) : Decimal :=
  if e.2.1.edit.deleted then {} else orient h env.issuer e.2.2.newBalance

theorem line_effect (size : rs.length < 2^32) (onBit : mode r = true)
    (yes : check r clawback 0 env rs = true) (active : ¬ Untouched rs)
    (kind : env.asset = .iou h c q) (stable : Stable line rs) :
    priorRows mpt rs = [] ∧ 0 ≤ units (accountHolds env h c) ∧
      ∃ b, priorRows line rs = [b] ∧ b.1 = key env h c ∧
      ClawAmount.iou env.subtract (beforeValue env h b) (afterValue env h b) q = true := by
  obtain ⟨total,exactOK⟩ := active_exact size onBit yes active
  obtain ⟨no,b,one,identity,nonneg,a,live,ok⟩ := exact_line kind exactOK total
  have mem : b ∈ priorRows line rs := by simp [one]
  obtain ⟨yes,wasLine⟩ := List.mem_filter.mp mem
  have isLine := (stable b yes).mpr (was_iff.mp wasLine)
  rw [paired stable one] at live
  have eq : afterValue env h b = a := by
    cases gone : b.2.1.edit.deleted <;>
      simpa [afterValue,balance,identity,isLine,gone,sameKey_iff] using live
  exact ⟨no,nonneg,b,one,identity,by rw [eq]; exact ok⟩

/-- Concrete typed post-state read. The table supplies the current entry
    and the field projection supplies its terminal IOU. -/
def readLine (base : Key → Option Decimal) (t : InvariantView.Attempt) (fields : Key → Fields)
    (k : Key) : Option Decimal :=
  match t.table.item k with
  | .empty => base k
  | .erase _ => none
  | .cache a | .insert a | .modify a =>
      if InvariantCleanup.tag (t.lookups k).newOther a.value = line
      then some (fields k).newBalance else none

def overlay (base : Env) (t : InvariantView.Attempt) (fields : Key → Fields) : Env :=
  {base with readLine := readLine base.readLine t fields}

variable {x : InvariantView.Context} {t : InvariantView.Attempt} {fields : Key → Fields}
  {base : Env}

theorem observed (ran : StateTable.run x.base t.ops = some t.table)
    (mem : e ∈ attach x t fields) (kind : target e.2.1 = line) :
    (overlay base t fields).readLine e.1 =
      if e.2.1.edit.deleted then none else some e.2.2.newBalance := by
  obtain ⟨⟨k,ch⟩,row,rfl⟩ := List.mem_map.mp mem
  have hit := (StateTable.event_iff (StateTable.covers ran [])).mp row
  cases status : t.table.item k <;>
    simp [status,StateCell.visit] at hit <;> subst ch <;>
    simp [overlay,readLine,status,target] at kind ⊢ <;> simp [kind]

theorem hold_after (ran : StateTable.run x.base t.ops = some t.table)
    (mem : e ∈ attach x t fields) (kind : target e.2.1 = line) (hit : e.1 = key base h c) :
    accountHolds (overlay base t fields) h c =
      base.hook h base.issuer (afterValue base h e) := by
  have read := observed (base := base) ran mem kind
  rw [hit] at read
  change readLine base.readLine t fields (key base h c) = _ at read
  cases gone : e.2.1.edit.deleted
  · simpa [accountHolds,overlay,key,afterValue,gone] using
      congrArg (fun v => base.hook h base.issuer (orient h base.issuer (v.getD {}))) read
  have zero : orient h base.issuer {mantissa := 0#64} = {} := by unfold orient; split <;> rfl
  rw [gone] at read
  simpa [accountHolds,overlay,key,afterValue,gone,zero] using
    congrArg (fun v => base.hook h base.issuer (orient h base.issuer (v.getD {}))) read

theorem canonical_orient (h i : Account) {v : Decimal} (canon : ClawAmount.Canonical v) :
    ClawAmount.Canonical (orient h i v) := by
  unfold orient
  split
  · exact ClawAmount.negate_canonical canon
  exact canon

theorem observed_debit {fee : Int}
    (ready : InvariantView.Ready x t 0 fee) (onBit : mode r = true)
    (yes : check r clawback 0 (overlay base t fields) (attach x t fields) = true)
    (active : ¬ Untouched (attach x t fields)) (kind : base.asset = .iou h c q)
    (stable : Stable line (attach x t fields))
    (simple : ∀ v, base.hook h base.issuer v = v)
    (amount : ClawAmount.Canonical q)
    (valid : ∀ e ∈ attach x t fields, target e.2.1 = line →
      ClawAmount.Canonical e.2.2.oldBalance ∧ ClawAmount.Canonical e.2.2.newBalance) :
    ∃ e, priorRows line (attach x t fields) = [e] ∧ e.1 = key base h c ∧
      0 < units q ∧ 0 ≤ units (afterValue base h e) ∧
      units (afterValue base h e) ≤ units (beforeValue base h e) ∧
      afterValue base h e =
        base.subtract (beforeValue base h e) (ClawAmount.minimum (beforeValue base h e) q) ∧
      ((units (beforeValue base h e) ≤ units q ∧
        base.subtract (beforeValue base h e) (beforeValue base h e) = {}) →
        afterValue base h e = {}) := by
  obtain ⟨_,nonneg,e,one,hit,ok⟩ := line_effect (h := h) (c := c) (q := q)
    (narrow ready fields) onBit yes active kind stable
  have member : e ∈ priorRows line (attach x t fields) := by simp [one]
  obtain ⟨mem,old⟩ := List.mem_filter.mp member
  have tag := (stable e mem).mpr (was_iff.mp old)
  obtain ⟨b,a⟩ := valid e mem tag
  have oldVal := canonical_orient h base.issuer b
  have newVal : ClawAmount.Canonical (afterValue base h e) := by
    unfold afterValue
    split
    · exact Or.inl rfl
    exact canonical_orient h base.issuer a
  have found : e.1 = key base h c := hit
  rw [hold_after ready.execution mem tag found,simple] at nonneg
  change ClawAmount.iou base.subtract (beforeValue base h e) (afterValue base h e) q = true at ok
  obtain ⟨p,le,round,_⟩ := ClawAmount.iou_exact oldVal newVal amount ok
  exact ⟨e,one,hit,p,nonneg,le,round,fun cond =>
    ClawAmount.full_iou oldVal amount ok cond.1 cond.2⟩

end XRPL.InvariantClaw
