import InvariantFallback
import Routing
import TicketBook

/-! Closed direct XRP routing from actual invariant returns, with the
    observation sharing conditions of Routing.lean. -/
namespace XRPL.InvariantRouting
open InvariantDispatch InvariantFallback
open Routing (Local Decision Flags)

theorem ticket_removal (s : TicketBook.State) (cosign : Bool) (d : TicketBook.Removals)
    (p : Authorization.Proxy) : TicketBook.consumeCode s cosign d p = 0 ∨
      TicketBook.consumeCode s cosign d p = -195 := by
  cases p with
  | seq _ => exact Or.inl rfl
  | ticket n =>
    simp only [TicketBook.consumeCode]
    split
    · exact Or.inr rfl
    split
    · exact Or.inr rfl
    split
    · exact Or.inr rfl
    unfold TicketBook.delProposal
    split
    · exact Or.inl rfl
    split
    · exact Or.inr rfl
    split <;> simp

theorem ticket_safe (s : TicketBook.State) (cosign : Bool) (d : TicketBook.Removals)
    (p : Authorization.Proxy) (f : Config)
    (one : f.invariantReset.result = TicketBook.consumeCode s cosign d p)
    (two : f.metadataReset.result = TicketBook.consumeCode s cosign d p) : ResetSafe f := by
  have := ticket_removal s cosign d p
  unfold ResetSafe
  omega

structure Observations where
  tests : Pass
  softPass : Pass
  sizePass : Pass
  persistFail : Bool
  resetFail : Bool
  firstLarge : Bool
  lastLarge : Bool

def failed (sc : Scope) (p : Pass) := verdict sc p != some true

def Shared (o : Observations) :=
  failed .protocolOnly o.softPass = failed .protocolOnly o.sizePass

def flags (o : Observations) : Flags :=
  ⟨failed .full o.tests,false,o.firstLarge,o.lastLarge,failed .protocolOnly o.softPass,
    o.resetFail,o.persistFail,true⟩

def reset (error : Bool) (fee balance : Int) (p : Pass) : Reset :=
  ⟨if error then -192 else 0,min fee balance,p⟩

def config (o : Observations) (fee balance : Int) : Config :=
  ⟨o.tests,reset o.resetFail fee balance o.softPass,reset o.resetFail fee balance o.sizePass,
    o.firstLarge,o.lastLarge,false,false⟩

def entry (l : Local) (o : Observations) (fee balance : Int) :=
  enter l.code fee 0 false false (reset o.persistFail fee balance o.tests)

structure Receipt where
  code : Int
  applied : Bool
  burn : Int

def observe : Outcome → Option Receipt
  | .applied a => some ⟨a.code,true,a.fee⟩
  | .exclude k => some ⟨k,false,0⟩
  | _ => none

noncomputable def expected (l : Local) (fee balance : Int) (d : Decision) : Receipt :=
  ⟨d.code l,d.applied,d.burn fee balance⟩

variable {o : Observations} {fee balance : Int} {l : Local}

theorem ordinary (l : Local) : Allowed l.code ∧ l.code ≠ 147 := by
  cases l <;> simp [Allowed,Local.code]

theorem stage (l : Local) (o : Observations) (fee balance : Int) :
    entry l o fee balance = if l = .success then ⟨0,fee,true⟩
      else if o.persistFail then ⟨-192,min fee balance,false⟩
      else ⟨l.code,min fee balance,true⟩ := by
  cases l <;> cases h : o.persistFail <;>
    simp [entry,enter,special,persist,reset,h,Local.code]

theorem first_result (l : Local) (o : Observations) :
    check .full l.code o.tests = if failed .full o.tests then 147 else l.code := by
  rw [full_or_soft (ordinary l).1 (ordinary l).2]
  by_cases h : verdict .full o.tests = some true <;> simp [failed,h]

theorem retry_result (p : Pass) (code : Int) (ok : Allowed code) (fee balance : Int) :
    resetToFeeClaim code (reset false fee balance p) =
      ⟨if failed .protocolOnly p then -182 else code,min fee balance,some .protocolOnly,p⟩ := by
  by_cases h : Correct .protocolOnly p
  · simp [resetToFeeClaim,reset,failed,(correct_iff ..).mpr h,(legal_iff ok).mpr h]
  have err := reset_failure ok (reset false fee balance p) rfl h
  simpa [failed,correct_iff,h,reset] using err

theorem safe (o : Observations) (fee balance : Int) : ResetSafe (config o fee balance) := by
  cases h : o.resetFail <;> simp [ResetSafe,config,reset,h]

def afterCode (l : Local) (o : Observations) (fee balance initial : Int) : Receipt :=
  if failed .full o.tests && o.resetFail then ⟨-192,false,0⟩
  else if failed .full o.tests && failed .protocolOnly o.softPass then ⟨-182,false,0⟩
  else if o.firstLarge then
    if o.resetFail then ⟨-192,false,0⟩
    else if failed .protocolOnly o.softPass then ⟨-182,false,0⟩
    else if o.lastLarge then ⟨-181,false,0⟩
    else ⟨145,true,min fee balance⟩
  else if failed .full o.tests then ⟨147,true,min fee balance⟩
  else ⟨l.code,true,initial⟩

theorem size_view (o : Observations) (agree : Shared o) (fee balance : Int) (a : Candidate) :
    observe (afterApply (config o fee balance) a) = some
      (if o.firstLarge then
        if o.resetFail then ⟨-192,false,0⟩
        else if failed .protocolOnly o.softPass then ⟨-182,false,0⟩
        else if o.lastLarge then ⟨-181,false,0⟩
        else ⟨145,true,min fee balance⟩
       else ⟨a.code,true,a.fee⟩) := by
  cases h : o.firstLarge
  · simp [afterApply,config,h,finish,observe]
  cases r : o.resetFail
  · have eq := retry_result o.sizePass 145 (Or.inr (by decide)) fee balance
    cases g : failed .protocolOnly o.softPass <;> cases t : o.lastLarge <;>
      simp [afterApply,config,h,r,eq,← (show failed .protocolOnly o.softPass =
        failed .protocolOnly o.sizePass from agree),g,t,finish,observe]
  simp [afterApply,config,h,r,reset,resetToFeeClaim,observe]

theorem ready (ok : Allowed a.code) (pays : 0 ≤ a.fee) (f : Config)
    (e : Entry) (yes : e.canApply = true) (eq : checked e f = a) :
    run e f = afterApply f a := by
  unfold Allowed at ok
  have no : ¬(a.code ≠ 0 ∧ a.code < 100) := by omega
  simp [run,yes,eq,no,Int.not_lt.mpr pays]

theorem first_view (l : Local) (o : Observations) (agree : Shared o)
    (fee balance initial : Int) (enough : 0 ≤ min fee balance) (ok : 0 ≤ initial) :
    observe (run ⟨l.code,initial,true⟩ (config o fee balance)) =
      some (afterCode l o fee balance initial) := by
  have ne := (ordinary l).2
  cases test : failed .full o.tests
  · have done : checked ⟨l.code,initial,true⟩ (config o fee balance) =
        ⟨l.code,initial,some .full,o.tests⟩ := by
      simp [checked,firstPass,config,first_result,test,ne]
    rw [ready _ _ _ _ rfl done,size_view o agree]
    · simp [afterCode,test]
    · exact (ordinary l).1
    · exact ok
  cases err : o.resetFail
  · have eq := retry_result o.softPass 147 (Or.inr (by decide)) fee balance
    cases good : failed .protocolOnly o.softPass
    · have done : checked ⟨l.code,initial,true⟩ (config o fee balance) =
          ⟨147,min fee balance,some .protocolOnly,o.softPass⟩ := by
        simp [checked,firstPass,config,first_result,test,err,eq,good]
      rw [ready _ _ _ _ rfl done,size_view o agree]
      · simp [afterCode,test,err,good]
      · exact .inr (show (100 : Int) ≤ 147 by decide)
      · exact enough
    simp [afterCode,test,err,good,run,checked,firstPass,config,first_result,eq,observe]
  simp [afterCode,test,err,run,checked,firstPass,config,first_result,resetToFeeClaim,
    reset,observe]

theorem predicted (l : Local) (o : Observations) (fee balance : Int) :
    expected l fee balance (Routing.select l (flags o)) =
    if l ≠ .success ∧ o.persistFail then ⟨-192,false,0⟩
    else afterCode l o fee balance (if l = .success then fee else min fee balance) := by
  simp only [Routing.select,flags,Bool.false_eq_true,if_false,afterCode]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · split
    · rfl
    split
    · rfl
    split <;> rfl
  split
  · rfl
  split
  · subst l
    rfl
  rfl

theorem agreement (l : Local) (o : Observations) (agree : Shared o)
    (fee balance : Int) (hf : 0 ≤ fee) (hb : 0 ≤ balance) :
    observe (run (entry l o fee balance) (config o fee balance)) =
      some (expected l fee balance (Routing.select l (flags o))) := by
  have enough : 0 ≤ min fee balance := by omega
  rw [predicted,stage]
  by_cases success : l = .success
  · subst l
    simpa using first_view Local.success o agree fee balance fee enough hf
  cases bad : o.persistFail
  · simp [success,bad,first_view l o agree _ _ _ enough enough]
  simp [success,bad,run,observe]

theorem guarantee (l : Local) (o : Observations) (fee balance : Int) {b : Candidate}
    (committed : run (entry l o fee balance) (config o fee balance) = .applied b) :
    Certified b :=
  applied_checks l.code fee 0 false false (reset o.persistFail fee balance o.tests)
    (config o fee balance) b (safe ..) committed

end XRPL.InvariantRouting
