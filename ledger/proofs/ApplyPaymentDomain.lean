import ApplyPaymentPrefix
import CredProof

/-! The normal domain path, with credentials supplied by a covered tree. -/
namespace XRPL.ApplyPaymentDomain
open ApplyPayment
open Activation (Rules)
open ApplyPaymentPrefix (Ready pass_iff)
open DomainAdmission (View applyCode applyPair Member)
open CredAccess (State Event)
open CredBuild CredStore CredTree

def observe (x : Packet) (f : Facts) (v : View) : Facts :=
  {f with
    owner := v.domain.map DomainAdmission.Domain.owner,
    senderErr := applyCode v x.account, destinationErr := applyCode v x.destination}

variable {x : Packet} {f : Facts} {v : View} {r : Rules} {s : State} {id close : Nat}
    {events : List Event} {D : Scope} {t : SHAMap.Tree} {xs : Items}

theorem observed (req : required r x = true) :
    (clean r x (observe x f v)).1 = applyPair v x.account x.destination := by
  cases h : v.domain with
  | none => simp [clean,req,observe,h,applyPair,applyCode]
  | some d =>
    by_cases a : d.owner = x.account <;> by_cases b : d.owner = x.destination <;>
      by_cases c : x.account = x.destination <;>
      simp_all [clean,req,observe,applyPair,applyCode] <;>
      (repeat' split) <;> omega

theorem paired (req : required r x = true) :
    (clean r x (observe x f v)).1 = 0 ↔ Member v x.account ∧ Member v x.destination := by
  rw [observed req,DomainAdmission.apply_pair]

theorem ready (x : Packet) (f : Facts) (v : View) :
    Ready x (observe x f v) ↔ Ready x f := Iff.rfl

theorem entry (req : required r x = true) :
    (prepare r x (observe x f v)).code = 0 ↔
    (Member v x.account ∧ Member v x.destination) ∧ Ready x f := by
  rw [pass_iff,paired req,ready]

theorem deferred (req : required r x = true)
    (src : DomainAdmission.current v x.account = true)
    (dst : DomainAdmission.current v x.destination = true) :
    (clean r x (observe x f v)).1 = 0 ∨ (clean r x (observe x f v)).1 = 148 := by
  rw [observed req]
  exact DomainAdmission.deferred src dst

theorem history (req : required r x = true) (_dom : x.domain = some id)
    (bounds : CredAccess.Ready events) (done : CredAccess.run CredAccess.initial events = some s)
    (now : close < 2^32) :
    (prepare r x (observe x f (CredAccess.view s close id))).code = 0 ↔
    (CredGrant.Explained events s close id x.account ∧
      CredGrant.Explained events s close id x.destination) ∧ Ready x f := by
  rw [pass_iff,observed req,ready,← CredGrant.both bounds done now]
  rfl

theorem recovered (req : required r x = true) (_dom : x.domain = some id)
    (sep : Apart D) (inputs : Valid D xs)
    (h : save CredAccess.initial .empty xs = some (s,t)) (now : close < 2^32)
    (ca : CredProof.Covered D s id x.account)
    (cb : CredProof.Covered D s id x.destination) :
    Mutation.canonical t ∧
    ((prepare r x (observe x f (CredProof.read t close id))).code = 0 ↔
    (CredGrant.Explained (actions xs) s close id x.account ∧
      CredGrant.Explained (actions xs) s close id x.destination) ∧ Ready x f) := by
  obtain ⟨can,_,_,equiv⟩ := CredProof.combined sep inputs h now ca cb
  rw [pass_iff,observed req,ready,equiv]
  exact ⟨can,Iff.rfl⟩

end XRPL.ApplyPaymentDomain
