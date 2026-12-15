import InvariantMPTBalance
import InvariantClaw
import MPTTransfer

/-! Single source for public token values in the three journal checks. -/
namespace XRPL.TokenProjection
open InvariantMPTBalance (Side)
open FreezeLines (ID)

structure Image where
  side : Side := {}
  holder : ID := 0
  authorized : Bool := false
  line : ClawAmount.Decimal := {}

structure Fields where
  old : Image := {}
  new : Image := {}
  pseudoBefore : Bool := false

def holder (t : Image) : MPTIndex.Token :=
  ⟨t.side.issuanceID,t.holder,t.side.amount,t.authorized⟩
def claw (t : Image) : InvariantClaw.Token :=
  ⟨t.holder,t.side.issuanceID,t.side.amount⟩

def transfer (f : Fields) : MPTIndex.Fields :=
  ⟨holder f.old,holder f.new,f.old.holder,f.pseudoBefore⟩

def balance (f : Fields) : InvariantMPTBalance.Fields := ⟨f.old.side,f.new.side⟩

def clawback (f : Fields) : InvariantClaw.Fields :=
  ⟨f.old.line,f.new.line,claw f.old,claw f.new⟩

theorem consistent (t : Image) :
    (holder t).id = (claw t).issuance ∧ (holder t).owner = (claw t).account ∧
    (holder t).value = (claw t).balance ∧ (claw t).balance = t.side.amount ∧
    t.side.issuanceID = (holder t).id :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem prior (f : Fields) :
    (transfer f).prior.value = (clawback f).oldToken.balance ∧
    (clawback f).oldToken.balance = (balance f).previous.amount ∧
    (transfer f).prior.id = (balance f).previous.issuanceID := ⟨rfl,rfl,rfl⟩

theorem terminal (f : Fields) :
    (transfer f).post.value = (clawback f).newToken.balance ∧
    (clawback f).newToken.balance = (balance f).terminal.amount ∧
    (transfer f).post.id = (balance f).terminal.issuanceID := ⟨rfl,rfl,rfl⟩

end XRPL.TokenProjection
