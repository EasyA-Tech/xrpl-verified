import DelegateFormats
import DelegateTypes

/-! Synthetic, fully reduced examples of the typed permission gate. -/
namespace XRPL.DelegateExamples

def row (v : List Nat) : Option DelegateSet.Row := some ⟨8,9,v,0,some 0,none⟩

def rule : Activation.Rules := ⟨[AmendmentTable.fixCleanup3_4_0.id],[]⟩

def limit : DelegateTrust.Amount := ⟨99,3,false,-15,10^15⟩
def trust : DelegateTrust.Packet := ⟨8,limit,0x100000,false,false⟩
def line : DelegateTrust.Line := ⟨{limit with mantissa := 0},{limit with issuer := 8}⟩

theorem oriented :
    DelegateTrust.check 9 (row [65538]) trust (some line) = .success ∧
    DelegateTrust.check 9 (row [65539]) trust (some line) = .noDelegate ∧
    DelegateTrust.check 9 (row [65538]) trust none = .noDelegate ∧
    DelegateTrust.check 9 (row [21]) trust none = .success := by decide

def lock : DelegateMPT.Packet := {account := 8,issuance := 7,flags := 3}

theorem both :
    DelegateMPT.check 9 (row [65547,65548]) lock = .success ∧
    DelegateMPT.preflight rule lock = -276 ∧
    DelegateMPT.check 9 (row [65547]) {lock with flags := 1} = .success ∧
    DelegateMPT.check 9 (row [65547]) {lock with flags := 1,fee := some 0} = .noDelegate :=
  by decide

def setup : DelegateAccount.Packet := {data := {domain := some [],tick := some 3}}

theorem combined :
    DelegateAccount.check 9 (row [65540,65544]) setup = .success ∧
    DelegateAccount.check 9 (row [65540]) setup = .noDelegate ∧
    DelegateAccount.check 9 (row [65540,65544]) {setup with setFlag := some 0} = .noDelegate :=
  by decide

def unit : GranularPayment.Decimal := ⟨false,-15,10^15,by decide,by decide⟩
def twice : GranularPayment.Decimal := ⟨false,-15,2*10^15,by decide,by decide⟩
def payment : DelegatePayment.Packet :=
  {pay := ⟨8,10,.iou 6 10,none,twice,some ⟨unit,unit,unit⟩⟩}

theorem split :
    DelegatePayment.check 9 (row [65546]) rule payment = .noDelegate ∧
    DelegatePayment.check 9 (row [65545,65546]) rule payment = .success ∧
    DelegatePayment.check 9 (row [65545,65546]) rule {payment with paths := true} = .noDelegate ∧
    DelegatePayment.check 9 (row [1]) rule {payment with paths := true} = .success := by decide

end XRPL.DelegateExamples
