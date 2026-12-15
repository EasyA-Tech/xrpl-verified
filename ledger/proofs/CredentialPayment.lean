import DomainAdmission
import PaymentWord

/-! Specialize the Payment terms to an XRP transfer with a nonzero
    domain ID and a CredentialIDs field. The fields here are decoded. -/
namespace XRPL.CredentialPayment
open PaymentWord PaymentTerms AmendmentTable DomainAdmission
open PaymentPacket (Packet)
open StoredPolicy (Fees)
open CredentialPolicy (Id Shape Owned)

def fix34 (r : Activation.Rules) := Activation.enabled r fixCleanup3_4_0.id
def owner (v : View) (a : Nat) := v.domain.any fun d => d.owner == a

def choice (r : Activation.Rules) (v : View) (a : Nat) :=
  if fix34 r then current v a else legacy v a false false

def inputs (r : Activation.Rules) (p : Packet) (f : Fees) (y : RootCodec.Row)
    (tag : Bool) (v : View) : Nat → Bool
  | 30 | 32 => true
  | 31 => tag
  | 39 => v.domain.isSome
  | 41 => owner v p.src
  | 42 => owner v p.dst
  | 44 => legacy v p.src false false
  | 45 => legacy v p.dst false false
  | i => bits r p f (some y) i

def w (r : Activation.Rules) (p : Packet) (f : Fees) (y : RootCodec.Row) (tag : Bool) (v : View) :=
  pack (inputs r p f y tag v)

def enc (code : Int) := BitVec.ofInt 32 code

def fieldCode (r : Activation.Rules) (ids : List Id) :=
  enc (CredentialPolicy.fields (fix34 r) (some ids))

def claimCode (r : Activation.Rules) (p : Packet) (read : Id → Option CredentialPolicy.Row)
    (ids : List Id) := enc (CredentialPolicy.valid (fix34 r) p.src read (some ids))

variable {r : Activation.Rules} {p : Packet} {f : Fees} {y : RootCodec.Row}
  {tag : Bool} {v : View} {ids : List Id} {read : Id → Option CredentialPolicy.Row}
  {a : Nat}

theorem enabled : features (w r p f y tag v) = 1 ↔ Activation.paymentExtra r true true = true := by
  rw [Activation.payment_extra_iff]
  simp [-BitVec.getLsbD_eq_getElem,features,w,inputs,bits,Activation.enabled_iff]

theorem field_range (r : Activation.Rules) (ids : List Id) :
    fieldCode r ids = 0 ∨ fieldCode r ids = enc (-299) := by
  unfold fieldCode CredentialPolicy.fields
  repeat' first | (left; rfl) | (right; rfl) | split

theorem flight_iff (ok : PaymentPacket.Valid p) :
    flight (w r p f y tag v) 0 (fieldCode r ids) = 0 ↔ Shape (fix34 r) ids := by
  have amt : 0 < p.amount ∧ p.amount ≤ 100000000000000000 := ok.amount
  have lo : -100000000000000000 ≤ p.amount := by omega
  have dst : p.dst ≠ 0 := Nat.ne_of_gt ok.dst.1
  rw [← CredentialPolicy.fields_iff]
  have range : CredentialPolicy.fields (fix34 r) (some ids) = 0 ∨
      CredentialPolicy.fields (fix34 r) (some ids) = -299 := by
    unfold CredentialPolicy.fields
    repeat' first | (left; rfl) | (right; rfl) | split
  rcases range with eq|eq <;>
    simp [-BitVec.getLsbD_eq_getElem,flight,w,inputs,bits,amt.2,lo,dst,Ne.symm ok.distinct,
          Int.not_le.mpr amt.1,fieldCode,eq] <;> decide

def grant (v : View) (a : Nat) :=
  owner v a || enc (domainCode v a) == 0 || enc (domainCode v a) == 148

theorem granted (v : View) (a : Nat) :
    (v.domain.isSome && grant v a) = current v a := by
  cases h : v.domain with
  | none => simp [h,current]
  | some d =>
    simp only [grant,owner,current,domainCode,h,scan_formula]
    cases (rows v a d).any (live v.now) <;> cases (rows v a d).any (CredentialPolicy.expired v.now) <;>
      cases h : decide (d.owner = a) <;> simp at h <;> simp [h,enc] <;> decide

theorem disjoint (ok : PaymentPacket.Valid p) (v : View) :
    (!owner v p.src && owner v p.dst) = owner v p.dst := by
  cases dom : v.domain with
  | none => simp [owner,dom]
  | some d =>
    by_cases src : d.owner = p.src <;> simp [owner,dom,src,ok.distinct]

theorem both (v : View) (a b : Nat) :
    (v.domain.isSome && grant v a && grant v b) = (current v a && current v b) := by
  rw [← granted v a,← granted v b]
  cases v.domain.isSome <;> simp

theorem claim_formula (ok : PaymentPacket.Valid p) (cred : BitVec 32) :
    claim (w r p f y tag v) 0 cred 0 0 (enc (domainCode v p.src)) (enc (domainCode v p.dst)) =
      if StoredPolicy.tagRequired y && !tag then 143
      else if cred != 0 then cred.signExtend 64
      else if choice r v p.src && choice r v p.dst then 0 else 139 := by
  have dst : p.dst ≠ 0 := Nat.ne_of_gt ok.dst.1
  have both' := both v p.src p.dst
  unfold grant at both'
  simp only [claim,w,readPack,inputs,bits]
  have diff : (p.dst == p.src) = false := beq_eq_false_iff_ne.mpr (Ne.symm ok.distinct)
  have nz : (p.dst == 0) = false := beq_eq_false_iff_ne.mpr dst
  simp only [diff,nz,decide_true,Bool.true_and,Bool.false_and,Bool.and_false,Bool.and_true,
    Bool.not_true,Bool.not_false,Bool.or_false,Bool.false_or,Bool.false_eq_true,if_false,if_true,
    disjoint ok]
  simp only [Nat.reduceLT,decide_true,Bool.true_and,Bool.false_and,Bool.and_false,Bool.and_true,
    Bool.not_true,Bool.not_false,Bool.or_false,Bool.false_or,Bool.false_eq_true,if_false,if_true,
    disjoint ok,Option.isSome_some,Option.map_some,Option.getD_some,BitVec.getLsbD_zero]
  simp only [show (0 : BitVec 32) = 0#32 from rfl,show (148 : BitVec 32) = 148#32 from rfl] at both'
  rw [both']
  unfold choice fix34
  cases Activation.enabled r fixCleanup3_4_0.id <;> simp only [Bool.false_eq_true,if_false,if_true]
  · cases legacy v p.src false false <;> cases legacy v p.dst false false <;> rfl
  cases current v p.src <;> cases current v p.dst <;> rfl

theorem creds (form : Shape (fix34 r) ids) :
    (claimCode r p read ids = 0 ∧ ∀ i ∈ ids, Owned p.src read i) ∨
    (claimCode r p read ids = enc 193 ∧ ∃ i ∈ ids, ¬Owned p.src read i) := by
  have good := CredentialPolicy.fields_iff.mpr form
  by_cases pass : ∀ i ∈ ids, Owned p.src read i
  · refine Or.inl ⟨?_,pass⟩
    rw [claimCode,(CredentialPolicy.valid_iff good).mpr pass]
    rfl
  have no : ∃ i ∈ ids, ¬Owned p.src read i := by simpa using pass
  exact Or.inr ⟨congrArg enc ((CredentialPolicy.bad_credential good).mpr no),no⟩

def verdict (r : Activation.Rules) (p : Packet) (f : Fees) (y : RootCodec.Row)
    (tag : Bool) (v : View) (read : Id → Option CredentialPolicy.Row) (ids : List Id) :=
  claim (w r p f y tag v) 0 (claimCode r p read ids) 0 0
    (enc (domainCode v p.src)) (enc (domainCode v p.dst))

theorem verdict_iff (ok : PaymentPacket.Valid p) (form : Shape (fix34 r) ids) :
    verdict r p f y tag v read ids = 0 ↔
    (StoredPolicy.tagRequired y = true → tag = true) ∧
    (∀ i ∈ ids, Owned p.src read i) ∧ choice r v p.src = true ∧ choice r v p.dst = true := by
  rw [verdict,claim_formula ok]
  rcases creds (p := p) (read := read) form with ⟨code,all⟩ | ⟨code,⟨i,mem,bad⟩⟩
  · rw [code]
    simp [CommonStages.ite_eq_iff]
    exact fun _ _ _ => all
  have no : ¬(∀ i ∈ ids, Owned p.src read i) := fun h => bad (h i mem)
  rw [code]
  cases StoredPolicy.tagRequired y <;> cases tag <;> simp [no,enc] <;> decide

theorem authorized (ok : PaymentPacket.Valid p) (form : Shape (fix34 r) ids)
    (pass : verdict r p f y tag v read ids = 0) :
    (if fix34 r then applyPair v p.src p.dst else 0) = 0 ↔
      Member v p.src ∧ Member v p.dst := by
  obtain ⟨_,_,src,dst⟩ := (verdict_iff ok form).mp pass
  cases h : fix34 r
  · simp [choice,h,old_member] at src dst
    simp [src,dst]
  simp [apply_pair]

theorem deferred_only (ok : PaymentPacket.Valid p) (form : Shape (fix34 r) ids)
    (pass : verdict r p f y tag v read ids = 0)
    (missing : ¬(Member v p.src ∧ Member v p.dst)) :
    fix34 r = true ∧ applyPair v p.src p.dst = 148 := by
  have fail := mt (authorized ok form pass).mp missing
  obtain ⟨_,_,src,dst⟩ := (verdict_iff ok form).mp pass
  cases h : fix34 r <;> simp [h,choice] at fail src dst ⊢
  exact (deferred src dst).resolve_left fail

end XRPL.CredentialPayment
