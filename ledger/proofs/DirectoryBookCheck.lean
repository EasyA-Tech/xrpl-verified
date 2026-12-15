import DirectoryTyped
import OfferBookView

/-! Project an inserted DirectoryNode into the book invariant. A root
    rate is checked against the identifier. A non-root needs a root lookup. -/
namespace XRPL.DirectoryBookCheck
open DirectoryChain (Dir Page)
open DirectoryBuild (Metadata Book build)
open DirectoryRecord (Record)
open InvariantDomain (Row Env)
open InvariantBook (Good selected marker)
open RootCodec (word)
open DirectoryAddress (root number)
open OfferBookKey (directory digest scope)
open SHAMap (Key)

def key (k : Nat) : Key := (word 32 k).get

def inserted (i : Nat) (r : Record) : Row :=
  (key i,⟨⟨none,.other,false⟩,{newOther := 100}⟩,
    {root := key r.root, domain := scope r.domain, rate := r.exchangeRate.map (BitVec.ofNat 64),
     flags := BitVec.ofNat 32 r.flags, paysCurrency := r.paysCurrency.isSome,
     paysIssuer := r.paysIssuer.isSome, paysMPT := r.paysMPT.isSome,
     getsCurrency := r.getsCurrency.isSome, getsIssuer := r.getsIssuer.isSome,
     getsMPT := r.getsMPT.isSome})

theorem unsigned {i : Nat} (h : i < 256^32) : CredDomainKeys.unsigned (key i) = i := by
  rw [key,CredDomainKeys.unsigned,CredDomainKeys.array_view,OfferBookKey.number_word h]

theorem key_iff {i j : Nat} (hi : i < 256^32) (hj : j < 256^32) :
    key i = key j ↔ i = j := by
  constructor
  · intro h
    rw [← unsigned hi,h,unsigned hj]
  exact congrArg key

theorem key_digest (a b : OfferCreate.Asset) (d : Option Nat) (q : Nat) :
    key (directory a b d q) = digest a b d q :=
  CredDomainKeys.unsigned_injective (unsigned (OfferBookKey.bounded a b d q))

theorem active (i : Nat) (r : Record) : selected (inserted i r) = true := rfl

variable {d : Dir} {i : Nat} {m : Metadata} {p : Page} {env : Env} {r : Record}
  {b : Book} {q : Nat} {bs : OracleWire.Bytes}

theorem owner_root {a : Nat} (v : DirectoryBuild.Valid (.owner a) m) :
    Good env (inserted (root (.owner a)) (build (.owner a) p m)) := by
  have none : m.book = none := by
    have desc := v.2.2.2.2.2
    cases h : m.book with
    | none => rfl
    | some b => rw [h] at desc; contradiction
  have off : marker (inserted (root (.owner a)) (build (.owner a) p m)).2.2 = false := by
    simp [marker,inserted,build,none,scope]
  exact fun _ => ⟨fun _ h => False.elim (Bool.false_ne_true (off.symm.trans h)),
    fun ne => False.elim (ne rfl)⟩

def address (b : Book) (q : Nat) := directory b.pays b.gets b.domain q

theorem root_check (desc : m.book = some b) :
    Good env (inserted (address b q) (build (.book (address b q)) p m)) ↔
      b.rate % 2^64 = q % 2^64 := by
  have qual : BookIndex.quality (key (address b q)) = BitVec.ofNat 64 q := by
    rw [address,key_digest]
    exact BookIndex.directory_quality ..
  have marked : marker (inserted (address b q) (build (.book (address b q)) p m)).2.2 =
      true := by simp [marker,inserted,build,desc]
  have value : (inserted (address b q) (build (.book (address b q)) p m)).2.2.rate =
      some (BitVec.ofNat 64 b.rate) := by simp [inserted,build,desc]
  simp only [Good,active,true_implies,marked,value,Option.some.injEq]
  change ((_ → BitVec.ofNat 64 b.rate = BookIndex.quality (key (address b q))) ∧ _) ↔ _
  rw [qual,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  simp [inserted,build,DirectoryAddress.root]

theorem child (sized : DirectoryAddress.Sized d) (apart : number d i ≠ root d) :
    Good env (inserted (number d i) (build d p m)) ↔
      env.read InvariantDEX.dirType (key (root d)) = true := by
  have ne : key (number d i) ≠ key (root d) := fun h =>
    apart ((key_iff (DirectoryAddress.width sized i) (DirectoryAddress.root_width sized)).mp h)
  simp only [Good,active,true_implies]
  simp [inserted,build,ne]

theorem recovered_root
    (ok : DirectoryTyped.recover (.book (address b q)) bs = some (p,m))
    (desc : m.book = some b) (read : DirectoryRecord.decode bs = some r) :
    Good env (inserted (address b q) r) ↔ b.rate % 2^64 = q % 2^64 := by
  obtain ⟨fit,v,_,eq⟩ := DirectoryTyped.recover_iff.mp ok
  rw [eq,DirectoryRecord.decode_encode (DirectoryBuild.valid v fit)] at read
  rw [← Option.some.inj read]
  exact root_check desc

end XRPL.DirectoryBookCheck
