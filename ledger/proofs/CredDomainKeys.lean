import CredDomain
import InvariantDomain
import PayEncoding
import SHAHalf

/-! Credential duplicate keys and domain ID inputs. Equal numerical digests
    represent equal 32-byte words. No injectivity of a hash is used. -/
namespace XRPL.CredDomainKeys
open CredDomain
open DomainCredentials (Credential)
open SHAMap (Blob Digest Hash)

def unsigned (d : Digest) : Nat := Finality.number (List.ofFn d)

def credentialInput (c : Credential) : Blob :=
  (RootCodec.word 20 c.1.val).toList ++ c.2

def duplicate (h : Hash) (c : Credential) := unsigned (h (credentialInput c))
def digest := duplicate SHAHalf.hash

def ownerBytes (n : Nat) : Fin 20 → Fin 256 := (RootCodec.word 20 n).get

def input (x : Packet) (fix : Bool) : Blob :=
  InvariantDomain.creationInput (ownerBytes x.account) (BitVec.ofNat 32 (seq x fix))

def id (h : Hash) (x : Packet) (fix : Bool) := unsigned (h (input x fix))
def resolve (h : Hash) (x : Packet) (fix : Bool) := x.domain.getD (id h x fix)

def native (x : Packet) (f : Facts) :=
  resolve SHAHalf.hash x f.fixCleanup

variable {h : Hash} {x y : Packet} {fix alt : Bool} {a b : Credential}

theorem bounded (d : Digest) : unsigned d < 2^256 := by
  have q := (PayEncoding.put_number (List.ofFn d)).1
  rw [List.length_ofFn] at q
  exact q

theorem unsigned_injective {d e : Digest} (eq : unsigned d = unsigned e) : d = e :=
  SHAMap.ofFn_unique (Finality.number_aux _ _ (by simp) 0 0 eq).2

theorem duplicate_iff : duplicate h a = duplicate h b ↔ h (credentialInput a) = h (credentialInput b) :=
  ⟨unsigned_injective,congrArg unsigned⟩

theorem credential_injective (eq : credentialInput a = credentialInput b) : a = b := by
  have right := RootCodec.read_word 20 b.1.val b.1.isLt b.2
  have left := RootCodec.read_word 20 a.1.val a.1.isLt a.2
  unfold credentialInput at eq
  rw [eq,right] at left
  have same : a.1 = b.1 := Fin.ext left.symm
  rw [same] at eq
  exact Prod.ext same (List.append_cancel_left eq)

theorem credential_size (a : Credential) : (credentialInput a).length = 20 + a.2.length := by
  simp [credentialInput]

theorem duplicate_distinct {cs : DomainCredentials.Rules} (ok : Good (duplicate h) cs) :
    (cs.map (fun c => h (credentialInput c))).Nodup := by
  apply List.pairwise_map.mpr
  have diff : cs.Pairwise (fun a b => duplicate h a ≠ duplicate h b) :=
    List.pairwise_map.mp ok.2.2.1
  exact diff.imp fun ne eq => ne (duplicate_iff.mpr eq)

theorem array_view {n : Nat} (v : Vector (Fin 256) n) :
    List.ofFn v.get = v.toList := by
  apply List.ext_getElem
  · simp
  intro i left right
  simp [Vector.get]

theorem owner_bytes (account : Nat) :
    List.ofFn (ownerBytes account) = (RootCodec.word 20 account).toList :=
  array_view _

theorem owner_exact {u v : Nat} (hu : u < 2^160) (hv : v < 2^160)
    (eq : ownerBytes u = ownerBytes v) : u = v := by
  have same := congrArg List.ofFn eq
  rw [owner_bytes,owner_bytes] at same
  have left := RootCodec.read_word 20 u hu []
  rw [same,RootCodec.read_word 20 v hv] at left
  exact left.symm

theorem input_bytes (x : Packet) (fix : Bool) (bound : seq x fix < 2^32) :
    input x fix = [0,109] ++ (RootCodec.word 20 x.account).toList ++
      (RootCodec.word 4 (seq x fix)).toList := by
  rw [input,InvariantDomain.creationInput,owner_bytes,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]

theorem exact_key (hx : x.account < 2^160) (hy : y.account < 2^160)
    (sx : seq x fix < 2^32) (sy : seq y alt < 2^32) :
    input x fix = input y alt ↔ x.account = y.account ∧ seq x fix = seq y alt := by
  constructor
  · intro eq
    obtain ⟨a,b⟩ := InvariantDomain.creation_injective eq
    exact ⟨owner_exact hx hy a,by
      have e := congrArg BitVec.toNat b
      simpa [Nat.mod_eq_of_lt sx,Nat.mod_eq_of_lt sy] using e⟩
  rintro ⟨acct,number⟩
  simp [input,acct,number]

theorem direct {d : Nat} (has : x.domain = some d) :
    resolve h x fix = d := by simp [resolve,has]

theorem computed (new : x.domain = none) :
    resolve h x fix = unsigned (InvariantDomain.key h (ownerBytes x.account)
      (BitVec.ofNat 32 (seq x fix))) := by simp [resolve,new,id,input,InvariantDomain.key]

theorem proxy_headroom (x : Packet) (legacy : x.sequence < 2^32)
    (tk : ∀ t, x.ticket = some t → t < 2^32) (fix : Bool) : seq x fix < 2^32 := by
  unfold seq; split
  · cases h : x.ticket with
    | none => decide
    | some t => exact tk t h
  exact legacy

theorem old_ticket (zero : x.sequence = 0) :
    input x false = InvariantDomain.creationInput (ownerBytes x.account) 0 := by
  rw [input,seq_no_fix,zero]; rfl

theorem fixed_ticket {n : Nat} (zero : x.sequence = 0) (tk : x.ticket = some n) :
    input x true = InvariantDomain.creationInput (ownerBytes x.account) (BitVec.ofNat 32 n) := by
  rw [input,(seq_ticket zero tk).1]

end XRPL.CredDomainKeys
