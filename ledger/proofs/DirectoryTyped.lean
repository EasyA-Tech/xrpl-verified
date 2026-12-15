import DirectoryBuild

/-! Recover the owner or book metadata as well as the projected page.
    For nonzero links either keep bit gives the same present word. -/
namespace XRPL.DirectoryTyped
open DirectoryChain (Dir Page)
open DirectoryBuild (Book Metadata Description Fits Valid build link currency issuer mpt)
open DirectoryRecord (Record page encode decode)
open OfferCreate (Asset)
open OracleWire (Bytes)

def unpack (c i t : Option Nat) : Option Asset :=
  match t with
  | some x => some (.mpt (x / 2^160) (x % 2^160))
  | none => do return .issue (← c) (← i)

def readBook (r : Record) : Option Book := do
  let rate ← r.exchangeRate
  let p ← unpack r.paysCurrency r.paysIssuer r.paysMPT
  let g ← unpack r.getsCurrency r.getsIssuer r.getsMPT
  return ⟨p,g,rate,r.domain⟩

def data (r : Record) : Metadata :=
  ⟨r.flags,r.previousLedger,r.previousID,r.sponsor,
    r.prev == some 0,r.next == some 0,readBook r⟩

def normalize (p : Page) (m : Metadata) : Metadata :=
  {m with keepPrev := m.keepPrev && p.prev == 0, keepNext := m.keepNext && p.next == 0}

theorem unpack_ok {a : Asset} (v : OfferBookKey.Sized a) :
    unpack (currency a) (issuer a) (mpt a) = some a := by
  cases a with
  | issue c i => rfl
  | mpt s i =>
    obtain ⟨_,hi⟩ := v
    have eq : (s * 2^160 + i) / 2^160 = s := by omega
    have md : (s * 2^160 + i) % 2^160 = i := by omega
    simp only [currency,issuer,mpt,unpack,eq,md]

theorem read_book {d : Dir} {m : Metadata} (v : Valid d m) (p : Page) :
    readBook (build d p m) = m.book := by
  have desc := v.2.2.2.2.2
  cases hb : m.book with
  | none =>
    simp [readBook,build,hb]
  | some b =>
    rw [hb] at desc
    cases d with
    | owner => contradiction
    | book k =>
      obtain ⟨hp,hg,_,_⟩ := desc
      simp [readBook,build,hb,unpack_ok hp,unpack_ok hg]

theorem keep (i : Nat) (k : Bool) :
    (link i k == some 0) = (k && i == 0) := by
  by_cases h : i = 0 <;> cases k <;> simp [link,h]

theorem data_build {d : Dir} {m : Metadata} (v : Valid d m) (p : Page) :
    data (build d p m) = normalize p m := by
  rw [data,read_book v]
  simp only [build,keep,normalize]

theorem canonical (r : Record) : normalize (page r) (data r) = data r := by
  simp only [normalize,page,data]
  cases r.prev <;> cases r.next <;> simp

theorem build_eq (d : Dir) (p : Page) (m : Metadata) :
    build d p (normalize p m) = build d p m := by
  have eq (n : Nat) (k : Bool) : link n (k && n == 0) = link n k := by
    by_cases h : n = 0 <;> cases k <;> simp [link,h]
  simp only [build,normalize,eq]

theorem valid_eq (d : Dir) (p : Page) (m : Metadata) :
    Valid d (normalize p m) ↔ Valid d m := Iff.rfl

instance sizedDir (d : Dir) : Decidable (DirectoryAddress.Sized d) := by
  cases d <;> unfold DirectoryAddress.Sized <;> infer_instance

instance sizedAsset (a : Asset) : Decidable (OfferBookKey.Sized a) := by
  cases a <;> unfold OfferBookKey.Sized <;> infer_instance

instance description (d : Dir) (b : Option Book) : Decidable (Description d b) := by
  cases d <;> cases b <;> unfold Description <;> infer_instance

def recover (d : Dir) (bs : Bytes) : Option (Page × Metadata) := do
  let r ← decode bs
  let p := page r
  let m := data r
  if Fits p ∧ Valid d m ∧ build d p m = r then some (p,m) else none

variable {d : Dir} {p : Page} {m : Metadata} {bs : Bytes}

theorem recover_build (v : Valid d m) (h : Fits p) :
    recover d (encode (build d p m)) = some (p,normalize p m) := by
  simp only [recover,DirectoryRecord.decode_encode (DirectoryBuild.valid v h),
    Option.bind_eq_bind,Option.some_bind,DirectoryBuild.page,data_build v,valid_eq,build_eq]
  exact if_pos ⟨h,v,trivial⟩

theorem recover_iff :
    recover d bs = some (p,m) ↔ Fits p ∧ Valid d m ∧ normalize p m = m ∧
      bs = encode (build d p m) := by
  constructor
  · intro hit
    cases hr : decode bs with
    | none => simp [recover,hr] at hit
    | some r =>
      simp only [recover,hr,Option.bind_eq_bind,Option.some_bind] at hit
      split at hit
      · rename_i yes
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
        exact ⟨yes.1,yes.2.1,canonical r,by rw [yes.2.2]; exact (DirectoryRecord.decode_iff.mp hr).2⟩
      contradiction
  · rintro ⟨h,v,n,rfl⟩
    rw [recover_build v h,n]

theorem wrong_root {r : Record} (read : decode bs = some r)
    (ne : r.root ≠ DirectoryAddress.root d) : recover d bs = none := by
  cases h : recover d bs with
  | none => rfl
  | some pair =>
    obtain ⟨p,m⟩ := pair
    obtain ⟨fits,ok,_,eq⟩ := recover_iff.mp h
    rw [eq,DirectoryRecord.decode_encode (DirectoryBuild.valid ok fits)] at read
    obtain rfl := Option.some.inj read
    exact False.elim (ne rfl)

end XRPL.DirectoryTyped
