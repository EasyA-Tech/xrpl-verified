import PathField

/-! Exact layout of one path element, with all bits and lengths. -/
namespace XRPL.PathBits
open PathField
open FlowInterface (Element PathAsset)
open NativeWire (getBE putBE getBE_iff)

def Small (x : Option Nat) := ∀ n, x = some n → n < 256^20
def Fit : Option PathAsset → Prop
  | none => True
  | some (.currency c) => c < 256^20
  | some (.mpt n) => n < 256^24

def Valid (e : Element) := Small e.account ∧ Fit e.asset ∧ Small e.issuer
def Legal (e : Element) := Valid e ∧ tag e ≠ 0

variable {x : Option Nat} {a : Option PathAsset} {bs t : List Nat} {e : Element}
  {k : Kind} {b : Bool} {n : Nat} {f : Flags}

theorem select_code (f : Flags) :
    select (code f) = if code f = 0 then none else some f := by
  rcases f with ⟨a,j,i⟩
  cases a <;> cases j <;> cases i <;> decide

theorem found : select n = some f ↔ code f = n ∧ n ≠ 0 := by
  constructor
  · intro h
    unfold select at h
    dsimp only at h
    (repeat' split at h) <;> simp_all
  rintro ⟨rfl,nz⟩
  rw [select_code,if_neg nz]

theorem size (f : Flags) : code f < 255 := by
  rcases f with ⟨a,j,i⟩
  cases a <;> cases j <;> cases i <;> decide

theorem permitted : (select n).isSome = true ↔
    n ∈ [1,16,17,32,33,48,49,64,65,96,97] := by
  constructor
  · intro h
    obtain ⟨⟨account,k,issuer⟩,e⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨rfl,nz⟩ := found.mp e
    cases account <;> cases k <;> cases issuer <;> first | decide | exact (nz rfl).elim
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide

theorem natural : readNat b bs = some (x,t) ↔
    x.isSome = b ∧ Small x ∧ bs = putNat x ++ t := by
  cases b <;> cases x <;> simp [readNat,Small,putNat,Option.map_eq_some,getBE_iff,Prod.exists]

theorem asset : readAsset k bs = some (a,t) ↔
    kind a = k ∧ Fit a ∧ bs = putAsset a ++ t := by
  cases k <;> rcases a with _|(_|_) <;>
    simp [readAsset,Fit,putAsset,kind,Option.map_eq_some,getBE_iff,Prod.exists]

theorem decode : readFields f bs = some (e,t) ↔
    flags e = f ∧ Valid e ∧ bs = fields e ++ t := by
  rcases f with ⟨a,k,b⟩
  rcases e with ⟨x,v,i⟩
  simp only [readFields,bind,Option.bind_eq_some,Prod.exists,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq,Element.mk.injEq,natural,asset,flags,Flags.mk.injEq,Valid,fields]
  constructor
  · rintro ⟨u,bs1,⟨ha,s,rfl⟩,w,bs2,⟨hk,g,rfl⟩,j,t',⟨hb,p,rfl⟩,⟨rfl,rfl,rfl⟩,rfl⟩
    exact ⟨⟨ha,hk,hb⟩,⟨s,g,p⟩,by simp [List.append_assoc]⟩
  rintro ⟨⟨rfl,rfl,rfl⟩,⟨s,g,p⟩,rfl⟩
  exact ⟨x,putAsset v ++ putNat i ++ t,⟨rfl,s,by simp [List.append_assoc]⟩,
    v,putNat i ++ t,⟨rfl,g,by simp [List.append_assoc]⟩,
    i,t,⟨rfl,p,rfl⟩,⟨rfl,rfl,rfl⟩,rfl⟩

end XRPL.PathBits
