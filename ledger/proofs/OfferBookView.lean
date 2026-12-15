import OfferBuild
import InvariantBook

/-! Supply projected placement edits to the book-directory and DEX
    invariants. The roots describe the callbacks for newly created books. -/
namespace XRPL.OfferBookView
open OfferCreate (Packet Asset)
open OfferBuild (hybrid row build primary secondary)
open OfferDecision (Facts Placement initial)
open OfferBookKey (scope digest)
open Activation (Rules)
open InvariantDomain (Row Env)
open InvariantBook (Good)
open InvariantDEX (HybridOK)

def flags (passive sell hybrid : Bool) : BitVec 32 :=
  (if passive then 0x10000 else 0) ||| (if sell then 0x20000 else 0) |||
    (if hybrid then 0x40000 else 0)

def offer (r : Rules) (x : Packet) (seq : Nat) (f : Facts) : Row :=
  let o := build r x seq f
  (OfferIndex.digest (OfferBuild.key x seq),
    ⟨⟨none,.other,false⟩,{newOther := 111}⟩,
    {domain := scope o.row.domain, flags := flags o.passive o.sell o.row.hybrid,
     additionalBooks := o.row.additional.map List.length})

def callback (pays gets : Asset) (domain : Option Nat) (word rate : Nat) : Row :=
  let k := digest pays gets domain word
  (k,⟨⟨none,.other,false⟩,{newOther := 100}⟩,
    {root := k,domain := scope domain,rate := some (BitVec.ofNat 64 rate),
     paysCurrency := !pays.token,paysIssuer := !pays.token,paysMPT := pays.token,
     getsCurrency := !gets.token,getsIssuer := !gets.token,getsMPT := gets.token})

def main (r : Rules) (x : Packet) (f : Facts) :=
  callback x.pays.asset x.gets.asset x.domain (initial r x f).quality (initial r x f).quality

def extra (r : Rules) (x : Packet) (f : Facts) :=
  callback x.pays.asset x.gets.asset none (OfferDecision.openRate r x f) (initial r x f).quality

def bundle (r : Rules) (x : Packet) (seq : Nat) (f : Facts) : List Row :=
  [offer r x seq f,main r x f] ++ (if hybrid x then [extra r x f] else [])

variable {r : Rules} {x : Packet} {seq close : Nat} {cancel : Int} {f : Facts} {env : Env}
  {p g : Asset} {d : Option Nat} {word rate : Nat} {edits : List Row} {e : Row}

theorem indexes (r : Rules) (x : Packet) (seq : Nat) (f : Facts) :
    CredDomainKeys.unsigned (offer r x seq f).1 = (row r x seq f).index ∧
    CredDomainKeys.unsigned (main r x f).1 = (primary r x f).directory ∧
    CredDomainKeys.unsigned (extra r x f).1 = (secondary r x f).directory :=
  ⟨rfl,rfl,rfl⟩

theorem placement (h : Placement r x f close cancel) (yes : hybrid x = true) :
    (offer r x seq f).2.2.domain.isSome = true ∧
    (offer r x seq f).2.2.additionalBooks = some 1 ∧
    (row r x seq f).additional = some [secondary r x f] := by
  have tagged := ((OfferBuild.pages (seq := seq) h).2.2 yes).1
  simp [offer,build,row,scope,yes,Option.isSome_iff_ne_none,tagged]

theorem combined (p s h : Bool) :
    (flags p s h &&& InvariantDEX.hybridMask == InvariantDEX.hybridMask) = h := by
  cases p <;> cases s <;> cases h <;> decide

theorem hybrid_iff : InvariantDEX.hybrid (offer r x seq f) = hybrid x := by
  change (true && (flags (build r x seq f).passive (build r x seq f).sell (hybrid x) &&&
      InvariantDEX.hybridMask == InvariantDEX.hybridMask)) = _
  rw [combined,Bool.true_and]

theorem one (pass : Placement r x f close cancel) :
    HybridOK r (offer r x seq f) := by
  intro hy
  rw [hybrid_iff] at hy
  obtain ⟨tag,additional,_⟩ := placement (seq := seq) pass hy
  exact ⟨tag,1,additional,by split <;> decide⟩

theorem callback_equiv : Good env (callback p g d word rate) ↔
    BitVec.ofNat 64 rate = BitVec.ofNat 64 word := by
  have root : (callback p g d word rate).1 = (callback p g d word rate).2.2.root := rfl
  have active : InvariantBook.selected (callback p g d word rate) = true := rfl
  have marked : InvariantBook.marker (callback p g d word rate).2.2 = true := rfl
  have exactWord : BookIndex.quality (callback p g d word rate).1 = BitVec.ofNat 64 word :=
    BookIndex.directory_quality ..
  have set : (callback p g d word rate).2.2.rate = some (BitVec.ofNat 64 rate) := rfl
  simp only [Good,active,marked,true_implies,exactWord,set,Option.some.injEq]
  simp [root]

theorem main_ok : Good env (main r x f) := callback_equiv.mpr rfl

theorem extra_ok (on : InvariantBook.enforce r = true) : Good env (extra r x f) := by
  apply callback_equiv.mpr
  have rate : OfferDecision.openRate r x f = (initial r x f).quality :=
    if_pos on
  rw [rate]

theorem extra_exact : Good env (extra r x f) ↔
    (initial r x f).quality % 2^64 = (OfferDecision.openRate r x f) % 2^64 := by
  rw [extra,callback_equiv,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat]

theorem picked {ed : Row} : ed ∈ bundle r x seq f ↔
    ed = offer r x seq f ∨ ed = main r x f ∨ (hybrid x = true ∧ ed = extra r x f) := by
  by_cases yes : hybrid x = true <;> simp [bundle,yes,or_assoc]

theorem book (sub : edits ⊆ bundle r x seq f) :
    InvariantBook.check r env edits = true := by
  apply InvariantBook.check_iff.mpr
  intro on ed m
  rcases picked.mp (sub m) with h|h|⟨_,h⟩
  · subst ed
    have off : InvariantBook.selected (offer r x seq f) = false := rfl
    exact fun bad => (Bool.false_ne_true (off.symm.trans bad)).elim
  · exact h.symm ▸ main_ok
  exact h.symm ▸ extra_ok on

theorem roots (r : Rules) (x : Packet) (seq : Nat) (f : Facts) (env : Env) :
    InvariantBook.check r env (bundle r x seq f) = true := book (List.Subset.refl _)

def Fits (r : Rules) (domain : Option SHAMap.Key) (ed : Row) :=
  HybridOK r ed ∧ ∀ k, domain = some k →
     (∀ j ∈ InvariantDEX.tracked r ed, k = j) ∧ InvariantDEX.forbidden r ed = false

theorem callback_fits {dom : Option SHAMap.Key} (matchesDomain : scope d = none ∨ scope d = dom) :
    Fits r dom (callback p g d word rate) := by
  have hy : InvariantDEX.hybrid (callback p g d word rate) = false := rfl
  have tracked : InvariantDEX.tracked r (callback p g d word rate) = scope d := by
    simp [InvariantDEX.tracked,callback,InvariantDEX.seen,InvariantDEX.directory,
      InvariantCleanup.target,InvariantCleanup.tag,InvariantDEX.dirType]
  have ordinary : InvariantDEX.forbidden r (callback p g d word rate) = false := by
    simp [InvariantDEX.forbidden,InvariantDEX.regular,InvariantDEX.offer,callback,
      InvariantCleanup.target,InvariantCleanup.tag,InvariantDEX.offerType]
  refine ⟨fun bad => (Bool.false_ne_true (hy.symm.trans bad)).elim,?_⟩
  intro k hit
  refine ⟨?_,ordinary⟩
  intro j mem
  rw [tracked] at mem
  rcases matchesDomain with absent|same
  · simp [absent] at mem
  rw [same,hit] at mem
  exact Option.some.inj mem

theorem offer_fits (pass : Placement r x f close cancel) :
    Fits r (scope x.domain) (offer r x seq f) := by
  refine ⟨one pass,?_⟩
  intro k specified
  have tag : (offer r x seq f).2.2.domain = some k := specified
  have kind : InvariantDEX.offer (offer r x seq f) = true := rfl
  have kept : (offer r x seq f).2.1.edit.deleted = false := rfl
  simp [InvariantDEX.tracked,InvariantDEX.seen,kind,tag,kept,InvariantDEX.forbidden,
    InvariantDEX.regular]

theorem all_fit (pass : Placement r x f close cancel) (m : e ∈ bundle r x seq f) :
    Fits r (scope x.domain) e := by
  rcases picked.mp m with h|h|⟨_,h⟩
  · subst e; exact offer_fits pass
  · subst e; exact callback_fits (.inr rfl)
  subst e
  exact callback_fits (.inl rfl)

theorem dex_iff (pass : Placement r x f close cancel)
    (source : env.txDomain = scope x.domain) (sub : edits ⊆ bundle r x seq f) :
    InvariantDEX.check r 7 0 env edits = true ↔
    ∀ k, scope x.domain = some k → env.existsAt InvariantDomain.domainType k = true := by
  rw [InvariantDEX.active_iff (tx := 7) rfl (.inr rfl)]
  constructor
  · intro h k tag
    exact (h.2 k (source.trans tag)).1
  intro active
  refine ⟨fun _ ed m => (all_fit pass (sub m)).1,?_⟩
  intro k hit
  have tag := source.symm.trans hit
  exact ⟨active k tag,fun ed m => ((all_fit pass (sub m)).2 k tag).1,
    fun ed m => ((all_fit pass (sub m)).2 k tag).2⟩

theorem cancellation (r : Rules) (rc : Int) (env : Env) (edits : List Row) :
    InvariantDEX.check r 8 rc env edits = true := by
  apply InvariantDEX.check_iff.mpr
  intro _ eligible
  have invalid : ¬ (8 = InvariantDEX.payment ∨ 8 = InvariantDEX.offerCreate) := by decide
  exact (invalid eligible).elim

theorem together (pass : Placement r x f close cancelCode)
    (source : env.txDomain = scope x.domain)
    (valid : ∀ k, scope x.domain = some k → env.existsAt InvariantDomain.domainType k = true) :
    InvariantBook.check r env (bundle r x seq f) = true ∧
      InvariantDEX.check r 7 0 env (bundle r x seq f) = true :=
  ⟨roots ..,(dex_iff pass source (List.Subset.refl _)).mpr valid⟩

theorem book_extension {more : List Row} (sub : edits ⊆ bundle r x seq f) :
    InvariantBook.check r env (edits ++ more) = InvariantBook.check r env more := by
  apply Bool.eq_iff_iff.mpr
  rw [InvariantBook.check_iff,InvariantBook.check_iff]
  constructor
  · exact fun h yes v m => h yes v (List.mem_append_right _ m)
  intro h yes v mem
  rcases List.mem_append.mp mem with left|right
  · exact (InvariantBook.check_iff.mp (book (env := env) sub)) yes v left
  exact h yes v right

theorem dex_extension {more : List Row} (pass : Placement r x f close cancelCode)
    (source : env.txDomain = scope x.domain) (sub : edits ⊆ bundle r x seq f) :
    InvariantDEX.check r 7 0 env (edits ++ more) = InvariantDEX.check r 7 0 env more := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact InvariantDEX.restrict_rows (fun _ m => List.mem_append_right _ m)
  intro h
  rw [InvariantDEX.active_iff (tx := 7) rfl (.inr rfl)] at h ⊢
  refine ⟨?_,?_⟩
  · intro kind v m
    rcases List.mem_append.mp m with left|right
    · exact (all_fit pass (sub left)).1
    exact h.1 kind v right
  intro k hit
  obtain ⟨existsKey,uniform,ordinary⟩ := h.2 k hit
  have tag := source.symm.trans hit
  refine ⟨existsKey,?_,?_⟩
  · intro v m
    rcases List.mem_append.mp m with left|right
    · exact ((all_fit pass (sub left)).2 k tag).1
    exact uniform v right
  intro v m
  rcases List.mem_append.mp m with left|right
  · exact ((all_fit pass (sub left)).2 k tag).2
  exact ordinary v right

end XRPL.OfferBookView
