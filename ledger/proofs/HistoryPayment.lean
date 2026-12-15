import LedgerPayment
import SkipCodec

/-! One direct Payment from decoded account, fee, preauthorization and
    LedgerHashes records. No prior-history rows supplied by the caller. -/
namespace XRPL.HistoryPayment
open SHAMap SkipEntry
open SHAHalf (hash accountKey)
open LedgerPayment (Config Ready auth)
open StoredPayment (Closed)

def validLast (old : Option SkipEntry.Row) (n step : Nat) : Bool :=
  old.all (fun r => r.last + step == n)

def load (h : Hash) (t : Tree) (n : Nat) : Option (Option SkipEntry.Row × Option SkipEntry.Row) := do
  let old ← SkipCodec.fetch t (recentKey h)
  if !(0 < n && (prior old).length == min (n-1) 256 && validLast old n 1) then none else
    if n % 256 = 0 then
      let hist ← SkipCodec.fetch t (historyKey h n)
      if !TreeUpdate.sameKey (historyKey h n) (recentKey h) &&
          decide ((prior hist).length ≤ slot n) && validLast hist n 256 then
        some (old,hist)
      else none
    else some (old,none)

def build (c : Config) (parent : Finality.Header) (clock : Seal.Timing)
    (t : Tree) (bs : List Nat) : Option (List Record.Mark × Seal.Block) := do
  let (old,hist) ← load hash t parent.seq.val
  LedgerPayment.history c parent clock t bs old hist

def Ended (x : Option SkipEntry.Row) (n step : Nat) :=
  ∀ r, x = some r → r.last + step = n

def Stored (t : Tree) (k : Key) (old : Option SkipEntry.Row) :=
  (∀ r, old = some r → SkipEntry.Valid r) ∧ lookup k 0 t = old.map SkipEntry.encode

def Loaded (h : Hash) (t : Tree) (n : Nat) (old hist : Option SkipEntry.Row) :=
  Stored t (recentKey h) old ∧ 0 < n ∧
  (prior old).length = min (n-1) 256 ∧ Ended old n 1 ∧
  (if n % 256 = 0 then Stored t (historyKey h n) hist ∧
      historyKey h n ≠ recentKey h ∧ (prior hist).length ≤ slot n ∧ Ended hist n 256
    else hist = none)

variable {h : Hash} {t : Tree} {k : Key} {n step : Nat} {old hist : Option SkipEntry.Row}
  {c : Config} {parent : Finality.Header} {clock : Seal.Timing} {bs : List Nat}
  {ms : List Record.Mark} {b : Seal.Block}

theorem last_iff : validLast old n step = true ↔ Ended old n step := by
  cases old <;> simp [validLast,Ended,Option.all]

theorem different {x y : Key} : (!TreeUpdate.sameKey x y) = true ↔ x ≠ y := by
  rw [Bool.not_eq_true',Bool.eq_false_iff,Ne,TreeUpdate.sameKey_iff]

theorem stored_iff : SkipCodec.fetch t k = some old ↔ Stored t k old := SkipCodec.fetch_iff

theorem load_iff : load h t n = some (old,hist) ↔ Loaded h t n old hist := by
  by_cases due : n % 256 = 0
  · simp only [load,if_pos due,Option.bind_eq_bind,Option.bind_eq_some,Loaded]
    constructor
    · rintro ⟨recent,hit,got⟩
      split at got
      · contradiction
      rename_i first
      simp [last_iff] at first
      obtain ⟨page,found,final⟩ := Option.bind_eq_some.mp got
      split at final
      · rename_i checks
        cases final
        simp only [Bool.and_eq_true,different,decide_eq_true_eq,last_iff] at checks
        exact ⟨stored_iff.mp hit,Nat.pos_of_ne_zero first.1.1,first.1.2,first.2,
          stored_iff.mp found,checks.1.1,checks.1.2,checks.2⟩
      contradiction
    rintro ⟨rr,pos,len,last,hh,apart,bound,ending⟩
    refine ⟨old,stored_iff.mpr rr,?_⟩
    simp only [pos,decide_true,len,beq_self_eq_true,last_iff.mpr last,Bool.and_self,
      Bool.not_true,Bool.false_eq_true,if_false,Option.bind_eq_some]
    exact ⟨hist,stored_iff.mpr hh,by simp [different.mpr apart,bound,last_iff.mpr ending]⟩
  simp only [load,if_neg due,Option.bind_eq_bind,Option.bind_eq_some,Loaded]
  constructor
  · rintro ⟨recent,hit,got⟩
    split at got
    · contradiction
    rename_i first
    cases got
    simp [last_iff] at first
    exact ⟨stored_iff.mp hit,Nat.pos_of_ne_zero first.1.1,first.1.2,first.2,rfl⟩
  rintro ⟨rr,pos,len,last,rfl⟩
  exact ⟨old,stored_iff.mpr rr,by simp [pos,len,last_iff.mpr last]⟩

theorem present (ok : Loaded h t n old hist) : SkipClose.present t h n old hist = true := by
  apply (SkipClose.present_iff ..).mpr
  refine ⟨ok.1.2,?_⟩
  intro due
  have page := ok.2.2.2.2
  rw [if_pos due] at page
  exact ⟨page.1.2,page.2.1⟩

theorem bounded (ok : Loaded h t n old hist) (due : n % 256 = 0) :
    (prior old).length ≤ 256 ∧ (prior hist).length < 256 := by
  have page := ok.2.2.2.2
  rw [if_pos due] at page
  exact ⟨ok.2.2.1 ▸ Nat.min_le_right _ _,Nat.lt_of_le_of_lt page.2.2.1
    (Nat.mod_lt _ (by decide))⟩

def Apart (h : Hash) (index : Nat → Key) (n : Nat) : Prop :=
  (∀ a, recentKey h ≠ index a) ∧
    (n % 256 = 0 → ∀ a, historyKey h n ≠ index a)

def Certified (c : Config) (parent : Finality.Header) (clock : Seal.Timing)
    (t : Tree) (bs : List Nat) (ms : List Record.Mark) (b : Seal.Block) :=
  ∃ old hist f p x y, Loaded hash t parent.seq.val old hist ∧ Ready c parent t bs f p x y ∧
    Closed (auth c) f parent clock t bs p x y (SkipClose.plan hash parent old hist) ms b

theorem separate (a : StoredPayment.Crypto) (f : StoredPolicy.Fees) (t : Tree)
    (sep : Apart h a.index parent.seq.val) :
    Seal.separate (StoredPayment.derived a f t) (SkipClose.plan h parent old hist) :=
  SkipClose.disjoint sep.1 sep.2

theorem build_iff (canon : Mutation.canonical t) (sep : Apart hash (auth c).index parent.seq.val) :
    build c parent clock t bs = some (ms,b) ↔ Certified c parent clock t bs ms b := by
  simp only [build,Option.bind_eq_bind,Option.bind_eq_some]
  constructor
  · rintro ⟨⟨old,hist⟩,hit,OK⟩
    have loaded := load_iff.mp hit
    obtain ⟨f,p,x,y,good,cl⟩ :=
      (LedgerPayment.history_iff canon (present loaded)
        (fun f => separate (auth c) f t sep)).mp OK
    exact ⟨_,_,_,_,_,_,loaded,good,cl⟩
  rintro ⟨old,hist,f,p,x,y,loaded,good,cl⟩
  refine ⟨(old,hist),load_iff.mpr loaded,?_⟩
  exact (LedgerPayment.history_iff canon (present loaded)
    (fun f => separate (auth c) f t sep)).mpr ⟨f,p,x,y,good,cl⟩

end XRPL.HistoryPayment
