import InvariantView

/-! Terminal trust-line checks over the ordered, active ledger callbacks. -/
namespace XRPL.FreezeLines
open InvariantCleanup (Event target)
open InvariantView (Context Attempt records)

abbrev ID := BitVec 160
abbrev Currency := BitVec 160
abbrev Flags := BitVec 32

structure Account where
  id : ID := 0
  flags : Flags := 0
  deriving DecidableEq

/-- Limit assets project Issue to some currency and other variants to none.
    Balances are signed observations on one scale per line. -/
structure Line where
  low : ID := 0
  high : ID := 0
  lowAsset : Option Currency := none
  highAsset : Option Currency := none
  flags : Flags := 0
  currency : Currency := 0
  balance : Int := 0
  deriving DecidableEq

structure Extra where
  account : Account := {}
  line : Line := {}
  prior : Int := 0

abbrev Row := Event × Extra

def attach (x : Context) (t : Attempt) (f : SHAMap.Key → Extra) : List Row :=
  (StateTable.events x.base t.table (StateTable.domain t.ops [])).map fun kc =>
    (⟨kc.2,t.lookups kc.1⟩,f kc.1)

theorem attach_eq (x : Context) (t : Attempt) (f : SHAMap.Key → Extra) :
    (attach x t f).map Prod.fst = records x t := by
  rw [attach, List.map_map]
  rfl

theorem attach_edits (x : Context) (t : Attempt) (f : SHAMap.Key → Extra) :
    ((attach x t f).map Prod.fst).map Event.edit = InvariantView.changes x t := by
  rw [attach_eq,InvariantView.records_eq]

def lines (xs : List Row) : List Line :=
  (xs.filter fun x => target x.1 == 0x72).map fun x => x.2.line

theorem lines_append (xs ys : List Row) : lines (xs ++ ys) = lines xs ++ lines ys := by
  simp [lines]

theorem line_iff {xs : List Row} {l : Line} :
    l ∈ lines xs ↔ ∃ x ∈ xs, target x.1 = 114 ∧ x.2.line = l := by
  simp [lines,and_assoc]

def flagged (w mask : Flags) : Bool := (w &&& mask) != 0
def lowFreeze (l : Line) := flagged l.flags 0x00400000
def highFreeze (l : Line) := flagged l.flags 0x00800000
def amm (l : Line) := flagged l.flags 0x01000000
def lowDeep (l : Line) := flagged l.flags 0x02000000
def highDeep (l : Line) := flagged l.flags 0x04000000
def global (a : Account) := flagged a.flags 0x00400000

theorem masked_bit (w : Flags) (j : Nat) (hj : j < 32) :
    flagged w ((1#32) <<< j) = w.getLsbD j := by
  have zero : w &&& ((1#32) <<< j) = 0#32 ↔ w.getLsbD j = false := by
    rw [BitVec.eq_of_getLsbD_eq_iff]
    constructor
    · intro h
      simpa only [BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_one,
        BitVec.getLsbD_zero,hj,decide_true,Nat.lt_irrefl,decide_false,Nat.sub_self,
        Bool.not_false,Bool.and_true,Bool.true_and,show decide (0 < 32) = true by decide] using h j hj
    · intro h i hi
      rw [BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_one,BitVec.getLsbD_zero]
      by_cases eq : i = j
      · simp [eq,h]
      · by_cases lt : i < j
        · simp [lt]
        · have gt : i-j ≠ 0 := by omega
          simp [gt]
  rw [Bool.eq_iff_iff,flagged,bne_iff_ne]
  change (¬w &&& ((1#32) <<< j) = 0#32) ↔ _
  simp only [zero,Bool.not_eq_false]

theorem flag_positions (l : Line) (a : Account) :
    lowFreeze l = l.flags.getLsbD 22 ∧ highFreeze l = l.flags.getLsbD 23 ∧
    amm l = l.flags.getLsbD 24 ∧ lowDeep l = l.flags.getLsbD 25 ∧
    highDeep l = l.flags.getLsbD 26 ∧ global a = a.flags.getLsbD 22 := by
  exact ⟨masked_bit l.flags 22 (by decide),masked_bit l.flags 23 (by decide),
    masked_bit l.flags 24 (by decide),masked_bit l.flags 25 (by decide),
    masked_bit l.flags 26 (by decide),masked_bit a.flags 22 (by decide)⟩

def xrp (l : Line) := l.lowAsset == some 0 || l.highAsset == some 0
def unpaired (l : Line) := (lowDeep l && !lowFreeze l) || (highDeep l && !highFreeze l)

def update (fix : Bool) (bad : Line → Bool) (acc : Bool) (l : Line) : Bool :=
  if fix then acc || bad l else bad l

def scan (fix : Bool) (bad : Line → Bool) (xs : List Row) : Bool :=
  !(lines xs).foldl (update fix bad) false

def visit (fix : Bool) (bad : Line → Bool) (acc : Bool) (x : Row) :=
  if target x.1 == 114 then update fix bad acc x.2.line else acc

theorem callback_fold (fix : Bool) (bad : Line → Bool) (xs : List Row) (acc : Bool) :
    xs.foldl (visit fix bad) acc = (lines xs).foldl (update fix bad) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold lines at ih ⊢
    cases he : (target x.1 == 114) <;>
      simp only [List.foldl_cons,visit,he,List.filter_cons,List.map_cons,if_true,
        Bool.false_eq_true,if_false,ih]

theorem callback_result (fix : Bool) (bad : Line → Bool) (xs : List Row) :
    scan fix bad xs = !(xs.foldl (visit fix bad) false) := by
  rw [callback_fold]
  rfl

def noXRP (fix : Bool) (xs : List Row) := scan fix xrp xs
def noDeep (fix : Bool) (xs : List Row) := scan fix unpaired xs

def Selected (fix : Bool) (xs : List Row) (l : Line) : Prop :=
  if fix then l ∈ lines xs else (lines xs).getLast? = some l

theorem fold_all (bad : Line → Bool) (ls : List Line) (acc : Bool) :
    ls.foldl (update true bad) acc = false ↔ acc = false ∧ ∀ l ∈ ls, bad l = false := by
  induction ls generalizing acc with
  | nil => simp
  | cons l ls ih => rw [List.foldl_cons,ih]; simp [update,and_assoc]

theorem fold_last (bad : Line → Bool) (ls : List Line) (acc : Bool) :
    ls.foldl (update false bad) acc =
      ((ls.getLast?).map bad).getD acc := by
  induction ls generalizing acc with
  | nil => rfl
  | cons l ls ih =>
    rw [List.foldl_cons,ih,List.getLast?_cons]
    cases ls.getLast? <;> rfl

variable {fix : Bool} {xs ys : List Row} {l : Line}

theorem scan_iff {bad : Line → Bool} :
    scan fix bad xs = true ↔ ∀ a, Selected fix xs a → bad a = false := by
  cases fix
  · simp only [scan, Bool.not_eq_true',fold_last,Selected,Bool.false_eq_true,if_false]
    cases (lines xs).getLast? <;> simp
  · simp [scan,fold_all,Selected]

theorem selected_legacy :
    Selected false xs l ↔ ∃ ys, lines xs = ys ++ [l] := by
  exact List.getLast?_eq_some_iff

theorem selected_mem (h : Selected fix xs l) : l ∈ lines xs := by
  cases fix
  · exact List.mem_of_getLast? h
  · exact h

theorem stronger {bad : Line → Bool} (h : scan true bad xs = true) :
    scan fix bad xs = true := by
  exact scan_iff.mpr fun a ha => scan_iff.mp h a (selected_mem ha)

theorem scan_append {bad : Line → Bool} :
    scan true bad (xs ++ ys) = true ↔ scan true bad xs = true ∧ scan true bad ys = true := by
  simp only [scan_iff,Selected,if_true,lines_append,List.mem_append,or_imp,forall_and]

theorem scan_legacy_suffix {bad : Line → Bool} (nonempty : lines ys ≠ []) :
    scan false bad (xs ++ ys) = scan false bad ys := by
  simp only [scan,fold_last,lines_append,List.getLast?_append]
  cases h : lines ys with
  | nil => contradiction
  | cons a l => rw [List.getLast?_cons]; rfl

theorem noXRP_iff :
    noXRP fix xs = true ↔ ∀ a, Selected fix xs a →
      a.lowAsset ≠ some 0 ∧ a.highAsset ≠ some 0 := by
  simp [noXRP,scan_iff,xrp]

theorem noDeep_iff :
    noDeep fix xs = true ↔ ∀ a, Selected fix xs a →
      (lowDeep a = true → lowFreeze a = true) ∧
      (highDeep a = true → highFreeze a = true) := by
  simp [noDeep,scan_iff,unpaired]

theorem terminal_guarantees (hx : noXRP true xs = true) (hd : noDeep true xs = true)
    (x : Row) (mem : x ∈ xs) (tag : target x.1 = 114) :
    x.2.line.lowAsset ≠ some 0 ∧ x.2.line.highAsset ≠ some 0 ∧
      (lowDeep x.2.line = true → lowFreeze x.2.line = true) ∧
      (highDeep x.2.line = true → highFreeze x.2.line = true) := by
  have sel : Selected true xs x.2.line := line_iff.mpr ⟨x,mem,tag,rfl⟩
  exact ⟨(noXRP_iff.mp hx _ sel).1,(noXRP_iff.mp hx _ sel).2,noDeep_iff.mp hd _ sel⟩

theorem no_lines (empty : lines xs = []) :
    noXRP fix xs = true ∧ noDeep fix xs = true := by
  simp [noXRP,noDeep,scan,empty]

end XRPL.FreezeLines
