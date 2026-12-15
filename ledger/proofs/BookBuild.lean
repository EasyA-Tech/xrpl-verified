import BookRun
import BookLinks
import BookSequence

/-! Apply an ordered payment batch at one child height, seal the transaction
    map, then maintain history once. An empty batch still advances history. -/
namespace XRPL.BookBuild
open SHAMap (Tree root)
open SHAHalf (hash)
open Book (start Trace)
open LedgerPayment (Config matchesRoot)
open Record (Mark)
open HistoryPayment (Loaded load)

def gate (par : Finality.Header) (t : Tree) (xs : List (List Nat)) : Bool :=
  matchesRoot par t && decide (par.seq.val+1 < 256^4 ∧ (par.drops.val : Int) ≤ Accounting.cap ∧
    xs.length ≤ 2^32)

def Header (par : Finality.Header) (t : Tree) (xs : List (List Nat)) : Prop :=
  par.state = root hash t ∧ par.seq.val+1 < 256^4 ∧ (par.drops.val : Int) ≤ Accounting.cap ∧
    xs.length ≤ 2^32

def build (n : Nat) (c : Config) (par : Finality.Header) (clock : Seal.Timing) (t : Tree)
    (xs : List (List Nat)) : Option (List Mark × Seal.Block) := do
  if !gate par t xs then none else
  let (old,hist) ← load hash t par.seq.val
  let (ms,v) ← BookRun.run n c par (start par t) 0 xs
  let tx ← BookTx.build ms
  let b ← BookClose.finish par clock v.tree tx v.drops old hist
  some (ms,b)

def Certified (n : Nat) (c : Config) (par : Finality.Header) (clock : Seal.Timing)
    (t : Tree) (xs : List (List Nat)) (ms : List Mark) (b : Seal.Block) : Prop :=
  Header par t xs ∧ ∃ old hist v, Loaded hash t par.seq.val old hist ∧
    Trace n c par (start par t) xs ms v ∧ BookTx.Certified ms b.tx ∧
    BookClose.Result par clock v.tree b.tx v.drops old hist b

variable {n : Nat} {c : Config} {par : Finality.Header} {clock : Seal.Timing} {t : Tree}
    {xs : List (List Nat)} {ms : List Mark} {b : Seal.Block}

theorem gate_iff : gate par t xs = true ↔ Header par t xs := by
  simp only [gate,Header,Bool.and_eq_true,LedgerPayment.matchesRoot_iff,decide_eq_true_eq]

theorem build_iff (canon : Mutation.canonical t) :
    build n c par clock t xs = some (ms,b) ↔ Certified n c par clock t xs ms b := by
  have can : Mutation.canonical (start par t).tree := canon
  by_cases ok : Header par t xs
  · simp only [build,gate_iff.mpr ok,Bool.not_true,Bool.false_eq_true,if_false,
      Option.bind_eq_bind,Option.bind_eq_some]
    constructor
    · rintro ⟨⟨old,hist⟩,read,⟨marks,v⟩,run,tx,tree,out,done,eq⟩
      cases Option.some.inj eq
      have seen := HistoryPayment.load_iff.mp read
      have tr := (BookRun.run_iff can).mp run
      have res := (BookClose.finish_iff ok.2.1 (Book.final can tr) (BookLinks.loaded tr seen)).mp done
      have cert := (BookTx.build_iff (BookRun.valid tr ok.2.2.2)).mp tree
      obtain rfl := res.tx
      exact ⟨ok,old,hist,v,seen,tr,cert,res⟩
    rintro ⟨_,old,hist,v,seen,tr,cert,res⟩
    exact ⟨_,HistoryPayment.load_iff.mpr seen,_,(BookRun.run_iff can).mpr tr,
      _,(BookTx.build_iff cert.valid).mpr cert,_,BookClose.replay res,rfl⟩
  have fail : gate par t xs = false := Bool.eq_false_iff.mpr (mt gate_iff.mp ok)
  simp [build,Certified,ok,fail]

def Fault (n : Nat) (c : Config) (par : Finality.Header) (t : Tree) (xs : List (List Nat)) :=
  ¬Header par t xs ∨ load hash t par.seq.val = none ∨ BookRun.Stopped n c par (start par t) xs ∨
    ∃ ms v, Trace n c par (start par t) xs ms v ∧ BookTx.Collision ms

theorem no_collision {v : Book.State} (tr : Trace n c par (start par t) xs ms v)
    (limit : xs.length ≤ 2^32) : BookTx.build ms = none ↔ BookTx.Collision ms :=
  BookTx.collision_iff (BookRun.valid tr limit)
    (by rw [BookRun.wires tr]; exact BookSequence.unique_bytes tr)

theorem failure (canon : Mutation.canonical t) :
    build n c par clock t xs = none ↔ Fault n c par t xs := by
  have can : Mutation.canonical (start par t).tree := canon
  by_cases hd : Header par t xs
  · cases seen : load hash t par.seq.val with
    | none => simp [Fault,build,gate_iff.mpr hd,seen]
    | some data =>
      obtain ⟨old,hist⟩ := data
      cases run : BookRun.run n c par (start par t) 0 xs with
      | none =>
        simp [Fault,build,gate_iff.mpr hd,seen,run,(BookRun.failed_iff can).mp run]
      | some out =>
        obtain ⟨marks,v⟩ := out
        have tr := (BookRun.run_iff can).mp run
        have go (tx : Tree) := BookLinks.construct hd.2.1 can (HistoryPayment.load_iff.mp seen)
          tr clock tx
        have stuck : ¬BookRun.Stopped n c par (start par t) xs := by
          rw [← BookRun.failed_iff (i := 0) can,run]; simp
        have eq : (∃ ms v, Trace n c par (start par t) xs ms v ∧ BookTx.Collision ms) ↔
            BookTx.build marks = none := by
          rw [no_collision tr hd.2.2.2]
          refine ⟨?_,fun h => ⟨_,_,tr,h⟩⟩
          rintro ⟨_,_,tr',clash⟩
          cases Option.some.inj (run.symm.trans ((BookRun.run_iff can).mpr tr'))
          exact clash
        rw [Fault,eq]
        cases tree : BookTx.build marks with
        | none => simp [Fault,eq,build,gate_iff.mpr hd,seen,run,tree]
        | some tx =>
          obtain ⟨b,hit,_⟩ := go tx
          simp [Fault,hd,stuck,eq,build,gate_iff.mpr hd,seen,run,tree,hit]
  have fail : gate par t xs = false := Bool.eq_false_iff.mpr (mt gate_iff.mp hd)
  simp [Fault,hd,build,fail]
end XRPL.BookBuild
