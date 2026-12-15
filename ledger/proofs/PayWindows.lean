import PayArchive
import PayPath

/-! Arbitrary path lengths. Each step consumes the actual parent
    header and stores its digest under that header's sequence number. -/
namespace XRPL.PayWindows
open PayPath
open SHAMap (Digest)
open PayWindow (Window Spaces Chain record Reload Sample)
open PayArchive (Archive openRow Latest)
open SHAHalf (hash)
open SkipEntry (recentKey historyKey)

def extend (chain : Chain) (s : State) : List Child → Chain
  | [] => chain
  | d :: ds => extend (record chain s.header) (after d) ds

def parents (s : State) : List Child → List Finality.Header
  | [] => []
  | d :: ds => s.header :: parents (after d) ds

variable {sys : System} {s v : State} {is : List Input} {ds : List Child}
    {chain : Chain} {par : Finality.Header} {q : Nat}

theorem windows (spaces : Spaces) (win : Window chain s.header.seq.val s.tree)
    (tr : Trace sys s is ds v) :
    Window (extend chain s ds) v.header.seq.val v.tree := by
  induction tr generalizing chain with
  | nil => exact win
  | cons h _ ih => exact ih (PayWindow.advance spaces win h.certified)

theorem archive (spaces : Spaces) (win : Window chain s.header.seq.val s.tree)
    (arc : Archive chain s.header.seq.val s.tree) (tr : Trace sys s is ds v) :
    Archive (extend chain s ds) v.header.seq.val v.tree := by
  induction tr generalizing chain with
  | nil => exact arc
  | cons h _ ih =>
    exact ih (PayWindow.advance spaces win h.certified) (PayArchive.advance spaces win arc h.certified)

theorem reload (spaces : Spaces) (win : Window chain s.header.seq.val s.tree)
    (tr : Trace sys s is ds v) : Reload v.tree v.header.seq.val :=
  PayWindow.reload spaces (windows spaces win tr)

theorem preserve (spaces : Spaces) (win : Window chain s.header.seq.val s.tree)
    (arc : Archive chain s.header.seq.val s.tree) (sep : Separate)
    (canon : Mutation.canonical s.tree) (done : run sys s is = some (ds,v)) :
    Window (extend chain s ds) v.header.seq.val v.tree ∧
    Archive (extend chain s ds) v.header.seq.val v.tree ∧ Reload v.tree v.header.seq.val := by
  have tr := (run_iff sep canon).mp done
  exact ⟨windows spaces win tr,archive spaces win arc tr,reload spaces win tr⟩

theorem past (tr : Trace sys s is ds v) (earlier : q < s.header.seq.val) :
    extend chain s ds q = chain q := by
  induction tr generalizing chain with
  | nil => rfl
  | cons h _ ih =>
    have more := sequence h
    rw [extend,ih (by omega)]
    exact if_neg (Nat.ne_of_lt earlier)

theorem remembered (tr : Trace sys s is ds v) (seen : par ∈ parents s ds) :
    s.header.seq.val ≤ par.seq.val ∧ par.seq.val < v.header.seq.val ∧
    extend chain s ds par.seq.val = SHAHalf.hash (Finality.preimage par) := by
  induction tr generalizing chain with
  | nil => simp [parents] at seen
  | @cons s i d is ds v h tail ih =>
    have step := sequence h
    rw [parents] at seen
    rcases List.mem_cons.mp seen with rfl|later
    · have high := (height tail).2.1
      refine ⟨Nat.le_refl _,by omega,?_⟩
      rw [extend,past tail (by omega)]
      exact if_pos rfl
    obtain ⟨lo,hi,found⟩ := ih (chain := record chain s.header) later
    exact ⟨by omega,hi,found⟩

theorem digest (tr : Trace sys s is ds v) (seen : par ∈ parents s ds) :
    v.header.state = SHAMap.root hash v.tree := by
  have step (a : State) (inputs : List Input) (children : List Child)
      (walk : Trace sys a inputs children v)
      (start : a.header.state = SHAMap.root hash a.tree) :
      v.header.state = SHAMap.root hash v.tree := by
    clear tr seen
    induction walk with
    | nil => exact start
    | cons h _ ih => exact ih (header h).reproduced.digest
  cases tr with
  | nil => simp [parents] at seen
  | cons h tail => exact step _ _ _ tail (header h).reproduced.digest

theorem recent (spaces : Spaces) (win : Window chain s.header.seq.val s.tree)
    (tr : Trace sys s is ds v) (seen : par ∈ parents s ds)
    (near : v.header.seq.val - par.seq.val ≤ 256) :
    ∃ row, openRow v.header.state v.tree (recentKey hash) = some row ∧
      row.last + 1 = v.header.seq.val ∧
      Ancestry.hashAt row.hashes (v.header.seq.val-par.seq.val-1) =
        some (SHAHalf.hash (Finality.preimage par)) := by
  obtain ⟨lo,hi,found⟩ := remembered (chain := chain) tr seen
  have pos := Nat.lt_of_lt_of_le win.positive lo
  rw [← found]
  exact PayArchive.recent_proof (windows spaces win tr) (digest tr seen) pos hi near

theorem sampled (spaces : Spaces) (win : Window chain s.header.seq.val s.tree)
    (arc : Archive chain s.header.seq.val s.tree) (tr : Trace sys s is ds v)
    (seen : par ∈ parents s ds) (due : par.seq.val%256 = 0) :
    ∃ row, openRow v.header.state v.tree (historyKey hash par.seq.val) = some row ∧
      Latest v.header.seq.val par.seq.val row.last ∧
      Ancestry.hashAt row.hashes ((row.last-par.seq.val)/256) =
        some (SHAHalf.hash (Finality.preimage par)) := by
  obtain ⟨lo,hi,found⟩ := remembered (chain := chain) tr seen
  have pos := Nat.lt_of_lt_of_le win.positive lo
  rw [← found]
  exact PayArchive.history_proof (archive spaces win arc tr) (digest tr seen)
    ⟨pos,par.seq.isLt,due⟩ hi

end XRPL.PayWindows
