import BookLinks
import BookTx

/-! Every block closes a finite list of admitted payments, possibly empty.
    The next block starts from its actual header, state and remaining drops. -/
namespace XRPL.BookChain
open SHAMap (Tree)
open SHAHalf (hash)
open LedgerPayment (Config)
open Record (Mark)
open Finality (Header)
open Seal (Block)
open PayWindow (Window Spaces Chain record Reload)
open PayArchive (Archive openRow Latest)
open SkipEntry (recentKey historyKey)

abbrev Batch := List (List Nat)
abbrev Output := List Mark × Block

def Child (n : Nat) (c : Config) (par : Header) (t : Tree)
    (xs : Batch) (ms : List Mark) (b : Block) : Prop :=
  ∃ clock old hist v, HistoryPayment.Loaded hash t par.seq.val old hist ∧
    Book.Trace n c par (Book.start par t) xs ms v ∧ BookTx.Certified ms b.tx ∧
    BookClose.Result par clock v.tree b.tx v.drops old hist b

inductive Path (n : Nat) (c : Config) :
    Header → Tree → List Batch → List Output → Header → Tree → Prop where
  | nil (par t) : Path n c par t [] [] par t
  | cons {par t xs ms b rest blocks p w} : Child n c par t xs ms b →
      Path n c b.header b.state.tree rest blocks p w →
      Path n c par t (xs::rest) ((ms,b)::blocks) p w

def extend (chain : Chain) (par : Header) : List Output → Chain
  | [] => chain
  | (_,b) :: ds => extend (record chain par) b.header ds

def parents (par : Header) : List Output → List Header
  | [] => []
  | (_,b) :: ds => par :: parents b.header ds

variable {n : Nat} {c : Config} {par p u d : Header} {t w z : Tree}
    {xs : Batch} {ms : List Mark} {b : Block} {batches rest : List Batch}
    {ds outs : List Output} {chain : Chain} {q : Nat}

theorem sequence (h : Child n c par t xs ms b) : b.header.seq.val = par.seq.val + 1 := by
  obtain ⟨_,_,_,_,_,_,_,res⟩ := h
  exact res.sequence

theorem reproduced (h : Child n c par t xs ms b) :
    History.Represents hash b.header b.state := by
  obtain ⟨_,_,_,_,_,_,_,res⟩ := h
  exact res.header

theorem canonical (h : Child n c par t xs ms b) : Mutation.canonical b.state.tree :=
  (reproduced h).ok

theorem anchored (h : Child n c par t xs ms b) :
    b.header.parent = SHAHalf.hash (Finality.preimage par) ∧ b.header.prior = par.time := by
  obtain ⟨_,_,_,_,_,_,_,res⟩ := h
  exact ⟨res.parentHash,res.prior⟩

theorem transaction (h : Child n c par t xs ms b) :
    BookTx.Certified ms b.tx ∧ b.header.txs = SHAMap.root (TxMap.txHash hash) b.tx := by
  obtain ⟨_,_,_,_,_,_,cert,res⟩ := h
  exact ⟨cert,res.txRoot⟩

theorem append (left : Path n c par t batches ds p w) (right : Path n c p w rest outs u z) :
    Path n c par t (batches ++ rest) (ds ++ outs) u z := by
  induction left with
  | nil => exact right
  | cons h _ ih => exact .cons h (ih right)

theorem split (tr : Path n c par t (batches ++ rest) ds p w) :
    ∃ front back a y, ds = front ++ back ∧ Path n c par t batches front a y ∧
      Path n c a y rest back p w := by
  induction batches generalizing par t ds with
  | nil => exact ⟨[],_,_,_,rfl,.nil ..,tr⟩
  | cons i is ih =>
    cases tr with
    | cons h tail =>
      obtain ⟨a,b,u,z,rfl,front,back⟩ := ih tail
      exact ⟨_::a,b,u,z,rfl,.cons h front,back⟩

theorem height (tr : Path n c par t batches ds p w) :
    batches.length = ds.length ∧ p.seq.val = par.seq.val + batches.length ∧
    par.seq.val + batches.length < 256^4 := by
  induction tr with
  | nil => exact ⟨rfl,rfl,Fin.isLt _⟩
  | cons h _ ih =>
    have := sequence h
    simp only [List.length_cons]
    omega

theorem final (start : Mutation.canonical t) (tr : Path n c par t batches ds p w) :
    Mutation.canonical w := by
  induction tr with
  | nil => exact start
  | cons h _ ih => exact ih (canonical h)

theorem rooted (start : par.state = SHAMap.root hash t) (tr : Path n c par t batches ds p w) :
    p.state = SHAMap.root hash w := by
  induction tr with
  | nil => exact start
  | cons h _ ih => exact ih (reproduced h).digest

theorem block (tr : Path n c par t batches ds p w) (mem : (ms,b) ∈ ds) :
    History.Represents hash b.header b.state ∧ BookTx.Certified ms b.tx ∧
      b.header.txs = SHAMap.root (TxMap.txHash hash) b.tx := by
  induction tr with
  | nil => simp at mem
  | cons h _ ih =>
    rcases List.mem_cons.mp mem with eq|later
    · cases eq; exact ⟨reproduced h,transaction h⟩
    exact ih later

theorem entry {i : Nat} {m : Mark} (tr : Path n c par t batches ds p w)
    (mem : (ms,b) ∈ ds) (hit : ms[i]? = some m) :
    BookTx.Entry ms b.tx b.header.txs i m := by
  obtain ⟨_,cert,eq⟩ := block tr mem
  exact BookTx.header cert eq hit

theorem linked_past (tr : Path n c par t batches ds p w) (older : List Header)
    (start : Finality.linked hash par older) :
    Finality.linked hash p ((parents par ds).reverse ++ older) := by
  induction tr generalizing older with
  | nil => exact start
  | cons h _ ih =>
    rw [parents,List.reverse_cons,List.append_assoc]
    exact ih _ ⟨(anchored h).1,sequence h,start⟩

theorem linked (tr : Path n c par t batches ds p w) :
    Finality.linked hash p (parents par ds).reverse := by
  simpa using linked_past tr [] trivial

theorem count (par : Header) (ds : List Output) : (parents par ds).length = ds.length := by
  induction ds generalizing par with
  | nil => rfl
  | cons d ds ih => simp [parents,ih]

/-- Bind equal-length segments ending at the same header, with collision
    freedom needed only on pairs of actual predecessor preimages. -/
theorem binding {y : Tree} {m : Nat} {cfg : Config}
    (left : Path n c par t batches ds p w) (right : Path m cfg d z rest outs p y)
    (len : ds.length = outs.length)
    (free : ∀ a ∈ parents par ds, ∀ b ∈ parents d outs,
      SHAHalf.hash (Finality.preimage a) = SHAHalf.hash (Finality.preimage b) →
      Finality.preimage a = Finality.preimage b) :
    parents par ds = parents d outs := by
  have eq := Finality.history_binding (Eq.refl p) (by simp [count,len])
    (linked left) (linked right)
    (fun a ha b hb => free a (by simpa using ha) b (by simpa using hb))
  exact List.reverse_inj.mp eq

theorem advance (spaces : Spaces) (win : Window chain par.seq.val t)
    (h : Child n c par t xs ms b) :
    Window (record chain par) b.header.seq.val b.state.tree := by
  obtain ⟨_,_,_,_,_,tr,_,res⟩ := h
  exact BookLinks.advance spaces win tr res

theorem preserve (spaces : Spaces) (win : Window chain par.seq.val t)
    (arc : Archive chain par.seq.val t) (h : Child n c par t xs ms b) :
    Archive (record chain par) b.header.seq.val b.state.tree := by
  obtain ⟨_,_,_,_,_,tr,_,res⟩ := h
  exact (BookLinks.preserve spaces win arc tr res).2.1

theorem windows (spaces : Spaces) (win : Window chain par.seq.val t)
    (tr : Path n c par t batches ds p w) :
    Window (extend chain par ds) p.seq.val w := by
  induction tr generalizing chain with
  | nil => exact win
  | cons h _ ih => exact ih (advance spaces win h)

theorem archive (spaces : Spaces) (win : Window chain par.seq.val t)
    (arc : Archive chain par.seq.val t) (tr : Path n c par t batches ds p w) :
    Archive (extend chain par ds) p.seq.val w := by
  induction tr generalizing chain with
  | nil => exact arc
  | cons h _ ih => exact ih (advance spaces win h) (preserve spaces win arc h)

theorem reload (spaces : Spaces) (win : Window chain par.seq.val t)
    (tr : Path n c par t batches ds p w) : Reload w p.seq.val :=
  PayWindow.reload spaces (windows spaces win tr)

theorem past (tr : Path n c par t batches ds p w) (earlier : q < par.seq.val) :
    extend chain par ds q = chain q := by
  induction tr generalizing chain with
  | nil => rfl
  | cons h _ ih =>
    have more := sequence h
    rw [extend,ih (by omega)]
    exact if_neg (Nat.ne_of_lt earlier)

theorem remembered (tr : Path n c par t batches ds p w) (seen : d ∈ parents par ds) :
    par.seq.val ≤ d.seq.val ∧ d.seq.val < p.seq.val ∧
    extend chain par ds d.seq.val = SHAHalf.hash (Finality.preimage d) := by
  induction tr generalizing chain with
  | nil => simp [parents] at seen
  | @cons par t xs ms b rest blocks p w h tail ih =>
    have step := sequence h
    rw [parents] at seen
    rcases List.mem_cons.mp seen with rfl|later
    · have high := (height tail).2.1
      refine ⟨Nat.le_refl _,by omega,?_⟩
      rw [extend,past tail (by omega)]
      exact if_pos rfl
    obtain ⟨lo,hi,found⟩ := ih (chain := record chain par) later
    exact ⟨by omega,hi,found⟩

theorem occurs (tr : Path n c par t batches ds p w) :
    (∃ d ∈ parents par ds, d.seq.val = q) ↔ par.seq.val ≤ q ∧ q < p.seq.val := by
  constructor
  · rintro ⟨d,seen,rfl⟩
    obtain ⟨lo,hi,_⟩ := remembered (chain := fun _ => par.parent) tr seen
    exact ⟨lo,hi⟩
  intro h
  induction tr with
  | nil => omega
  | @cons par t xs ms b rest blocks p w step _ ih =>
    by_cases now : par.seq.val = q
    · exact ⟨par,by simp [parents],now⟩
    have more := sequence step
    obtain ⟨d,seen,eq⟩ := ih (by omega)
    exact ⟨d,by simp [parents,seen],eq⟩

theorem digest (tr : Path n c par t batches ds p w) (seen : d ∈ parents par ds) :
    p.state = SHAMap.root hash w := by
  cases tr with
  | nil => simp [parents] at seen
  | cons h tail => exact rooted (reproduced h).digest tail

theorem recent (spaces : Spaces) (win : Window chain par.seq.val t)
    (tr : Path n c par t batches ds p w) (seen : d ∈ parents par ds)
    (near : p.seq.val - d.seq.val ≤ 256) :
    ∃ row, openRow p.state w (recentKey hash) = some row ∧
      row.last + 1 = p.seq.val ∧
      Ancestry.hashAt row.hashes (p.seq.val-d.seq.val-1) =
        some (SHAHalf.hash (Finality.preimage d)) := by
  obtain ⟨lo,hi,found⟩ := remembered (chain := chain) tr seen
  have pos := Nat.lt_of_lt_of_le win.positive lo
  rw [← found]
  exact PayArchive.recent_proof (windows spaces win tr) (digest tr seen) pos hi near

theorem sampled (spaces : Spaces) (win : Window chain par.seq.val t)
    (arc : Archive chain par.seq.val t) (tr : Path n c par t batches ds p w)
    (seen : d ∈ parents par ds) (due : d.seq.val%256 = 0) :
    ∃ row, openRow p.state w (historyKey hash d.seq.val) = some row ∧
      Latest p.seq.val d.seq.val row.last ∧
      Ancestry.hashAt row.hashes ((row.last-d.seq.val)/256) =
        some (SHAHalf.hash (Finality.preimage d)) := by
  obtain ⟨lo,hi,found⟩ := remembered (chain := chain) tr seen
  have pos := Nat.lt_of_lt_of_le win.positive lo
  rw [← found]
  exact PayArchive.history_proof (archive spaces win arc tr) (digest tr seen)
    ⟨pos,d.seq.isLt,due⟩ hi

/-- An empty payment batch consumes a height, including on a sample
    boundary. No assumption on availability of any payment is needed. -/
theorem empty_child (n : Nat) (c : Config) (clock : Seal.Timing)
    (width : par.seq.val + 1 < 256^4) (canon : Mutation.canonical t)
    (ok : Reload t par.seq.val) :
    ∃ b, Child n c par t [] [] b ∧ b.header.drops = par.drops ∧ b.header.time = clock.close ∧
      ∀ k, RootView.read b.state.tree k = RootView.read t k := by
  obtain ⟨old,hist,hit⟩ := ok
  have loaded := HistoryPayment.load_iff.mp hit
  obtain ⟨tx,done⟩ := (BookTx.exists_iff []).mpr (by simp [BookTx.ids,BookTx.receipts])
  have cert := (BookTx.build_iff (ms := []) (by simp [BookTx.Valid])).mp done
  obtain ⟨b,_,res⟩ := BookClose.total width canon loaded clock tx par.drops
  cases res.tx
  exact ⟨b,⟨clock,old,hist,Book.start par t,loaded,.nil _,cert,res⟩,res.amount,
    res.clockTime,res.accounts⟩

theorem empty_path (n : Nat) (c : Config) (clock : Seal.Timing) (steps : Nat)
    (spaces : Spaces) (win : Window chain par.seq.val t) (canon : Mutation.canonical t)
    (width : par.seq.val + steps < 256^4) :
    ∃ ds p w, Path n c par t (List.replicate steps []) ds p w ∧ p.drops = par.drops ∧
      ∀ k, RootView.read w k = RootView.read t k := by
  induction steps generalizing par t chain with
  | zero => exact ⟨[],par,t,.nil ..,rfl,fun _ => rfl⟩
  | succ steps ih =>
    obtain ⟨b,h,amount,_,rows⟩ := empty_child n c clock
      (par := par) (by omega) canon (PayWindow.reload spaces win)
    obtain ⟨ds,p,w,tr,eq,read⟩ := ih (advance spaces win h) (canonical h)
      (par := b.header) (by rw [sequence h]; omega)
    rw [List.replicate_succ]
    exact ⟨(_,b)::ds,p,w,.cons h tr,eq.trans amount,fun k => (read k).trans (rows k)⟩

theorem empty_iff (n : Nat) (c : Config) (steps : Nat)
    (spaces : Spaces) (win : Window chain par.seq.val t) (canon : Mutation.canonical t) :
    (∃ ds p w, Path n c par t (List.replicate steps []) ds p w) ↔
      par.seq.val + steps < 256^4 := by
  constructor
  · rintro ⟨_,_,_,tr⟩
    simpa using (height tr).2.2
  intro width
  obtain ⟨ds,p,w,tr,_⟩ := empty_path n c RootExample.timing steps spaces win canon width
  exact ⟨ds,p,w,tr⟩

end XRPL.BookChain
