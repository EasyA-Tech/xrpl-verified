import RootBuilder
import SkipEntry

/-! Compose release-style ledger-history edits with stored payment replay.
    The caller supplies previous LedgerHashes rows. Their full canonical
    bytes or absence are checked against the initial tree. -/
namespace XRPL.SkipClose
open SHAMap SkipEntry Settlement
open SHAHalf (hash accountKey)

def plan (h : Hash) (p : Finality.Header) (old hist : Option Row) :=
  edits h (p.seq.val+1) (h (Finality.preimage p)) old hist

def apply (t : Tree) : List Mutation.Edit → Option Tree
  | [] => some t
  | .insert k x :: es => (TreeInsert.insert t k x).bind (fun u => apply u es)
  | .update k x :: es => (TreeUpdate.update t k x).bind (fun u => apply u es)
  | .erase _ :: _ => none

def present (t : Tree) (h : Hash) (prev : Nat) (old hist : Option Row) : Bool :=
  TreeUpdate.get t (recentKey h) == old.map SkipEntry.encode &&
  (prev % 256 != 0 ||
    (TreeUpdate.get t (historyKey h prev) == hist.map SkipEntry.encode &&
      !TreeUpdate.sameKey (historyKey h prev) (recentKey h)))

def build (p : Finality.Header) (clock : Seal.Timing) (t : Tree) (rs : List Receipt)
    (code : Receipt → Nat) (old hist : Option Row) : Option (List Record.Mark × Seal.Block) := do
  if !present t hash p.seq.val old hist then none else
  let (ms,v) ← RootMachine.execute accountKey hash (p.seq.val+1) code t rs
  let tx ← TreeInsert.build hash (Record.labels ms) rs
  let w ← apply v (plan hash p old hist)
  let b ← RootBuilder.child p clock w tx ((p.drops.val : Int) - (rs.map fee).sum)
  some (ms,b)

variable {p : Finality.Header} {t v : Tree} {old hist : Option Row}
    {e : Pipeline.Policy} {s u : Pipeline.State} {rs : List Receipt}
    {items : List Closure.Item} {ms : List Record.Mark} {b : Seal.Block}
    {clock : Seal.Timing} {h : Hash}

theorem present_iff (t : Tree) (h : Hash) (prev : Nat) (old hist : Option Row) :
    present t h prev old hist = true ↔
    lookup (recentKey h) 0 t = old.map SkipEntry.encode ∧
    (prev % 256 = 0 → lookup (historyKey h prev) 0 t = hist.map SkipEntry.encode ∧
      historyKey h prev ≠ recentKey h) := by
  by_cases yes : prev % 256 = 0 <;>
    simp [present,TreeUpdate.get_eq,yes,← Bool.not_eq_true,TreeUpdate.sameKey_iff]

theorem ready_plan (initial : present t h p.seq.val old hist = true) :
    Mutation.ready t (plan h p old hist) := by
  obtain ⟨rr,hh⟩ := (present_iff ..).mp initial
  exact SkipEntry.ready _ _ _ _ _ _ rr hh

theorem apply_write (x : Tree) (k : Key) (prev : Option Row) (next : Row)
    (es : List Mutation.Edit) :
    apply x (write k prev next :: es) =
      (Mutation.applyEdit x (write k prev next)).bind (fun y => apply y es) := by
  cases prev <;> simp only [write,apply,TreeUpdate.update_apply,TreeInsert.insert_eq]

theorem apply_eq (h : Hash) (p : Finality.Header) (old hist : Option Row) (v : Tree) :
    apply v (plan h p old hist) = Mutation.commit v (plan h p old hist) := by
  by_cases yes : p.seq.val % 256 = 0 <;>
    simp [plan,edits,yes,apply_write,Mutation.commit,apply]

theorem disjoint (recent : ∀ a, recentKey h ≠ e.key a)
    (page : p.seq.val % 256 = 0 → ∀ a, historyKey h p.seq.val ≠ e.key a) :
    Seal.separate e (plan h p old hist) := by
  by_cases yes : p.seq.val % 256 = 0
  · intro x hx a
    simp [plan,edits,yes] at hx
    rcases hx with rfl|rfl <;> rw [write_key]
    · exact page yes a
    exact recent a
  intro x hx a
  simp [plan,edits,yes] at hx
  subst x
  rw [write_key]
  exact recent a

theorem rebuild (cl : RootSeal.Closed e hash p clock s t items rs u
    (plan hash p old hist) ms b)
    (real : e.key = accountKey) (initial : present t hash p.seq.val old hist = true)
    (code : Receipt → Nat) (same : ∀ z ∈ ms, code z.receipt = z.code) :
    build p clock t rs code old hist = some (ms,b) := by
  obtain ⟨f,v,tr,done⟩ := cl.stored
  have codes : ∀ r ∈ rs, code r = f r := by
    intro r hr
    rw [← cl.receipts] at hr
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    exact (same z hz).trans (tr.generated _ hz).1
  simp only [build,initial,Bool.not_true,Bool.false_eq_true,if_false]
  rw [← real,RootBuilder.execute_codes codes,← cl.sequence,RootMachine.execute_eq,tr.run,
    Option.bind_eq_bind,Option.some_bind]
  simp only [TreeInsert.build_eq,cl.transactions.done,apply_eq,done,Option.bind_eq_bind,
    Option.some_bind,RootBuilder.child_eq cl]

theorem close (codec : Pipeline.CodecOK e) (real : e.key = accountKey)
    (start : History.Represents hash p ⟨t,s.supply⟩)
    (width : p.seq.val+1 < 256^4)
    (m : RootView.Mirror e hash (p.seq.val+1) rs s t)
    (hr : Closure.run e s (RootSeal.schedule items) = some (rs,u))
    (maxCount : rs.length ≤ 2^32) (ids : TxMap.IDs hash rs)
    (initial : present t hash p.seq.val old hist = true)
    (apart : Seal.separate e (plan hash p old hist)) (timing : Seal.Timing) :
    ∃ marks block, RootSeal.Closed e hash p timing s t items rs u (plan hash p old hist) marks block ∧
      build p timing t rs (Record.result marks) old hist = some (marks,block) := by
  obtain ⟨marks,block,cl⟩ := RootSeal.construct codec start width m hr maxCount ids
    (ready_plan initial) apart timing
  refine ⟨marks,block,cl,rebuild cl real initial _ ?_⟩
  have nd := cl.checked.distinct
  rw [← cl.receipts] at nd
  intro z hz
  rw [Record.result,Record.found nd hz]

theorem inclusion (cl : RootSeal.Closed e h p clock s t items rs u (plan h p old hist) ms b)
    (initial : present t h p.seq.val old hist = true) {x : Mutation.Edit} (mem : x ∈ plan h p old hist) :
    lookup x.key 0 b.state.tree = x.value ∧
    verifyProofPath h x.key b.header.state (AccountJournal.proofFor h b.state.tree x.key) = x.value := by
  obtain ⟨_,v,tr,done⟩ := cl.stored
  have nd := (ready_plan (p := p) initial).1
  have value := Mutation.committed_value tr.post.storedOk.1 nd done mem
  exact ⟨value,by rw [cl.header.digest,AccountJournal.proofFor,complete,value]⟩

theorem sound {chain : Nat → Digest}
    (cl : RootSeal.Closed e h p clock s t items rs u (plan h p old hist) ms b)
    (initial : present t h p.seq.val old hist = true)
    (parent : chain p.seq.val = h (Finality.preimage p))
    (bound : (prior old).length ≤ 256)
    (page : p.seq.val % 256 = 0 → Before chain p.seq.val hist)
    {x : Mutation.Edit} (mem : x ∈ plan h p old hist) :
    ∃ r : Row, Valid r ∧ r.last = p.seq.val ∧
      Ancestry.hashAt r.hashes 0 = some b.header.parent ∧ (SkipEntry.encode r).length ≤ 8210 ∧
      verifyProofPath h x.key b.header.state (AccountJournal.proofFor h b.state.tree x.key) =
        some (SkipEntry.encode r) := by
  have width : p.seq.val + 1 < 2^32 := by rw [← cl.sequence]; exact b.header.seq.isLt
  have inc := (inclusion cl initial mem).2
  rw [plan,← parent] at mem
  obtain ⟨r,valid,last,newest,eq,size⟩ := sound_edits h width bound page x mem
  exact ⟨r,valid,last,by rw [cl.parentHash,← parent]; exact newest,size,inc.trans eq⟩

theorem recent_proof {chain : Nat → Digest} {target : Nat}
    (cl : RootSeal.Closed e h p clock s t items rs u (plan h p old hist) ms b)
    (initial : present t h p.seq.val old hist = true)
    (parent : chain p.seq.val = h (Finality.preimage p))
    (aligned : prior old = Ancestry.recent chain (p.seq.val-1))
    (pos : 0 < target) (early : target < b.header.seq.val)
    (near : b.header.seq.val - target ≤ 256) :
    ∃ r : Row, r.hashes = Ancestry.recent chain p.seq.val ∧
      Ancestry.hashAt r.hashes (b.header.seq.val - target - 1) = some (chain target) ∧
      verifyProofPath h (recentKey h) b.header.state (AccountJournal.proofFor h b.state.tree (recentKey h)) =
        some (SkipEntry.encode r) := by
  rw [cl.sequence] at early near ⊢
  let row := recent p.seq.val (chain p.seq.val) old
  have mem : write (recentKey h) old row ∈ plan h p old hist := by
    by_cases test : p.seq.val % 256 = 0 <;> simp [plan,edits,test,row,parent]
  have proof := (inclusion cl initial mem).2
  rw [write_key,write_value] at proof
  exact ⟨row,recent_model chain (by omega) aligned,recent_at chain aligned pos early near,proof⟩

end XRPL.SkipClose
