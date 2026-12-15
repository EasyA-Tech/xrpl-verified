import Ordered

/- Measure the candidate metadata, select each decision against the state
   left by the preceding attempt and derive the actual labels used at seal. -/
namespace XRPL.Record
open SHAMap Pipeline AccountJournal Settlement Routing Closure TxMap Seal
open scoped Classical
noncomputable section

structure Candidate where
  bytes : List Nat
  facts : Flags
  original : Blob
  retry : Blob

def observations (x : Candidate) :=
  Metadata.measure {x.facts with hasMeta := true} x.original x.retry

def item (x : Candidate) : Item := ⟨x.bytes,observations x⟩

structure Mark where
  receipt : Receipt
  code : Nat
  body : Blob

def mark (x : Candidate) (l : Local) (r : Receipt) : Mark :=
  ⟨r,(contractCode l (observations x)).toNat,Metadata.selectedNodes x.original x.retry⟩

def Good (x : Mark) : Prop :=
  Indexed.Allowed x.receipt x.code ∧ x.body.length ≤ 918733

variable {e : Policy} {s t u : State} {r : Receipt} {rs : List Receipt}
  {x : Candidate} {xs : List Candidate} {p : PaymentPacket.Packet} {a b : Account}
  {ms : List Mark}

theorem label (l : Local) (f : Flags) (p : PaymentPacket.Packet) (a : Account)
    (got : predicted p a (select l f) = some r) :
    Indexed.Allowed r (contractCode l f).toNat ∧ fits l f = true := by
  rw [← (contract l f).1,← (contract l f).2.1]
  cases choice : select l f <;> rw [choice] at got
  · obtain rfl := Option.some.inj got
    exact ⟨rfl,rfl⟩
  · have persist := (paths l f).2.1.mp choice
    obtain rfl := Option.some.inj got
    cases l <;> simp [persistent,Indexed.Allowed,Local.code,Decision.code,
      Decision.applied,Decision.kind] at persist ⊢
  · obtain rfl := Option.some.inj got
    exact ⟨Or.inr (Or.inr (Or.inr rfl)),rfl⟩
  · obtain rfl := Option.some.inj got
    exact ⟨Or.inr (Or.inr (Or.inl rfl)),rfl⟩
  · contradiction

theorem marked (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (inputs : Inputs e s x.bytes p a b)
    (got : attempt e s (routed x.bytes (select (localResult e s p a b) (observations x)) s) =
      some (r,t)) : Good (mark x (localResult e s p a b) r) := by
  have sel := outcome codec ok inputs (observations x) s
  dsimp only at sel
  rw [got] at sel
  obtain ⟨kind,size⟩ := label _ _ _ _ (show predicted p a
    (select (localResult e s p a b) (observations x)) = some r from sel.symm)
  exact ⟨kind,Metadata.selected_fits _ _ _ _ size⟩

inductive Log (e : Policy) : State → List Candidate → List Mark → State → Prop where
  | nil (s) : Log e s [] [] s
  | skip {s x xs ms t code n} :
      dispatch e s x.bytes (observations x) = some (.exclude code n) →
      Log e s xs ms t → Log e s (x::xs) ms t
  | keep {s x xs ms t u p a b r} :
      Inputs e s x.bytes p a b →
      attempt e s (routed x.bytes (select (localResult e s p a b) (observations x)) s) =
        some (r,t) →
      Log e t xs ms u →
      Log e s (x::xs) (mark x (localResult e s p a b) r :: ms) u

theorem supported (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (hr : run e s (xs.map item) = some (rs,u)) :
    ∃ ms, Log e s xs ms u ∧ ms.map Mark.receipt = rs := by
  induction xs generalizing s rs with
  | nil =>
    have eq : ([],s) = (rs,u) := Option.some.inj hr
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨[],.nil _,rfl⟩
  | cons x xs ih =>
    rw [List.map_cons] at hr
    cases hd : dispatch e s (item x).bytes (item x).observations with
    | none => rw [outside hd] at hr; contradiction
    | some d =>
      by_cases yes : d.applied = true
      · obtain ⟨r,t,h,commit⟩ := (applied_iff codec ok hd).mp yes
        rw [included hd h] at hr
        obtain ⟨⟨qs,v⟩,runTail,eq⟩ := Option.map_eq_some.mp hr
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        obtain ⟨ms,log,rfl⟩ := ih (Settlement.canonical codec ok commit) runTail
        obtain ⟨p,a,b,inputs,rfl⟩ := (dispatch_iff ..).mp hd
        exact ⟨_,.keep inputs h log,rfl⟩
      · cases d <;> try exact (yes rfl).elim
        rw [excluded hd] at hr
        obtain ⟨ms,log,eq⟩ := ih ok hr
        exact ⟨ms,.skip hd log,eq⟩

theorem valid_marks (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (log : Log e s xs ms u) : ∀ z ∈ ms, Good z := by
  induction log with
  | nil => simp
  | skip _ _ ih => exact ih ok
  | keep inputs applied _ ih =>
    have one := marked codec ok inputs applied
    have step := commit_of_attempt (x := routed _ _ _) applied
    have rest := ih (Settlement.canonical codec ok step)
    intro z hz
    rcases List.mem_cons.mp hz with rfl|tail
    · exact one
    exact rest _ tail

theorem replay (log : Log e s xs ms u) :
    run e s (xs.map item) = some (ms.map Mark.receipt,u) := by
  induction log with
  | nil => rfl
  | @skip s x xs ms t code n hd _ ih =>
    rw [List.map_cons,excluded (x := item x) hd]
    exact ih
  | @keep s x xs ms t u p a b r inputs applied _ ih =>
    have dec : dispatch e s (item x).bytes (item x).observations =
        some (select (localResult e s p a b) (observations x)) :=
      (dispatch_iff ..).mpr ⟨p,a,b,inputs,rfl⟩
    rw [List.map_cons,included dec applied,ih]
    rfl

/-- Index actual choices by their signed wire bytes, ignoring the
    fee-only receipt's derived fee when locating the record. -/
def find (r : Receipt) : List Mark → Mark
  | [] => ⟨r,0,[]⟩
  | z::zs => if wire z.receipt = wire r then z else find r zs

def result (ms : List Mark) (r : Receipt) : Nat := (find r ms).code
def nodes (ms : List Mark) (r : Receipt) : Blob := (find r ms).body
def labels (ms : List Mark) :=
  Indexed.metadata (ms.map Mark.receipt) (result ms) (nodes ms)

theorem found {z : Mark} (nd : ((ms.map Mark.receipt).map wire).Nodup) (hz : z ∈ ms) :
    find z.receipt ms = z := by
  induction ms with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hz with rfl|tail
    · simp [find]
    have ne : wire y.receipt ≠ wire z.receipt := by
      intro eq
      apply fresh
      rw [eq]
      exact List.mem_map_of_mem (List.mem_map_of_mem tail)
    rw [find,if_neg ne,ih rest tail]

theorem inputs (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (log : Log e s xs ms u) (count : ms.length ≤ 2^32) :
    Indexed.Inputs (ms.map Mark.receipt) (result ms) (nodes ms) := by
  have good := valid_marks codec ok log
  have nd := (checked codec ok (replay log)).distinct
  refine ⟨by simpa,?_,?_⟩
  · intro r mem
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
    rw [result,found nd hz]
    exact (good z hz).1
  · intro r mem
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
    rw [nodes,found nd hz]
    exact (good z hz).2

theorem index_exact (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (log : Log e s xs ms u) (count : ms.length ≤ 2^32)
    {i : Nat} {z : Mark} (hit : ms[i]? = some z) :
    Metadata.decode (labels ms z.receipt) = some (i,z.code,z.body) ∧
    (labels ms z.receipt).length ≤ 918744 := by
  have nd := (checked codec ok (replay log)).distinct
  have mem := List.mem_of_getElem? hit
  have eq : (ms.map Mark.receipt)[i]? = some z.receipt := by rw [List.getElem?_map,hit]; rfl
  obtain ⟨_,_,size,_,decode⟩ := Indexed.indexed_entry (Indexed.distinct_packets nd)
    (inputs codec ok log count) eq
  change Metadata.decode (labels ms z.receipt) = some (i,result ms z.receipt,nodes ms z.receipt) at decode
  rw [result,nodes,found nd mem] at decode
  exact ⟨decode,size⟩

theorem seal_output {h : Hash} {parent : Finality.Header} {edits : List Mutation.Edit}
    (codec : CodecOK e) (start : History.Represents h parent s)
    (next : parent.seq.val+1 < 256^4) (clock : Timing)
    (hr : run e s (xs.map item) = some (rs,u))
    (count : rs.length ≤ 2^32) (ids : IDs h rs)
    (ready : Mutation.ready u.tree edits) (apart : separate e edits) :
    ∃ ms block, Log e s xs ms u ∧ ms.map Mark.receipt = rs ∧
      Ordered.Faithful (labels ms) rs ∧
      Sealed e h (labels ms) parent clock s (xs.map item) rs u edits block ∧
      ∀ (i : Nat) z, ms[i]? = some z →
        Metadata.decode (labels ms z.receipt) = some (i,z.code,z.body) ∧
        verifyProofPath (txHash h) (txID h z.receipt) block.header.txs
          (proofFor (txHash h) block.tx (txID h z.receipt)) =
          some (payload (labels ms) z.receipt) := by
  obtain ⟨ms,log,rfl⟩ := supported codec start.ok hr
  have len : ms.length ≤ 2^32 := by simpa using count
  have data := inputs codec start.ok log len
  have checkedRun := checked codec start.ok hr
  have faithful := Ordered.justified checkedRun.distinct data
  have fit := (Indexed.chain_metadata codec start.ok checkedRun.chain data).2
  obtain ⟨block,done⟩ := construct codec start next hr fit ids ready apart clock
  refine ⟨ms,block,log,rfl,faithful,done,?_⟩
  intro i z hit
  exact ⟨(index_exact codec start.ok log len hit).1,
    (commitments codec done).1 _ (List.mem_map_of_mem (List.mem_of_getElem? hit))⟩

end
end XRPL.Record

