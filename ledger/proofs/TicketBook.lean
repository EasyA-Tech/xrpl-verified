import KeyManagement
import Accounting

/-! Owned Ticket rows and their optional reservation in one account's history. -/
namespace XRPL.TicketBook
open Authorization (Proxy Counter)
open AccountCreation (Account)
open SHAMap (Blob Digest)

abbrev Page := Fin (2^64)

structure Proposal where
  owner : Nat
  page : Page
  sponsor : Option Nat
  batch : Bool
  payload : Blob

/-- A join on (owner, number). The optional proposal is a distinct ledger entry. -/
structure Row where
  owner : Nat
  number : Nat
  page : Page
  sponsor : Option Nat := none
  proposal : Option Proposal := none

structure State where
  source : Account
  others : Nat → Option Account := fun _ => none
  count : Option Nat := none
  rows : List Row := []
  prior : Option Digest := none

def owner (s : State) := s.source.row.address

def ids (s : State) := s.rows.map Row.number

def project (s : State) : Counter := ⟨s.source.row.sequence, fun k => (ids s).contains k⟩

def field (n : Nat) : Option Nat := if n = 0 then none else some n

structure Coherent (s : State) : Prop where
  unique : (ids s).Nodup
  ordered : Authorization.WellFormed (project s)
  owned : ∀ r ∈ s.rows, r.owner = owner s
  counted : s.count = field s.rows.length
  cap : s.rows.length ≤ 250

def find (s : State) (k : Nat) := s.rows.find? fun r => r.number == k

def reserved (s : State) (k : Nat) := (find s k).bind Row.proposal

def matchesPayload (s : State) (k : Nat) (payload : Blob) : Bool :=
  (reserved s k).all fun link => link.payload == payload

structure Tx where
  seq : Nat
  ticket : Option Nat
  payload : Blob
  txid : Digest
  fee : Int

def proxy (x : Tx) := Authorization.decode x.seq x.ticket

def allowed (s : State) (cosign : Bool) (x : Tx) : Bool :=
  !cosign || matchesPayload s (x.ticket.getD 0) x.payload

def check (s : State) (cosign : Bool) (x : Tx) :=
  CommonStages.checkSeqProxy (some (project s).next) x.seq x.ticket
    (find s (x.ticket.getD 0)).isSome cosign (matchesPayload s (x.ticket.getD 0) x.payload)

theorem lookup_iff (s : State) (k : Nat) :
    (find s k).isSome = true ↔ (project s).live k = true := by
  simp [find,List.find?_isSome,List.any_eq_true,project,ids]

theorem check_iff (s : State) (cosign : Bool) (x : Tx) :
    check s cosign x = .success ↔
      Authorization.check (project s) (allowed s cosign x) x.seq x.ticket = true := by
  rw [Authorization.check_iff]
  cases h : x.ticket with
  | none =>
    simp [check,h,CommonStages.checkSeqProxy,CommonStages.ite_eq_iff]
    omega
  | some k =>
    cases cosign <;> simp [check,h,CommonStages.ticket_success,lookup_iff,allowed]

theorem reserved_mismatch {s : State} {x : Tx} {k : Nat} {q : Proposal}
    (num : x.ticket = some k) (z : x.seq = 0) (past : k < (project s).next)
    (found : reserved s k = some q) (bad : q.payload ≠ x.payload) :
    check s true x = .ticketReserved := by
  have ex : (find s k).isSome = true := by
    unfold reserved at found
    cases h : find s k <;> simp [h] at found ⊢
  have miss : (q.payload == x.payload) = false := by simpa using bad
  simp [check,num,z,ex,matchesPayload,found,miss,CommonStages.reserved_ticket past]

def taken : Proxy → Nat
  | .seq _ => 0
  | .ticket _ => 1

def kept (s : State) : Proxy → List Row
  | .seq _ => s.rows
  | .ticket k => s.rows.filter fun r => r.number != k

def afterSpend (s : State) : Proxy → Option Nat
  | .seq _ => s.count
  | .ticket _ => s.count.bind fun n => if n = 1 then none else some ((n + 2^32 - 1) % 2^32)

def afterIssue (s : State) (p : Proxy) (n : Nat) : Option Nat :=
  if n = 0 then afterSpend s p else some (((afterSpend s p).getD 0 + n) % 2^32)

def first (s : State) (p : Proxy) := Authorization.first (project s) p % 2^32

abbrev Pages := Nat → Option Page

def newRow (s : State) (p : Proxy) (pages : Pages) (i : Nat) : Row :=
  ⟨owner s, (first s p + i) % 2^32, (pages i).getD 0, none, none⟩

def issue (s : State) (p : Proxy) (n : Nat) (pages : Pages) :=
  (List.range n).map (newRow s p pages)

def linked (s : State) (cosign : Bool) : Proxy → Option Proposal
  | .seq _ => none
  | .ticket k => if cosign then reserved s k else none

def rootAt (s : State) (id : Nat) := if id = owner s then some s.source else s.others id

structure Removals where
  ticket : Row → Bool
  proposal : Nat → Proposal → Bool

def delProposal (s : State) (d : Removals) (k : Nat) : Option Proposal → Int
  | none => 0
  | some q => if !d.proposal k q then -195 else if (rootAt s q.owner).isNone then -195 else 0

def consumeCode (s : State) (cosign : Bool) (d : Removals) : Proxy → Int
  | .seq _ => 0
  | .ticket k =>
    match find s k with
    | none => -195
    | some r => if !d.ticket r then -195 else if s.count.isNone then -195
      else delProposal s d k (linked s cosign (.ticket k))

/-- Resolved sponsor ids refer to existing sponsor accounts. -/
def release (a : Account) (id who : Nat) (byID : Option Nat) (n : Nat) : Account :=
  let delta := -(n : Int)
  let b := if id = who then KeyManagement.adjust a byID.isSome delta else a
  if byID = some id then {b with sponsoringOwners := KeyManagement.move b.sponsoringOwners delta}
  else b

def freed (s : State) (cosign : Bool) (id : Nat) (a : Account) : Proxy → Account
  | .seq _ => a
  | .ticket k =>
    let b := release a id (owner s) ((find s k).bind Row.sponsor) 1
    match linked s cosign (.ticket k) with
    | none => b
    | some q => release b id q.owner q.sponsor (if q.batch then 10 else 5)

def available (s : State) (cosign : Bool) (p : Proxy) :=
  freed s cosign (owner s) s.source p

/-- Normalized final projection. Count zero is the reset path. -/
def post (s : State) (cosign : Bool) (x : Tx) (n : Nat) (pages : Pages) (fee : Int) : State :=
  let p := proxy x
  let a := available s cosign p
  let r := s.source.row
  {source := {a with row :=
    {r with
      sequence := (first s p + n) % 2^32
      balance := r.balance - fee
      owners := if n = 0 then a.row.owners else KeyManagement.move a.row.owners n}}
   others := fun id => (s.others id).map fun b => freed s cosign id b p
   count := afterIssue s p n
   rows := kept s p ++ issue s p n pages
   prior := if n = 0 then s.prior else s.prior.map fun _ => x.txid}


variable {s : State} {x : Tx} {p : Proxy} {c : Bool} {pages : Pages} {n : Nat} {fee : Int}

theorem keep_ids (s : State) (k : Nat) :
    (kept s (.ticket k)).map Row.number = (ids s).filter fun m => m != k := by
  rw [ids,List.filter_map]
  rfl

theorem keep_live (s : State) (p : Proxy) (k : Nat) :
    k ∈ (kept s p).map Row.number ↔ Authorization.retained (project s) p k = true := by
  cases p with
  | seq m => simp [kept,Authorization.retained,project,ids]
  | ticket m => simp [keep_ids,Authorization.retained,project]

theorem projection (s : State) (c : Bool) (x : Tx) (n : Nat) (pages : Pages) (fee : Int) :
    project (post s c x n pages fee) = Authorization.advance32 (project s) (proxy x) n := by
  unfold project
  simp only [post,Authorization.advance32,Authorization.Counter.mk.injEq]
  refine ⟨rfl,?_⟩
  funext k
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  change (k ∈ (kept s (proxy x) ++ issue s (proxy x) n pages).map Row.number) ↔ _
  rw [List.map_append,List.mem_append,keep_live]
  simp only [issue,List.map_map,List.mem_map,
    Function.comp_apply,newRow,Bool.or_eq_true,List.any_eq_true,beq_iff_eq]
  exact or_congr Iff.rfl (exists_congr fun _ => and_congr Iff.rfl eq_comm)

theorem remove_one (l : List Nat) (k : Nat) (nd : l.Nodup) (mem : k ∈ l) :
    (l.filter fun i => i != k).length + 1 = l.length := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨na,tail⟩ := List.nodup_cons.mp nd
    by_cases h : a = k
    · subst a
      have eq : (l.filter fun i => i != k) = l :=
        List.filter_eq_self.mpr fun i hi => bne_iff_ne.mpr fun e => na (e ▸ hi)
      simp [eq]
    · have t := ih tail ((List.mem_cons.mp mem).resolve_left (Ne.symm h))
      simp [h,t]

theorem keep_length (hs : Coherent s) (ok : Authorization.eligible (project s) c p = true) :
    (kept s p).length + taken p = s.rows.length := by
  cases p with
  | seq k => rfl
  | ticket k =>
    have h : k ∈ ids s := by simp [Authorization.eligible,project] at ok; exact ok.1.2
    have eq := remove_one _ k hs.unique h
    rw [← keep_ids,List.length_map,ids,List.length_map] at eq
    exact eq

theorem after_spend (hs : Coherent s) (ok : Authorization.eligible (project s) c p = true) :
    afterSpend s p = field (kept s p).length := by
  have cap := hs.cap
  have len := keep_length hs ok
  cases p with
  | seq k => exact hs.counted
  | ticket k =>
    rw [taken] at len
    simp only [afterSpend,hs.counted,field,if_neg (show s.rows.length ≠ 0 by omega),
      Option.some_bind]
    have modEq : (s.rows.length + 2^32 - 1) % 2^32 = (kept s (.ticket k)).length := by omega
    rw [modEq]
    simp only [show s.rows.length = 1 ↔ (kept s (.ticket k)).length = 0 by omega]

theorem after_issue (hs : Coherent s) (ok : Authorization.eligible (project s) c p = true)
    (bound : n ≤ 250) (pages : Pages) :
    afterIssue s p n = field (kept s p ++ issue s p n pages).length := by
  have len := keep_length hs ok
  have cap := hs.cap
  rw [afterIssue,after_spend hs ok,List.length_append,issue,List.length_map,List.length_range]
  by_cases z : n = 0
  · simp [z]
  have m : (field (kept s p).length).getD 0 = (kept s p).length := by
    unfold field
    split <;> simp_all
  rw [if_neg z,m,field,if_neg (by omega),Nat.mod_eq_of_lt (by omega)]



theorem length_eq (hs : Coherent s)
    (ok : Authorization.eligible (project s) c (proxy x) = true)
    (cosign : Bool) (n : Nat) (pages : Pages) (fee : Int) :
    (post s cosign x n pages fee).rows.length = s.rows.length + n - taken (proxy x) := by
  have len := keep_length hs ok
  simp only [post,List.length_append,issue,List.length_map,List.length_range]
  omega

theorem fresh (s : State) (pages : Pages) (fit : Authorization.Fits (project s) p n)
    {i : Nat} (hi : i ∈ List.range n) :
    (newRow s p pages i).number = Authorization.first (project s) p + i := by
  rw [List.mem_range] at hi
  unfold Authorization.Fits at fit
  simp only [newRow,first,Nat.mod_eq_of_lt (show Authorization.first (project s) p < 2^32 by omega),
    Nat.mod_eq_of_lt (show Authorization.first (project s) p + i < 2^32 by omega)]

theorem keep_subset (s : State) (p : Proxy) : (kept s p).Sublist s.rows := by
  cases p with
  | seq _ => exact List.Sublist.refl _
  | ticket _ => exact List.filter_sublist

theorem unique (hs : Coherent s) (ok : Authorization.eligible (project s) c p = true)
    (fit : Authorization.Fits (project s) p n) (pages : Pages) :
    ((kept s p ++ issue s p n pages).map Row.number).Nodup := by
  rw [List.map_append,List.Nodup,List.pairwise_append]
  refine ⟨hs.unique.sublist ((keep_subset s p).map _),?_,?_⟩
  · rw [issue,List.map_map,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_range (n := n))
    intro i j hi hj ne
    simp only [Function.comp_apply,fresh s pages fit hi,fresh s pages fit hj]
    omega
  · intro k hk m hm
    have hold : k ∈ ids s := ((keep_subset s p).map Row.number).subset hk
    have lt := hs.ordered k (List.contains_iff_mem.mpr hold)
    have firstGe := (Authorization.first_mono ok).1
    rw [issue,List.map_map] at hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    simp only [Function.comp_apply,fresh s pages fit hi]
    omega

theorem coherent (hs : Coherent s) (ok : check s c x = .success)
    (fit : Authorization.Fits (project s) (proxy x) n)
    (cap : s.rows.length + n - taken (proxy x) ≤ 250)
    (pages : Pages) (fee : Int) : Coherent (post s c x n pages fee) := by
  have pass := Authorization.check_eligible ((check_iff ..).mp ok)
  have len := keep_length hs pass
  change (kept s (proxy x)).length + taken (proxy x) = _ at len
  refine ⟨unique hs pass fit pages,?_,?_,after_issue hs pass (by omega) pages,?_⟩
  · rw [projection]
    exact Authorization.wellFormed_after hs.ordered pass fit
  · intro r hr
    rcases List.mem_append.mp hr with retained | added
    · exact hs.owned r ((keep_subset s (proxy x)).subset retained)
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp added
    rfl
  · rw [length_eq hs pass]
    exact cap

theorem issue_spec (s : State) (p : Proxy) (n : Nat) (pages : Pages) (r : Row) :
    r ∈ issue s p n pages ↔ ∃ i < n,
      r = ⟨owner s,(first s p + i) % 2^32,(pages i).getD 0,none,none⟩ := by
  simp only [issue,List.mem_map,List.mem_range,newRow]
  exact exists_congr fun i => and_congr Iff.rfl eq_comm

theorem consumption (s : State) (c : Bool) (d : Removals) (k : Nat) :
    consumeCode s c d (.ticket k) = 0 ↔
      (∃ r, find s k = some r ∧ d.ticket r = true) ∧ s.count.isSome = true ∧
      ∀ q, linked s c (.ticket k) = some q →
        d.proposal k q = true ∧ (rootAt s q.owner).isSome = true := by
  cases h : find s k <;> cases l : linked s c (.ticket k) <;>
    simp [consumeCode,delProposal,h,l,CommonStages.ite_eq_iff,Option.isSome_iff_ne_none]

theorem no_orphan (hs : Coherent s) (ok : check s c x = .success)
    (fit : Authorization.Fits (project s) (proxy x) n) (hk : proxy x = .ticket k)
    (pages : Pages) (fee : Int) :
    find (post s c x n pages fee) k = none ∧ reserved (post s c x n pages fee) k = none := by
  have pass := Authorization.check_eligible ((check_iff ..).mp ok)
  have spent := Authorization.spent_after hs.ordered pass fit
  change Authorization.Spent (Authorization.advance32 (project s) (proxy x) n) (proxy x).number at spent
  rw [← projection s c x n pages fee] at spent
  have absent : (project (post s c x n pages fee)).live k = false := by
    rw [hk] at spent
    exact spent.2
  have missing : find (post s c x n pages fee) k = none := by
    have e := lookup_iff (post s c x n pages fee) k
    simp [absent] at e
    exact e
  simp [reserved,missing]



theorem credit_free (a : Account) (id who n : Nat) (sp : Option Nat) :
    (release a id who sp n).row.balance = a.row.balance ∧
    (release a id who sp n).row.address = a.row.address ∧
    (release a id who sp n).row.sequence = a.row.sequence := by
  unfold release
  split <;> split <;> exact ⟨rfl,rfl,rfl⟩

theorem release_counters (a : Account) (id who n : Nat) (sp : Option Nat) :
    (release a id who sp n).row.owners =
      (if id = who then KeyManagement.move a.row.owners (-(n : Int)) else a.row.owners) ∧
    (release a id who sp n).sponsoredOwners =
      (if id = who ∧ sp.isSome then KeyManagement.move a.sponsoredOwners (-(n : Int))
       else a.sponsoredOwners) ∧
    (release a id who sp n).sponsoringOwners =
      (if sp = some id then KeyManagement.move a.sponsoringOwners (-(n : Int))
       else a.sponsoringOwners) := by
  by_cases h : id = who
  · subst who
    by_cases k : sp = some id <;> simp [release,KeyManagement.adjust,k]
  by_cases k : sp = some id <;> simp [release,KeyManagement.adjust,h,k]

theorem others_framed (s : State) (c : Bool) (x : Tx) (n : Nat) (pages : Pages) (fee : Int)
    (id : Nat) (a : Account) (existsA : s.others id = some a) :
    ∃ b, (post s c x n pages fee).others id = some b ∧ b.row.balance = a.row.balance ∧
      b.row.address = a.row.address ∧ b.row.sequence = a.row.sequence := by
  simp only [post,existsA]
  refine ⟨freed s c id a (proxy x),rfl,?_⟩
  cases proxy x with
  | seq m => exact ⟨rfl,rfl,rfl⟩
  | ticket k =>
    simp only [freed]
    split
    · exact credit_free ..
    · rename_i q _
      obtain ⟨b,h,j⟩ := credit_free a id (owner s) 1 ((find s k).bind Row.sponsor)
      obtain ⟨l,m,o⟩ := credit_free (release a id (owner s) ((find s k).bind Row.sponsor) 1)
        id q.owner (if q.batch then 10 else 5) q.sponsor
      exact ⟨l.trans b,m.trans h,o.trans j⟩

theorem single_ticket_owner (hk : proxy x = .ticket k)
    (noLink : linked s c (.ticket k) = none)
    (lo : 1 ≤ s.source.row.owners) (hi : s.source.row.owners ≤ AccountCreation.maxCount)
    (room : s.source.row.owners - 1 + n ≤ AccountCreation.maxCount) :
    (post s c x n pages fee).source.row.owners = s.source.row.owners - 1 + n := by
  simp only [post,hk,available,freed,noLink,release_counters,if_true]
  simp only [KeyManagement.move]
  split <;> omega

def preimage (a k : Nat) : Blob :=
  [0,0x54] ++ (RootCodec.word 20 a).toList ++ (RootCodec.word 4 k).toList

def key (h : SHAMap.Hash) (r : Row) := h (preimage r.owner r.number)

def encode (r : Row) (height : Nat) (id : Digest) : Blob :=
  [0x11,0,0x54,0x22,0,0,0,0,0x25] ++ (RootCodec.word 4 height).toList ++
  [0x20,41] ++ (RootCodec.word 4 r.number).toList ++
  [0x34] ++ (RootCodec.word 8 r.page.val).toList ++ [0x55] ++ List.ofFn id ++
  [0x81,20] ++ (RootCodec.word 20 r.owner).toList ++ AccountCreation.stamp r.sponsor

theorem preimage_injective {a b k j : Nat} (ha : a < 2^160) (hb : b < 2^160)
    (hk : k < 2^32) (hj : j < 2^32) (same : preimage a k = preimage b j) :
    a = b ∧ k = j := by
  simp only [preimage,List.append_assoc,List.append_cancel_left_eq] at same
  have aeq := RootCodec.read_word 20 a ha (RootCodec.word 4 k).toList
  rw [same,RootCodec.read_word 20 b hb] at aeq
  subst b
  rw [List.append_cancel_left_eq] at same
  have keq := RootCodec.read_word 4 k hk []
  rw [same,RootCodec.read_word 4 j hj] at keq
  exact ⟨rfl,keq.symm⟩

theorem new_size (r : Row) (hr : r ∈ issue s p n pages) (height : Nat) (id : Digest) :
    (encode r height id).length = 83 ∧ (preimage r.owner r.number).length = 26 := by
  obtain ⟨i,_,rfl⟩ := (issue_spec ..).mp hr
  simp [encode,preimage,AccountCreation.stamp]



#print axioms check_iff
#print axioms projection
#print axioms coherent
#print axioms no_orphan
#print axioms single_ticket_owner
#print axioms preimage_injective


end XRPL.TicketBook
