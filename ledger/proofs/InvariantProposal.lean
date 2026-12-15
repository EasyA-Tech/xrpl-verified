import InvariantSponsor
import TicketBook
import SHAHalf

/-! ValidTransactionProposal. Ticket identity comes from the terminal
    Ticket key and the deleted proposal's old proposed transaction. -/
namespace XRPL.InvariantProposal
open SHAMap (Key Blob Hash)
open InvariantCleanup (source target)
open InvariantSponsor (Coordinates Row Word)
open TreeUpdate (sameKey sameKey_iff)
open Activation (Rules enabled Active)
open AmendmentTable (featureCosign)

structure Env where
  hash : Hash := SHAHalf.hash
  existsProposal : Key → Bool := fun _ => false

def ticketInput (u : Coordinates) := TicketBook.preimage u.account.toNat u.number.toNat

def proposalInput (u : Coordinates) : Blob :=
  [0,0x79] ++ (RootCodec.word 20 u.account.toNat).toList ++
    (RootCodec.word 4 u.number.toNat).toList

def ticketKey (h : Hash) (v : Row) := h (ticketInput v.2.2.oldTicket)
def proposalKey (h : Hash) (v : Row) := h (proposalInput v.2.2.finalTicket)

theorem input_length (u : Coordinates) :
    (ticketInput u).length = 26 ∧ (proposalInput u).length = 26 := by
  simp [ticketInput,TicketBook.preimage,proposalInput]

theorem separate (u v : Coordinates) : ticketInput u ≠ proposalInput v := by
  intro h
  have eq := congrArg (fun b : Blob => b[1]?) h
  change some (0x54 : Fin 256) = some 0x79 at eq
  contradiction

theorem ticket_injective {u v : Coordinates} (eq : ticketInput u = ticketInput v) : u = v := by
  obtain ⟨x,y⟩ := TicketBook.preimage_injective u.account.isLt v.account.isLt
    u.number.isLt v.number.isLt eq
  cases u; cases v
  exact Coordinates.mk.injEq .. |>.mpr
    ⟨BitVec.eq_of_toNat_eq x,BitVec.eq_of_toNat_eq y⟩

theorem proposal_injective {u v : Coordinates}
    (eq : proposalInput u = proposalInput v) : u = v := by
  apply ticket_injective
  simp only [ticketInput,TicketBook.preimage,proposalInput,List.append_assoc,
    List.append_cancel_left_eq] at eq ⊢
  exact eq

def consistent (v : Row) := (source v.2.1).all (· == target v.2.1)
def ticketDeleted (v : Row) :=
  consistent v && target v.2.1 == 84 && v.2.1.edit.deleted
def proposal (v : Row) := consistent v && target v.2.1 == 145

def created (v : Row) := proposal v && v.2.1.edit.before.isNone
def modified (v : Row) := proposal v && v.2.1.edit.before.isSome && !v.2.1.edit.deleted
def erased (v : Row) := proposal v && v.2.1.edit.before.isSome && v.2.1.edit.deleted
def live (v : Row) := proposal v && !v.2.1.edit.deleted
def bad (v : Row) := live v && !ProposalArrays.arrays v.2.2.signatures

structure Cursor where
  tickets : List Key := []
  proposals : List Key := []
  references : List Key := []
  added : Word := 0
  changed : Word := 0
  removed : Word := 0
  invalid : Bool := false

def bump (n : Word) (bit : Bool) : Word := if bit then n + 1 else n

def keep (xs : List Key) (flag : Bool) (k : Key) :=
  if flag then xs ++ [k] else xs

/-- The list of deleted Ticket keys is used solely for membership. -/
def visit (h : Hash) (s : Cursor) (v : Row) : Cursor :=
  {tickets := keep s.tickets (ticketDeleted v) v.1
   proposals := keep s.proposals (ticketDeleted v) (proposalKey h v)
   references := keep s.references (erased v) (ticketKey h v)
   added := bump s.added (created v)
   changed := bump s.changed (modified v)
   removed := bump s.removed (erased v)
   invalid := s.invalid || bad v}

def scan (h : Hash) (rs : List Row) : Cursor := rs.foldl (visit h) {}

def contains (keys : List Key) (k : Key) := keys.any (sameKey k)
def linked (s : Cursor) : Word :=
  s.references.foldl (fun n k => bump n (contains s.tickets k)) 0

def effects (tx : Nat) (rc : Int) (s : Cursor) : Bool :=
  let n := if rc == 0 then 1 else 0
  if tx == 95 then s.added == n && s.changed == 0 && s.removed == 0
  else if tx == 94 then s.added == 0 && s.changed == 0 && linked s == 0 && s.removed == n
  else
    let allowed := if tx == 90 && rc == 0 then 1 else 0
    s.added == 0 && decide (s.changed ≤ allowed) && s.removed == linked s

def check (r : Rules) (tx : Nat) (rc : Int) (env : Env) (rs : List Row) : Bool :=
  let s := scan env.hash rs
  if !enabled r featureCosign.id then true
  else if s.invalid then false
  else if !effects tx rc s then false
  else !(s.proposals.any env.existsProposal)

def count (p : Row → Bool) (rs : List Row) := (rs.filter p).length

def Paired (env : Env) (rs : List Row) (v : Row) :=
  ∃ w ∈ rs, ticketDeleted w = true ∧ w.1 = ticketKey env.hash v

def Effects (tx : Nat) (rc : Int) (env : Env) (rs : List Row) : Prop :=
  if tx = 95 then
    count created rs = (if rc = 0 then 1 else 0) ∧ count modified rs = 0 ∧ count erased rs = 0
  else if tx = 94 then
    count created rs = 0 ∧ count modified rs = 0 ∧
    (∀ v ∈ rs, erased v = true → ¬Paired env rs v) ∧
    count erased rs = (if rc = 0 then 1 else 0)
  else
    count created rs = 0 ∧ count modified rs ≤ (if tx = 90 ∧ rc = 0 then 1 else 0) ∧
      ∀ v ∈ rs, erased v = true → Paired env rs v

def Good (tx : Nat) (rc : Int) (env : Env) (rs : List Row) : Prop :=
  (∀ v ∈ rs, live v = true → ProposalArrays.Good v.2.2.signatures) ∧
  Effects tx rc env rs ∧
  ∀ v ∈ rs, ticketDeleted v = true → env.existsProposal (proposalKey env.hash v) = false

variable {r : Rules} {env : Env} {tx : Nat} {rc : Int} {rs xs ys : List Row}
  {v : Row} {h : Hash}

theorem mismatch (s : Cursor) (h : Hash) (v : Row) (skip : consistent v = false) :
    visit h s v = s := by
  simp [visit,bump,keep,bad,live,created,modified,erased,ticketDeleted,proposal,skip]

theorem consistent_of_typed (typed : InvariantCleanup.typeOK v.2.1 = true) :
    consistent v = true := (Bool.and_eq_true_iff.mp typed).1

theorem ticket_effect (s : Cursor) (h : Hash) (v : Row) (gone : ticketDeleted v = true) :
    visit h s v = {s with tickets := s.tickets ++ [v.1], proposals := s.proposals ++ [proposalKey h v]} := by
  have t := gone
  simp only [ticketDeleted,Bool.and_eq_true,beq_iff_eq] at t
  simp [visit,keep,bump,gone,created,modified,erased,bad,live,proposal,t.1.2]

theorem created_effect (s : Cursor) (h : Hash) (v : Row) (yes : created v = true) :
    visit h s v = {s with added := s.added + 1, invalid := s.invalid || bad v} := by
  have t := yes
  simp only [created,proposal,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at t
  simp [visit,keep,bump,yes,modified,erased,ticketDeleted,t.1.2,t.2]

theorem erased_effect (s : Cursor) (h : Hash) (v : Row) (gone : erased v = true) :
    visit h s v = {s with removed := s.removed + 1, references := s.references ++ [ticketKey h v]} := by
  have t := gone
  simp only [erased,proposal,Bool.and_eq_true,beq_iff_eq] at t
  obtain ⟨b,old⟩ := Option.isSome_iff_exists.mp t.1.2
  simp [visit,keep,bump,gone,modified,created,bad,live,ticketDeleted,t.1.1.2,t.2,old]

theorem modified_effect (s : Cursor) (h : Hash) (v : Row) (yes : modified v = true) :
    visit h s v = {s with changed := s.changed + 1, invalid := s.invalid || bad v} := by
  have t := yes
  simp only [modified,proposal,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at t
  obtain ⟨b,old⟩ := Option.isSome_iff_exists.mp t.1.2
  simp [visit,keep,bump,yes,erased,created,ticketDeleted,t.1.1.2,t.2,old]

def picked (p : Row → Bool) (f : Row → Key) (rs : List Row) := (rs.filter p).map f

theorem keep_cons (p : Row → Bool) (f : Row → Key) (ks : List Key) (v : Row) (rs : List Row) :
    keep ks (p v) (f v) ++ picked p f rs = ks ++ picked p f (v::rs) := by
  cases eq : p v <;> simp [keep,picked,eq]

theorem bump_cons (p : Row → Bool) (n : Word) (v : Row) (rs : List Row) :
    bump n (p v) + BitVec.ofNat 32 (count p rs) = n + BitVec.ofNat 32 (count p (v::rs)) := by
  cases eq : p v <;> simp [bump,count,eq,BitVec.ofNat_add,BitVec.add_assoc]
  rw [BitVec.add_comm (1#32)]

theorem finished (h : Hash) (s : Cursor) (rs : List Row) :
    rs.foldl (visit h) s =
      ⟨s.tickets ++ picked ticketDeleted Prod.fst rs,
       s.proposals ++ picked ticketDeleted (proposalKey h) rs,
       s.references ++ picked erased (ticketKey h) rs,
       s.added + BitVec.ofNat 32 (count created rs),
       s.changed + BitVec.ofNat 32 (count modified rs),
       s.removed + BitVec.ofNat 32 (count erased rs),
       s.invalid || rs.any bad⟩ := by
  induction rs generalizing s with
  | nil => simp [picked,count]
  | cons v vs ih =>
    rw [List.foldl_cons,ih]
    simp only [visit,List.any_cons,Bool.or_assoc]
    rw [keep_cons ticketDeleted Prod.fst,keep_cons ticketDeleted (proposalKey h),
      keep_cons erased (ticketKey h),bump_cons created,bump_cons modified,bump_cons erased]

theorem scanned (h : Hash) (rs : List Row) :
    scan h rs =
      ⟨picked ticketDeleted Prod.fst rs, picked ticketDeleted (proposalKey h) rs,
       picked erased (ticketKey h) rs,BitVec.ofNat 32 (count created rs),
       BitVec.ofNat 32 (count modified rs),BitVec.ofNat 32 (count erased rs),rs.any bad⟩ := by
  simp [scan,finished]

theorem count_bound (p : Row → Bool) (rs : List Row) : count p rs ≤ rs.length :=
  List.length_filter_le ..

theorem narrow (size : rs.length < 2^32) (h : Hash) :
    (scan h rs).added.toNat = count created rs ∧
    (scan h rs).changed.toNat = count modified rs ∧
    (scan h rs).removed.toNat = count erased rs := by
  have bound (p : Row → Bool) := Nat.lt_of_le_of_lt (count_bound p rs) size
  rw [scanned]
  exact ⟨Nat.mod_eq_of_lt (bound _),Nat.mod_eq_of_lt (bound _),Nat.mod_eq_of_lt (bound _)⟩

theorem contains_iff {ks : List Key} {k : Key} : contains ks k = true ↔ k ∈ ks := by
  simp [contains,List.any_eq_true,sameKey_iff]

theorem deleted_keys (h : Hash) (rs : List Row) (k : Key) :
    contains (scan h rs).tickets k = true ↔ ∃ w ∈ rs, ticketDeleted w = true ∧ w.1 = k := by
  rw [contains_iff,scanned]
  simp only [picked,List.mem_map,List.mem_filter,and_assoc]

theorem reference_keys (h : Hash) (rs : List Row) (k : Key) :
    k ∈ (scan h rs).references ↔ ∃ v ∈ rs, erased v = true ∧ ticketKey h v = k := by
  rw [scanned]
  simp only [picked,List.mem_map,List.mem_filter,and_assoc]

theorem paired_iff {v : Row} :
    Paired env rs v ↔ contains (scan env.hash rs).tickets (ticketKey env.hash v) = true :=
  (deleted_keys ..).symm

theorem references_count (rs : List Row) (h : Hash) :
    (scan h rs).references.length = count erased rs := by
  simp [scanned,picked,count]

theorem linked_count (p : Key → Bool) (ks : List Key) (n : Word) :
    ks.foldl (fun i k => bump i (p k)) n = n + BitVec.ofNat 32 (ks.filter p).length := by
  induction ks generalizing n with
  | nil => simp
  | cons k ks ih =>
    rw [List.foldl_cons,ih]
    cases eq : p k <;> simp [bump,eq,BitVec.ofNat_add,BitVec.add_assoc]
    rw [BitVec.add_comm (1#32)]

theorem linked_size (size : rs.length < 2^32) (h : Hash) :
    (linked (scan h rs)).toNat =
      ((scan h rs).references.filter (contains (scan h rs).tickets)).length := by
  have bound : (scan h rs).references.length < 2^32 := by
    rw [references_count]; exact Nat.lt_of_le_of_lt (count_bound erased _) size
  have room := Nat.lt_of_le_of_lt
    (List.length_filter_le (contains (scan h rs).tickets) _) bound
  simp [linked,linked_count,Nat.mod_eq_of_lt room]

theorem none_paired (size : rs.length < 2^32) (env : Env) :
    linked (scan env.hash rs) = 0 ↔ ∀ v ∈ rs, erased v = true → ¬Paired env rs v := by
  rw [BitVec.toNat_eq,linked_size size]
  change _ = (0 : Nat) ↔ _
  rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
  constructor
  · intro absent v mem erase paired
    exact absent _ ((reference_keys ..).mpr ⟨v,mem,erase,rfl⟩) (paired_iff.mp paired)
  · intro absent_pair k hit found
    obtain ⟨v,mem,erase,rfl⟩ := (reference_keys ..).mp hit
    exact absent_pair v mem erase (paired_iff.mpr found)

theorem all_paired (size : rs.length < 2^32) (env : Env) :
    (scan env.hash rs).removed = linked (scan env.hash rs) ↔
      ∀ v ∈ rs, erased v = true → Paired env rs v := by
  rw [BitVec.toNat_eq,linked_size size,(narrow size _).2.2,← references_count rs env.hash,
    eq_comm,List.length_filter_eq_length_iff]
  constructor
  · intro found v mem erase
    exact paired_iff.mpr (found _ ((reference_keys ..).mpr ⟨v,mem,erase,rfl⟩))
  · intro paired k hit
    obtain ⟨v,mem,erase,rfl⟩ := (reference_keys ..).mp hit
    exact paired_iff.mp (paired v mem erase)

theorem arrays_exact (rs : List Row) (h : Hash) :
    (scan h rs).invalid = false ↔
      ∀ v ∈ rs, live v = true → ProposalArrays.Good v.2.2.signatures := by
  rw [scanned]
  simp [List.any_eq_false,bad,← ProposalArrays.arrays_iff]

theorem gone_exact (rs : List Row) (env : Env) :
    (scan env.hash rs).proposals.any env.existsProposal = false ↔
      ∀ v ∈ rs, ticketDeleted v = true → env.existsProposal (proposalKey env.hash v) = false := by
  rw [scanned]
  simp [picked,List.any_eq_false]

theorem effects_iff (size : rs.length < 2^32) (env : Env) :
    effects tx rc (scan env.hash rs) = true ↔ Effects tx rc env rs := by
  have zero (n : Word) : n = 0 ↔ n.toNat = 0 := BitVec.toNat_eq
  have one (n : Word) : n = 1 ↔ n.toNat = 1 := BitVec.toNat_eq
  have bound (a b : Word) : a ≤ b ↔ a.toNat ≤ b.toNat := Iff.rfl
  have tozero : (0 : Word).toNat = 0 := rfl
  have toone : (1 : Word).toNat = 1 := rfl
  obtain ⟨a,b,c⟩ := narrow size env.hash
  unfold Effects effects
  simp only [beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq]
  by_cases create : tx = 95
  · rw [if_pos create,if_pos create]
    simp only [beq_iff_eq,Bool.and_eq_true]
    by_cases success : rc = 0 <;>
      simp only [success,if_pos,if_neg,ite_true,ite_false,zero,one,a,b,c,and_assoc]
  rw [if_neg create,if_neg create]
  by_cases cancel : tx = 94
  · rw [if_pos cancel,if_pos cancel]
    simp only [beq_iff_eq,Bool.and_eq_true,none_paired size env]
    by_cases success : rc = 0 <;>
      simp only [success,if_pos,if_neg,ite_true,ite_false,zero,one,a,b,c,and_assoc]
  rw [if_neg cancel,if_neg cancel]
  simp only [beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq,all_paired size env]
  by_cases allowed : tx = 90 ∧ rc = 0 <;>
    simp only [if_pos,if_neg,ite_true,ite_false,and_true,allowed,bound,zero,tozero,toone,a,b,and_assoc]

theorem check_iff (size : rs.length < 2^32) :
    check r tx rc env rs = true ↔ (Active r featureCosign.id → Good tx rc env rs) := by
  simp only [check,← Activation.enabled_iff,Good,← arrays_exact rs env.hash,← effects_iff size,
    ← gone_exact rs env]
  cases enabled r featureCosign.id <;> simp [and_assoc]

theorem inactive (off : enabled r featureCosign.id = false) :
    check r tx rc env rs = true := by simp [check,off]

theorem active (size : rs.length < 2^32) (on : Active r featureCosign.id)
    (ok : check r tx rc env rs = true) : Good tx rc env rs :=
  (check_iff size).mp ok on

theorem create_effects (ok : Good 95 rc env rs) :
    count created rs = (if rc = 0 then 1 else 0) ∧ count modified rs = 0 ∧ count erased rs = 0 :=
  ok.2.1

theorem cancel_effects (ok : Good 94 rc env rs) :
    count created rs = 0 ∧ count modified rs = 0 ∧
      (∀ v ∈ rs, erased v = true → ¬Paired env rs v) ∧
      count erased rs = (if rc = 0 then 1 else 0) :=
  ok.2.1

theorem other_effects (ok : Good tx rc env rs) (noncreate : tx ≠ 95) (noncancel : tx ≠ 94) :
    count created rs = 0 ∧ count modified rs ≤ (if tx = 90 ∧ rc = 0 then 1 else 0) ∧
      ∀ v ∈ rs, erased v = true → Paired env rs v := by
  simpa only [Effects,if_neg noncreate,if_neg noncancel] using ok.2.1

theorem member_positive (p : Row → Bool) (mem : v ∈ rs) (hit : p v = true) :
    0 < count p rs := List.length_pos_of_mem (List.mem_filter.mpr ⟨mem,hit⟩)

theorem one_iff (p : Row → Bool) :
    count p rs = 1 ↔ ∃ w, rs.filter p = [w] :=
  List.length_eq_one_iff

theorem create_only (ok : Good tx rc env rs) (mem : v ∈ rs) (hit : created v = true) :
    tx = 95 ∧ rc = 0 ∧ rs.filter created = [v] := by
  have pos := member_positive created mem hit
  have facts : tx = 95 ∧ rc = 0 ∧ count created rs = 1 := by
    by_cases create : tx = 95
    · subst tx
      have eq := (create_effects ok).1
      split at eq <;> first | exact ⟨rfl,by assumption,eq⟩ | omega
    by_cases cancel : tx = 94
    · subst tx
      have := (cancel_effects ok).1
      omega
    have := (other_effects ok create cancel).1
    omega
  obtain ⟨w,eq⟩ := (one_iff _).mp facts.2.2
  have one : v ∈ rs.filter created := List.mem_filter.mpr ⟨mem,hit⟩
  rw [eq,List.mem_singleton] at one
  exact ⟨facts.1,facts.2.1,one.symm ▸ eq⟩

theorem modify_only (ok : Good tx rc env rs) (mem : v ∈ rs) (hit : modified v = true) :
    tx = 90 ∧ rc = 0 ∧ rs.filter modified = [v] := by
  have pos := member_positive modified mem hit
  by_cases create : tx = 95
  · subst tx
    have := (create_effects ok).2.1
    omega
  by_cases cancel : tx = 94
  · subst tx
    have := (cancel_effects ok).2.1
    omega
  have cap := (other_effects ok create cancel).2.1
  split at cap
  · rename_i good
    obtain ⟨w,eq⟩ := (one_iff modified).mp (show count modified rs = 1 by omega)
    have one : v ∈ rs.filter modified := List.mem_filter.mpr ⟨mem,hit⟩
    rw [eq,List.mem_singleton] at one
    exact ⟨good.1,good.2,one.symm ▸ eq⟩
  · omega

theorem deletion_iff (ok : Good tx rc env rs) (mem : v ∈ rs) (hit : erased v = true) :
    Paired env rs v ↔ tx ≠ 94 := by
  have pos := member_positive erased mem hit
  by_cases cancel : tx = 94
  · subst tx
    exact iff_of_false ((cancel_effects ok).2.2.1 _ mem hit) (fun h => h rfl)
  by_cases create : tx = 95
  · subst tx
    have := (create_effects ok).2.2
    omega
  exact iff_of_true ((other_effects ok create cancel).2.2 v mem hit) cancel

theorem unpaired_cancel (ok : Good tx rc env rs) (mem : v ∈ rs) (hit : erased v = true)
    (alone : ¬Paired env rs v) : tx = 94 ∧ rc = 0 ∧ rs.filter erased = [v] := by
  have cancel : tx = 94 := by
    apply Classical.byContradiction
    intro ne
    exact alone ((deletion_iff ok mem hit).mpr ne)
  subst tx
  have pos := member_positive erased mem hit
  have num := (cancel_effects ok).2.2.2
  split at num
  · rename_i success
    obtain ⟨w,eq⟩ := (one_iff erased).mp num
    have one : v ∈ rs.filter erased := List.mem_filter.mpr ⟨mem,hit⟩
    rw [eq,List.mem_singleton] at one
    exact ⟨rfl,success,one.symm ▸ eq⟩
  · omega

theorem unsuccessful (ok : Good tx rc env rs) (failed : rc ≠ 0) :
    count created rs = 0 ∧ count modified rs = 0 ∧
    (∀ v ∈ rs, erased v = true → Paired env rs v) := by
  by_cases create : tx = 95
  · subst tx
    obtain ⟨a,b,c⟩ := create_effects ok
    rw [if_neg failed] at a
    exact ⟨a,b,fun w mem gone => False.elim
      ((Nat.ne_of_gt (member_positive erased mem gone)) c)⟩
  by_cases cancel : tx = 94
  · subst tx
    obtain ⟨a,b,_,c⟩ := cancel_effects ok
    rw [if_neg failed] at c
    exact ⟨a,b,fun w mem gone => False.elim
      ((Nat.ne_of_gt (member_positive erased mem gone)) c)⟩
  obtain ⟨a,b,c⟩ := other_effects ok create cancel
  exact ⟨a,by simp [failed] at b; exact b,c⟩

theorem no_orphan (ok : Good tx rc env rs) (mem : v ∈ rs) (gone : ticketDeleted v = true) :
    env.existsProposal (proposalKey env.hash v) = false := ok.2.2 _ mem gone

theorem signers (ok : Good tx rc env rs) (mem : v ∈ rs) (present : live v = true) :
    ProposalArrays.Good v.2.2.signatures ∧ ProposalArrays.slots v.2.2.signatures ≤ 864 :=
  ⟨ok.1 v mem present,ProposalArrays.capacity (ok.1 v mem present)⟩

theorem paired_perm (eq : xs.Perm ys) (v : Row) : Paired env xs v ↔ Paired env ys v := by
  simp only [Paired,eq.mem_iff]

theorem count_perm (eq : xs.Perm ys) (p : Row → Bool) : count p xs = count p ys :=
  (eq.filter p).length_eq

theorem good_perm (eq : xs.Perm ys) : Good tx rc env xs ↔ Good tx rc env ys := by
  simp only [Good,Effects,count_perm eq,paired_perm eq,eq.mem_iff]

theorem perm (eq : xs.Perm ys) (size : xs.length < 2^32) :
    check r tx rc env xs = check r tx rc env ys := by
  apply Bool.eq_iff_iff.mpr
  rw [check_iff size,check_iff (by rwa [← eq.length_eq]),good_perm eq]

theorem same_key {w : Row} (distinct : (rs.map Prod.fst).Nodup)
    (a : v ∈ rs) (b : w ∈ rs) (eq : v.1 = w.1) : v = w := by
  induction rs with
  | nil => contradiction
  | cons r rest ih =>
    obtain ⟨away,unique⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp a with rfl | left
    · rcases List.mem_cons.mp b with rfl | right
      · rfl
      · exact (away (List.mem_map.mpr ⟨_,right,eq.symm⟩)).elim
    rcases List.mem_cons.mp b with rfl | right
    · exact (away (List.mem_map.mpr ⟨_,left,eq⟩)).elim
    · exact ih unique left right

theorem unique_ticket (distinct : (rs.map Prod.fst).Nodup) (ok : Good tx rc env rs)
    (notCancel : tx ≠ 94) (mem : v ∈ rs) (gone : erased v = true) :
    ∃ w ∈ rs, ticketDeleted w = true ∧ w.1 = ticketKey env.hash v ∧
      ∀ t ∈ rs, t.1 = ticketKey env.hash v → t = w := by
  obtain ⟨w,hw,deleted,key⟩ := (deletion_iff ok mem gone).mpr notCancel
  exact ⟨w,hw,deleted,key,fun t ht e => same_key distinct ht hw (e.trans key.symm)⟩

theorem identity_or_collision {w : Row}
    (address : w.1 = h (ticketInput w.2.2.finalTicket)) (paired : w.1 = ticketKey h v) :
    w.2.2.finalTicket = v.2.2.oldTicket ∨
      (ticketInput w.2.2.finalTicket ≠ ticketInput v.2.2.oldTicket ∧
        h (ticketInput w.2.2.finalTicket) = h (ticketInput v.2.2.oldTicket)) := by
  by_cases same : ticketInput w.2.2.finalTicket = ticketInput v.2.2.oldTicket
  · exact .inl (ticket_injective same)
  exact .inr ⟨same,address.symm.trans paired⟩

theorem deleted_pair_identity (distinct : (rs.map Prod.fst).Nodup)
    (ok : Good tx rc env rs) (notCancel : tx ≠ 94) (mem : v ∈ rs) (gone : erased v = true)
    (address : ∀ w ∈ rs, ticketDeleted w = true →
      w.1 = env.hash (ticketInput w.2.2.finalTicket))
    (binding : ∀ w ∈ rs, ticketDeleted w = true →
      env.hash (ticketInput w.2.2.finalTicket) = ticketKey env.hash v →
      ticketInput w.2.2.finalTicket = ticketInput v.2.2.oldTicket) :
    ∃ w ∈ rs, ticketDeleted w = true ∧ w.2.2.finalTicket = v.2.2.oldTicket ∧
      env.existsProposal (env.hash (proposalInput v.2.2.oldTicket)) = false ∧
      ∀ t ∈ rs, t.1 = ticketKey env.hash v → t = w := by
  obtain ⟨w,hw,goneW,key,unique⟩ := unique_ticket distinct ok notCancel mem gone
  have same := ticket_injective (binding w hw goneW ((address w hw goneW).symm.trans key))
  refine ⟨w,hw,goneW,same,?_,unique⟩
  rw [← same]
  exact no_orphan ok hw goneW

end XRPL.InvariantProposal
