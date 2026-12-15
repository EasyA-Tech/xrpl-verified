import BatchCosts
import PreflightRange
import Batch

/-! Batch construction and preflight for decoded inner objects.
    Inner type-specific checks and signature results are explicit inputs. -/
namespace XRPL.BatchAdmission
open BatchExecution (Mode mode)
open CommonFlight (Sig Tx first)
open GateDispatch (Calls Request)
open Activation (Rules enabled)
open AmendmentTable
open CommonStages (ite_eq_iff)

structure Item where
  tx : Tx
  sequence : Nat
  ticket : Option Nat
  previous : Bool
  hash : Fin (2^256)
  wrapped : Bool
  counterpartySig : Option Sig
  counterparty : Option Nat
  calls : Calls

structure Env where
  rules : Rules
  network : Nat
  proposal : Bool
  dry : Bool

def innerReq (e : Env) (i : Item) : Request :=
  ⟨{i.tx with ticket := CommonFlight.ticket i.sequence i.ticket},i.sequence,
    i.previous,e.network,e.dry,e.proposal,true⟩

def restrictSeq (m : Mode) := decide (m = .atomic ∨ m = .untilFailure)
def proxy (i : Item) := (i.tx.src,i.ticket.getD i.sequence)
def uniqueMode (i : Item) := decide (i.sequence = 0) == i.ticket.isSome

def disabled : List Nat := [65,66,67,68,69,70,74,75,76,77,78,80,81,82,84]
def blocked (e : Env) (i : Item) :=
  !enabled e.rules featureLendingProtocolV1_2.id && disabled.contains i.tx.kind

def unsigned (s : Sig) : Int :=
  if s.signature.isSome then -282
  else if s.signers.isSome then -272
  else if !(s.key.getD []).isEmpty then -289 else 0

def cosig (s : Option Sig) := (s.map unsigned).getD 0

def sponsoredFee (i : Item) := i.tx.sponsor.isSome && (i.tx.sponsorFlags.getD 0 &&& 1 != 0)

def introCode (e : Env) (i : Item) : Int :=
  if enabled e.rules fixBatchV1_2.id && !i.wrapped then -299 else 0

def inspect (e : Env) (i : Item) : Int :=
  first [if blocked e i then -250 else 0,
    if !CommonFlight.inner i.tx.flags then -276 else 0,
    unsigned i.tx.sig,cosig i.counterpartySig,cosig i.tx.sponsorSig,
    if i.tx.fee != some 0 then -295 else 0,
    if sponsoredFee i then -276 else 0,
    if GateDispatch.check e.rules (innerReq e i) i.calls ≠ 0 then -250 else 0,
    if !uniqueMode i then -263 else 0]

def scan (e : Env) (m : Mode) (seen : List (Fin (2^256))) (slots : List (Nat × Nat)) :
    List Item → Int
  | [] => 0
  | i :: rest =>
    if introCode e i ≠ 0 then introCode e i
    else if i.hash ∈ seen then -275
    else if inspect e i ≠ 0 then inspect e i
    else if restrictSeq m && slots.contains (proxy i) then -275
    else scan e m (i.hash :: seen) (proxy i :: slots) rest

/-- The STTx constructor can fail before the transactor is invoked. -/
def constructible (xs : List Item) :=
  decide (xs.length ≤ 8) && !xs.any fun x => x.tx.kind == Batch.batch

def flight (e : Env) (flags : Nat) (reserveSponsor : Bool) (signers : Nat) (xs : List Item) : Int :=
  match mode flags with
  | none => -276
  | some m =>
    if reserveSponsor then -276 else if xs.length ≤ 1 then -253 else
    if signers > 24 then -252 else scan e m [] [] xs

def Allowed (e : Env) (i : Item) :=
  (enabled e.rules fixBatchV1_2.id = true → i.wrapped = true) ∧
  blocked e i = false ∧ CommonFlight.inner i.tx.flags = true ∧
  unsigned i.tx.sig = 0 ∧ cosig i.counterpartySig = 0 ∧ cosig i.tx.sponsorSig = 0 ∧
  i.tx.fee = some 0 ∧ sponsoredFee i = false ∧
  GateDispatch.check e.rules (innerReq e i) i.calls = 0 ∧ uniqueMode i = true

variable {e : Env} {m : Mode} {i : Item} {xs : List Item} {flags signers : Nat}
  {reserveSponsor : Bool}

theorem build_iff : constructible xs = true ↔ xs.length ≤ 8 ∧ ∀ i ∈ xs, i.tx.kind ≠ 71 := by
  simp [constructible,Batch.batch]

theorem unsigned_iff (s : Sig) : unsigned s = 0 ↔ s.signature = none ∧ s.signers = none ∧
    s.key.getD [] = [] := by simp [unsigned,ite_eq_iff]

theorem proxy_iff : uniqueMode i = true ↔
    (i.sequence = 0 ∧ i.ticket ≠ none) ∨ (i.sequence ≠ 0 ∧ i.ticket = none) := by
  cases h : i.ticket <;> simp [uniqueMode,h]

theorem inspect_iff : introCode e i = 0 ∧ inspect e i = 0 ↔ Allowed e i := by
  simp [introCode,inspect,CommonFlight.first_iff,Allowed,ite_eq_iff,and_assoc]

theorem scan_cons (ids : List (Fin (2^256))) (used : List (Nat × Nat)) :
    scan e m ids used (i::xs) = 0 ↔ Allowed e i ∧ i.hash ∉ ids ∧
      (restrictSeq m = true → proxy i ∉ used) ∧
      scan e m (i.hash :: ids) (proxy i :: used) xs = 0 := by
  rw [← inspect_iff]
  by_cases a : introCode e i = 0 <;> by_cases b : inspect e i = 0 <;>
    simp [scan,a,b,ite_eq_iff]

def Fresh {α : Type} (keys : List α) (seen : List α) :=
  keys.Nodup ∧ ∀ k ∈ keys, k ∉ seen

theorem fresh_cons {α : Type} (k : α) (ks seen : List α) :
    Fresh (k::ks) seen ↔ k ∉ seen ∧ Fresh ks (k::seen) := by
  rw [Fresh,Fresh,List.nodup_cons,List.forall_mem_cons]
  simp only [List.mem_cons,not_or]
  constructor
  · rintro ⟨⟨new,uniq⟩,notSeen,rest⟩
    exact ⟨notSeen,uniq,fun a ha => ⟨fun eq => new (eq ▸ ha),rest a ha⟩⟩
  rintro ⟨notSeen,uniq,rest⟩
  exact ⟨⟨fun mem => (rest k mem).1 rfl,uniq⟩,notSeen,fun a ha => (rest a ha).2⟩

theorem scan_iff (ids : List (Fin (2^256))) (used : List (Nat × Nat)) :
    scan e m ids used xs = 0 ↔
    (∀ i ∈ xs, Allowed e i) ∧ Fresh (xs.map Item.hash) ids ∧
      (restrictSeq m = true → Fresh (xs.map proxy) used) := by
  induction xs generalizing ids used with
  | nil => simp [scan,Fresh]
  | cons x xs ih =>
    rw [scan_cons,ih,List.forall_mem_cons,List.map_cons,List.map_cons,fresh_cons,fresh_cons]
    cases restrictSeq m <;> simp [and_assoc,and_left_comm,and_comm]

theorem flight_iff :
    flight e flags reserveSponsor signers xs = 0 ↔
    ∃ m, mode flags = some m ∧ reserveSponsor = false ∧ 2 ≤ xs.length ∧ signers ≤ 24 ∧
      (∀ i ∈ xs, Allowed e i) ∧ (xs.map Item.hash).Nodup ∧
      (restrictSeq m = true → (xs.map proxy).Nodup) := by
  cases h : mode flags with
  | none => simp [flight,h]
  | some behavior =>
    have size : 1 < xs.length ↔ 2 ≤ xs.length := by omega
    simp [flight,h,ite_eq_iff,scan_iff,Fresh,size]

theorem eligible (allowed : Allowed e i) :
    i.tx.kind ∈ Catalog.transactions ∧ Activation.typeGate e.rules i.tx.kind = some true ∧
      i.tx.src ≠ 0 ∧ enabled e.rules featureBatchV1_1.id = true ∧
      i.calls.specific = 0 ∧ i.calls.post = 0 := by
  obtain ⟨_,_,flag,_,_,_,_,_,pass,_⟩ := allowed
  obtain ⟨registered,enabled⟩ := GateDispatch.registered pass
  have nz : (innerReq e i).tx.src ≠ 0 := by
    intro src
    have special := Activation.change_iff.mpr ((GateDispatch.no_zero pass).mp src)
    rcases (GateDispatch.check_iff.mp pass).2.2 with ⟨_,ok⟩|⟨no,_⟩
    · have off := (CommonFlight.change_iff _ _ _ _ _ special).mp ok |>.1
      exact Bool.false_ne_true (off.symm.trans flag)
    exact Bool.false_ne_true (no.symm.trans special)
  obtain ⟨_,specific,post,_,active⟩ := GateDispatch.ordinary pass nz
  exact ⟨registered,enabled,nz,active rfl,specific,post⟩

theorem structure_ok (made : constructible xs = true)
    (ok : flight e flags reserveSponsor signers xs = 0) :
    2 ≤ xs.length ∧ xs.length ≤ 8 ∧ (xs.map Item.hash).Nodup ∧
    ∀ i ∈ xs, i.tx.kind ∈ Catalog.transactions ∧ i.tx.kind ≠ 71 ∧ i.tx.src ≠ 0 ∧
      i.tx.fee = some 0 ∧ CommonFlight.inner i.tx.flags = true ∧
      (i.sequence = 0 ↔ i.ticket ≠ none) := by
  obtain ⟨lim,noBatch⟩ := build_iff.mp made
  obtain ⟨_,_,_,lo,_,all,hashes,_⟩ := flight_iff.mp ok
  refine ⟨lo,lim,hashes,?_⟩
  intro i mem
  obtain ⟨reg,_,nonzero,_⟩ := eligible (all i mem)
  obtain ⟨_,_,flag,_,_,_,fee,_,_,either⟩ := all i mem
  refine ⟨reg,noBatch i mem,nonzero,fee,flag,?_⟩
  rcases proxy_iff.mp either with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b]

end XRPL.BatchAdmission
