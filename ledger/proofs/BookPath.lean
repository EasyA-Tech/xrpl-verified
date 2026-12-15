import BookResult
import BookHistory
import BookMemory

/-! A sequence of closes under one selected configuration. Timing and
    submitted sets vary. No order, result code or metadata is supplied. -/
namespace XRPL.BookPath
open BookChain (Batch Output Path)
open BookResult (ordered)
open SHAMap (Tree)
open LedgerPayment (Config)
open Finality (Header)
open Record (Mark)

abbrev Input := Seal.Timing × Batch

def run (n : Nat) (c : Config) (par : Header) (t : Tree) :
    List Input → Option (List Output × Header × Tree)
  | [] => some ([],par,t)
  | (clock,xs)::rest => do
    let (ms,b) ← BookOrdered.build n c par clock t xs
    let (ds,p,w) ← run n c b.header b.state.tree rest
    some ((ms,b)::ds,p,w)

inductive History (n : Nat) (c : Config) :
    Header → Tree → List Input → List Output → Header → Tree → Prop where
  | nil (par t) : History n c par t [] [] par t
  | cons {par t clock xs ms b rest ds p w} :
      BookOrdered.Certified n c par clock t xs ms b →
      History n c b.header b.state.tree rest ds p w →
      History n c par t ((clock,xs)::rest) ((ms,b)::ds) p w

inductive Rearranged : List Input → List Input → Prop where
  | nil : Rearranged [] []
  | cons {xs ys : Batch} {clock : Seal.Timing} {rest other : List Input} :
      xs.Perm ys → Rearranged rest other → Rearranged ((clock,xs)::rest) ((clock,ys)::other)

def batches (ds : List Output) := ds.map (fun d => ordered d.1)
def submitted (ins : List Input) := (ins.map Prod.snd).flatten

variable {n : Nat} {c : Config} {par p : Header} {t w : Tree} {ins alt : List Input}
    {ds : List Output} {ms : List Mark} {b : Seal.Block} {xs : Batch} {clock : Seal.Timing}

theorem canonical (cert : BookOrdered.Certified n c par clock t xs ms b) :
    Mutation.canonical b.state.tree := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,res⟩ := cert
  exact res.header.ok

theorem permutation (pm : Rearranged ins alt) :
    run n c par t ins = run n c par t alt := by
  induction pm generalizing par t with
  | nil => rfl
  | cons h _ ih => simp only [run,BookOrdered.permutation h,ih]

theorem run_iff (can : Mutation.canonical t) :
    run n c par t ins = some (ds,p,w) ↔ History n c par t ins ds p w := by
  induction ins generalizing par t ds with
  | nil =>
    constructor
    · intro h
      cases Option.some.inj h
      exact .nil _ _
    intro h; cases h; rfl
  | cons inp rest ih =>
    obtain ⟨cl,xs⟩ := inp
    simp only [run,Option.bind_eq_bind,Option.bind_eq_some]
    constructor
    · rintro ⟨⟨ms,b⟩,hit,⟨out,endHeader,u⟩,tail,eq⟩
      cases Option.some.inj eq
      have h := (BookOrdered.build_iff can).mp hit
      exact .cons h ((ih (canonical h)).mp tail)
    intro h
    cases h with
    | cons cert tail =>
      exact ⟨_,(BookOrdered.build_iff can).mpr cert,_,(ih (canonical cert)).mpr tail,rfl⟩

theorem path (h : History n c par t ins ds p w) : Path n c par t (batches ds) ds p w := by
  induction h with
  | nil => exact .nil _ _
  | cons cert _ ih => exact .cons (BookOrdered.child cert) ih

theorem wires (h : History n c par t ins ds p w) :
    (batches ds).flatten.Perm (submitted ins) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons cert _ ih => exact (BookOrdered.exact_wires cert).1.append ih

theorem length (h : History n c par t ins ds p w) : ins.length = ds.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem block (h : History n c par t ins ds p w) (mem : (ms,b) ∈ ds) :
    ∃ a u ct ys, (ct,ys) ∈ ins ∧ BookOrdered.Certified n c a ct u ys ms b := by
  induction h with
  | nil => contradiction
  | cons cert _ ih =>
    rcases List.mem_cons.mp mem with eq|later
    · cases eq; exact ⟨_,_,_,_,List.mem_cons_self,cert⟩
    obtain ⟨_,_,_,_,inside,done⟩ := ih later
    exact ⟨_,_,_,_,List.mem_cons_of_mem _ inside,done⟩
end XRPL.BookPath
