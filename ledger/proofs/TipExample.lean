import BookExpiry

/-! Independent reads of a single stored snapshot, with one unit of
    counter budget and no assumed earlier removals. -/
namespace XRPL.TipExample
open BookExpiry
open BookTrial (data)
open BookBounds (checked start)
open OfferTrace (both)
open OfferDemo (scope slot quality)
open DirectoryBook (Table)
open SHAMap (Tree)
open Stream (run)

noncomputable def inspect (b : Table) (t : Tree) (fixed member : Bool) (now : Nat) :=
  TipAccess.read (rules fixed) (facts now) (data (OfferTrace.first t) b) (start member) 0

noncomputable def call (b : Table) (t : Tree) (fixed member : Bool) (now : Nat) :=
  run (rules fixed) (market member now) 0 1 (inspect b t fixed member now).toList

def Kept (s : Stream.Result) (x : Stream.Tip) :=
  s.status = 1 ∧ s.tip = some x ∧ s.funds = some OfferExample.gets ∧ s.counter = 1 ∧
  s.raw = some quality ∧ s.permanent = [] ∧ s.consumed = []

def Removed (s : Stream.Result) :=
  s.status = 0 ∧ s.tip = none ∧ s.counter = 1 ∧ s.raw = some quality ∧
  s.permanent = [OfferIndex.number slot] ∧ s.consumed = [OfferIndex.number slot]

variable {b u : Table} {t : Tree} {fixed member : Bool} {now : Nat}
set_option maxRecDepth 8192

theorem observed (test : checked = true) (done : OfferProof.Completed scope (OfferTrace.first t) b) :
    inspect b t fixed member now = some (tip fixed member now) := by
  obtain ⟨yes,got⟩ := BookDemo.search test done member
  rw [inspect,TipAccess.candidate got yes,BookBounds.rate,OfferIndex.page_zero]
  rfl

theorem book : Stream.valid (market member now) = true := rfl

theorem kept (test : checked = true) (done : OfferProof.Completed scope (OfferTrace.first t) b)
    (young : now < 1200)
    (access : (!fixed || member) = true → CredAccess.access CredScenario.world now CredScenario.doc 42 = 0) :
    Kept (call b t fixed member now) (tip fixed member now) := by
  have pass : Stream.judge (rules fixed) (market member now) (tip fixed member now) =
      .accept OfferExample.gets := (eligible young).mpr access
  simp only [call,observed test done,Option.toList_some,run,book,if_true,
    Stream.walk,show ¬ (0:Nat) ≥ 1 from by decide,if_false,pass]
  exact ⟨rfl,rfl,rfl,rfl,rfl,by simp [Stream.unique],rfl⟩

theorem removed (test : checked = true) (done : OfferProof.Completed scope (OfferTrace.first t) b)
    (need : (!fixed || member) = true) : Removed (call b t fixed member 1011) := by
  have denied : CredAccess.access CredScenario.world 1011 CredScenario.doc 42 ≠ 0 := by
    rw [CredScenario.at_expiry.2]; decide
  have skip : Stream.judge (rules fixed) (market member 1011) (tip fixed member 1011) =
      .skip .domain true := (skipped (by decide : 1011 < 1200)).mpr ⟨need,denied⟩
  simp only [call,observed test done,Option.toList_some,run,book,if_true,
    Stream.walk,show ¬ (0:Nat) ≥ 1 from by decide,if_false,skip]
  exact ⟨rfl,rfl,rfl,rfl,by simp [Stream.unique,Stream.advance,Stream.done,tip],rfl⟩

theorem gone (test : checked = true) (done : OfferProof.Completed scope (both t) u) :
    TipAccess.read (rules fixed) (facts now) (data (both t) u) (start member) 0 = none := by
  simp [TipAccess.read,BookDemo.withdrawn test done]

theorem comparison (test : checked = true) (t : Tree) :
    ∃ b u, OfferProof.Completed scope (OfferTrace.first t) b ∧ OfferProof.Completed scope (both t) u ∧
      (∀ f d, Kept (call b t f d 1010) (tip f d 1010)) ∧
      (∀ f, Removed (call b t f true 1011)) ∧
      Removed (call b t false false 1011) ∧
      Kept (call b t true false 1011) (tip true false 1011) ∧
      (∀ f d n, TipAccess.read (rules f) (facts n) (data (both t) u) (start d) 0 = none) := by
  have sep := (DirectoryMember.apart (BookBounds.range test true).1).1
  obtain ⟨b,u,put,clear⟩ := OfferTrace.execution (t := t) sep
  refine ⟨b,u,put,clear,fun _ _ => kept test put (by decide) (fun _ => CredScenario.at_expiry.1),
    fun f => removed test put (by cases f <;> rfl),removed test put rfl,
    kept test put (by decide) (fun h => False.elim (Bool.false_ne_true h)),fun _ _ _ => gone test clear⟩

end XRPL.TipExample
