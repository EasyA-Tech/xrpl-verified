import RouteFactory
import RouteOrder

/-! Each selected book output is new, across arbitrary mixtures of
    the four factories. Earlier direct asset markings are carried forward. -/
namespace XRPL.RouteSeen
open RouteBuild (Step)
open RouteFactory
open FlowInterface (Query)
open OfferCreate (Asset)
open StepPolicyCheck (Seen)

variable {e : Env} {q : Query} {d last : Bool} {xs : List Step} {s : Step}
  {c : Frame} {a b : Asset} {l : Seen}

def out (xs : List Step) := xs.filterMap RouteDirect.book

theorem book (h : (attempt e c l (.book a b)).1 = 0) :
    StepPolicyCheck.Fresh l b ∧
    (attempt e c l (.book a b)).2.books = b :: l.books :=
  ⟨(StepPolicyHistory.success (x:=item e c a b) (s:=l) |>.mp h).2,
   StepPolicyHistory.books (x:=item e c a b) (s:=l) h⟩

theorem books (h : (attempt e c l s).1 = 0) :
    (attempt e c l s).2.books = (RouteDirect.book s).toList ++ l.books ∧
    (∀ b, RouteDirect.book s = some b → b ∉ l.books) := by
  cases s with
  | book a b =>
    have good := book h
    exact ⟨good.2,fun _ eq => by cases eq;exact good.1.1⟩
  | xrp i last =>
    refine ⟨?_,by simp [RouteDirect.book]⟩
    rw [attempt]
    rw [attempt] at h
    exact (XrpEndpointPath.seen (k:=FlowInterface.xrp) h).1
  | mpt a b n i =>
    refine ⟨?_,by simp [RouteDirect.book]⟩
    rw [attempt] at h ⊢
    exact (MptEndpointPath.seen (k:=FlowInterface.xrp) h).1
  | direct a b k =>
    rw [attempt] at h ⊢
    rw [RouteDirect.changed h]
    exact ⟨rfl,by simp [RouteDirect.book]⟩

def Valid (l : Seen) (xs : List Step) := l.books = (out xs).reverse ∧ (out xs).Nodup

theorem next (ok : Valid (prior e q d xs).seen xs) (hit : factory e q d xs last s = 0) :
    Valid (report e q d last xs s).seen (xs ++ [s]) := by
  rw [output]
  unfold factory at hit
  obtain ⟨same,new⟩ := books hit
  unfold Valid
  rw [same,ok.1]
  have eq : out (xs ++ [s]) = out xs ++ (RouteDirect.book s).toList := by
    cases h : RouteDirect.book s <;> simp [out,h]
  rw [eq]
  cases h : RouteDirect.book s with
  | none => simp [ok.2]
  | some b =>
    have fresh := new b h
    rw [ok.1,List.mem_reverse] at fresh
    refine ⟨by simp,?_⟩
    apply List.pairwise_append.mpr
    refine ⟨ok.2,by simp,?_⟩
    intro x ha y hb
    have eq : y = b := List.mem_singleton.mp hb
    exact fun yes => fresh ((yes.trans eq) ▸ ha)

theorem prior_ok (h : RouteStamp.Open q (factory e) d xs) : Valid (prior e q d xs).seen xs := by
  induction h with
  | nil => exact ⟨rfl,.nil⟩
  | @snoc ys s _ _ yes ih =>
    rw [concat]
    exact next ih yes

theorem unique (hit : xs ∈ (RouteBuild.run q (factory e)).strands) : (out xs).Nodup := by
  obtain ⟨_,_,h⟩ := RouteStamp.member hit
  cases h with
  | ongoing h => exact (prior_ok h).2
  | final old h => exact (next (prior_ok old) h).2

end XRPL.RouteSeen
