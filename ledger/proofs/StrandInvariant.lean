import StrandPath

/-! Descending builds a linked suffix up to the current limiting step.
    A newly found limit replaces that endpoint. Ascending restores the rest. -/
namespace XRPL.StrandInvariant
open Strand StrandReverse StrandForward StrandPath

def Segment (s : State) (i size pay target : Nat) :=
  s.steps.length = size ∧ i ≤ size ∧
    match s.limit with
    | none => Path s.steps i size pay target
    | some (k,q) => k < size ∧ Path s.steps i (k+1) pay q

variable {cfg : Config} {s z : State} {f : Observe} {i size cap budget target n : Nat}
  {maximum : Option Nat}

theorem restart (hit : Change s z i) (high : s.steps.length = size) (inside : i < size)
    (ok : z.amount.get ≠ 0) :
    Segment (limited z i) i size z.amount.pay target :=
  ⟨hit.1.trans high,Nat.le_of_lt inside,inside,single hit ok⟩

theorem stable (h : Segment s (i+1) size budget target) (hit : Change s z i)
    (pos : z.amount.get ≠ 0) (same : z.limit = s.limit) (eq : z.amount.get = budget) :
    Segment z i size z.amount.pay target := by
  obtain ⟨len,bound,path⟩ := h
  refine ⟨hit.1.trans len,by omega,?_⟩
  rw [same,← eq] at *
  have keeps : ∀ k, i+1 ≤ k → z.steps[k]? = s.steps[k]? :=
    fun k low => hit.2.1 k (by omega)
  cases w : s.limit with
  | none =>
    rw [w] at path
    exact .link hit.2.2 pos (StrandPath.replace path (fun k l _ => keeps k l))
  | some p =>
    obtain ⟨k,q⟩ := p
    rw [w] at path
    exact ⟨path.1,.link hit.2.2 pos (StrandPath.replace path.2 (fun k l _ => keeps k l))⟩

theorem input (co : Coherent f) (len : s.steps.length = size) (inside : 0 < size)
    (ok : (inputLimit cfg f s cap).reason = none) :
    let u := inputLimit cfg f s cap
    Segment u 0 size u.amount.pay target := by
  obtain ⟨live,pos,_⟩ := input_ok.mp ok
  have hit : Change s (supply cfg f s cap) 0 :=
    changed (s:={s with sandbox := cfg.base}) (i:=0) (d:=.forward) (target:=cap)
      co (by decide) (show 0 < s.steps.length by omega) live
  rw [inputLimit] at ok ⊢
  dsimp only at ok ⊢
  rw [require_same ok]
  exact restart hit len inside pos

theorem output (co : Coherent f) (len : s.steps.length = size) (inside : i < size)
    (ok : (retry cfg f s i).reason = none) :
    let u := retry cfg f s i
    Segment u i size u.amount.pay target := by
  obtain ⟨live,pos,_⟩ := retry_ok.mp ok
  have hit : Change s (repeatAt cfg f s i) i :=
    changed (s:={s with sandbox := cfg.base,funds := cfg.base}) (i:=i)
      (d:=.reverse) (target:=s.amount.get) co (by decide)
      (show i < s.steps.length by omega) live
  rw [retry] at ok ⊢
  dsimp only at ok ⊢
  rw [require_same ok]
  exact restart hit len inside pos

theorem reverse (co : Coherent f) (h : Segment s (i+1) size budget target)
    (ok : (reverseStep cfg f maximum s i budget).reason = none) :
    let z := reverseStep cfg f maximum s i budget
    Segment z i size z.amount.pay target := by
  unfold reverseStep at ok ⊢
  obtain ⟨live,pos,choice⟩ := adjusted ok
  have len := h.1
  have range := h.2.1
  have hit := changed co (by decide : Dir.reverse ≠ .valid)
    (by omega : i < s.steps.length) live
  rcases choice with ⟨same,_,out⟩|⟨rfl,cap,_,_,good,same⟩|⟨_,_,good,same⟩
  · rw [same]
    exact stable h hit pos rfl out
  · rw [same]
    exact input co (hit.1.trans len) range good
  · rw [same]
    exact output co (hit.1.trans len) range good

theorem reverse_pass (co : Coherent f) (h : Segment s i size budget target)
    (ok : (descend cfg f maximum i s budget).reason = none) :
    let z := descend cfg f maximum i s budget
    ∃ pay, Segment z 0 size pay target := by
  induction i generalizing s budget with
  | zero => exact ⟨_,h⟩
  | succ i ih =>
    obtain ⟨step,next⟩ := down.mp ok
    rw [descending step]
    exact ih (reverse co h step) next

theorem forward (co : Coherent f) (h : Path s.steps 0 i cap budget)
    (inside : i < s.steps.length) (ok : (forwardStep f s i budget).reason = none) :
    let z := forwardStep f s i budget
    z.steps.length = s.steps.length ∧ Path z.steps 0 (i+1) cap z.amount.get := by
  obtain ⟨live,pos,eq⟩ := forward_ok.mp ok
  have hit := changed co (by decide : Dir.forward ≠ .valid) inside live
  rw [same ok]
  refine ⟨hit.1,join (StrandPath.replace h (fun k _ l => hit.2.1 k (by omega))) ?_⟩
  have one := single hit pos
  rw [eq] at one
  exact one

theorem forward_pass (co : Coherent f) (h : Path s.steps 0 i cap budget)
    (len : i+n = s.steps.length) (ok : (ascend f n s i budget).reason = none) :
    let z := ascend f n s i budget
    z.steps.length = s.steps.length ∧ ∃ out, Path z.steps 0 z.steps.length cap out := by
  induction n generalizing s i budget with
  | zero =>
    simp only [ascend,← len,Nat.add_zero]
    exact ⟨trivial,_,h⟩
  | succ n ih =>
    obtain ⟨step,next⟩ := up.mp ok
    rw [ascending step]
    obtain ⟨eq,path⟩ := forward co h (by omega) step
    obtain ⟨len',out,whole⟩ := ih path (by omega) next
    exact ⟨len'.trans eq,out,whole⟩

theorem linked (co : Coherent f) (h : Segment s 0 size cap target)
    (ok : (resume f size s).reason = none) :
    let z := resume f size s
    z.steps.length = size ∧ ∃ out, Path z.steps 0 z.steps.length cap out := by
  obtain ⟨len,_,path⟩ := h
  have live := resume_live ok
  cases w : s.limit with
  | none =>
    rw [kept live w]
    rw [w] at path
    exact ⟨len,target,by rw [len];exact path⟩
  | some p =>
    obtain ⟨i,q⟩ := p
    rw [w] at path
    rw [resumed live w] at ok ⊢
    obtain ⟨hi,chain⟩ := path
    obtain ⟨eq,out,all⟩ := forward_pass co chain (by omega) ok
    exact ⟨eq.trans len,out,all⟩

theorem walk_link {steps : List Cache} (co : Coherent f)
    (ok : (walk cfg steps maximum target f).reason = none) :
    let z := walk cfg steps maximum target f
    z.steps.length = steps.length ∧ 0 < steps.length ∧
      ∃ pay out, Path z.steps 0 z.steps.length pay out ∧
        endpoints z.steps = some ⟨pay,out⟩ ∧ out ≠ 0 := by
  unfold walk at ok ⊢
  dsimp only at ok ⊢
  split at ok
  · contradiction
  next ne =>
    rw [if_neg ne]
    split at ok
    · contradiction
    next no =>
      rw [if_neg no]
      have pos : 0 < steps.length := by simpa [List.length_pos_iff] using ne
      obtain ⟨pay,seg⟩ := reverse_pass (s:=init cfg steps) (i:=steps.length)
        (budget:=target) (target:=target) (size:=steps.length) co
        ⟨rfl,Nat.le_refl _,.nil _ _⟩ (resume_live ok)
      obtain ⟨len,out,h⟩ := linked co seg ok
      exact ⟨len,pos,pay,out,h,cached h (by omega)⟩

end XRPL.StrandInvariant
