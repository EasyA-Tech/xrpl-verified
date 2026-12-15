import BookTipWalk
import BookTipHistory

/-! Successive selected keys never decrease. The low quality word can
    be compared directly inside a single non-wrapping book interval. -/
namespace XRPL.BookTipRange
open BookTip
open BookTipBest (Located)
open BookTipHistory (hits)
open OfferBookKey (base directory)

def Single (b : Nat) (s : Cursor) :=
  b % 2^64 = 0 ∧ b ≤ s.book ∧ s.limit = (b + 2^64) % 2^256

def Marked (b : Nat) (s : Cursor) :=
  Single b s ∧ s.valid = true ∧ b + s.quality = s.book + 1 ∧
    0 < s.quality ∧ s.quality < 2^64

variable {s : Cursor} {v u : View} {k d i b : Nat}
  {p g : OfferCreate.Asset} {dom : Option Nat} {q : Nat}

theorem initial (p g : OfferCreate.Asset) (dom : Option Nat) :
    Single (base p g dom) (openBook p g dom) := by
  refine ⟨?_,Nat.le_refl _,rfl⟩
  rw [OfferBookKey.base_eq,Nat.mul_mod_left]

theorem end_wrap (one : Single b s) (edge : 2^256 ≤ b + 2^64) :
    (step s v).found = false ∧ (step s v).tried = [] := by
  obtain ⟨_,lo,endK⟩ := one
  have none : candidates s v = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k mem
    obtain ⟨_,left,right⟩ := eligible_iff.mp mem
    omega
  rw [step,none]
  exact ⟨rfl,rfl⟩

theorem within (one : Single b s) (mem : k ∈ candidates s v) :
    b + 2^64 < 2^256 ∧ 0 < k % 2^64 ∧ b + k % 2^64 = k := by
  obtain ⟨align,lo,endK⟩ := one
  obtain ⟨_,left,right⟩ := eligible_iff.mp mem
  omega

theorem candidate (hq : q < 2^64) :
    directory p g dom q ∈ candidates (openBook p g dom) v ↔
      directory p g dom q ∈ v.keys ∧ 0 < q ∧ base p g dom + 2^64 < 2^256 := by
  rw [eligible_iff,(OfferBookKey.quality hq).1]
  change _ ∧ base p g dom < _ ∧ _ < (base p g dom + 2^64) % 2^256 ↔ _
  constructor <;> rintro ⟨mem,left,right⟩ <;> exact ⟨mem,by omega,by omega⟩

theorem move (h : (step s v).found = true) :
    s.book ≤ (step s v).tip.book ∧ (step s v).tip.limit = s.limit := by
  obtain ⟨xs,k,ys,d,i,eq,_,_,out⟩ := BookTipWalk.success h
  have lo := (eligible_iff.mp (show k ∈ candidates s v by simp [eq])).2.1
  rw [out]
  exact ⟨by change s.book ≤ k - 1; omega,rfl⟩

theorem selected (one : Single b s) (h : (step s v).found = true) :
    Marked b (step s v).tip := by
  obtain ⟨xs,k,ys,d,i,eq,_,_,out⟩ := BookTipWalk.success h
  have mem : k ∈ candidates s v := by simp [eq]
  obtain ⟨_,pos,quality⟩ := within one mem
  have lo := (eligible_iff.mp mem).2.1
  obtain ⟨a,l,e⟩ := one
  rw [out]
  change (b % 2^64 = 0 ∧ b ≤ k-1 ∧ s.limit = (b + 2^64) % 2^256) ∧
      true = true ∧ b + k % 2^64 = k - 1 + 1 ∧ 0 < k % 2^64 ∧ k % 2^64 < 2^64
  exact ⟨⟨a,by omega,e⟩,rfl,by omega,pos,Nat.mod_lt _ (by decide)⟩

theorem continuation (prev : Located s v k d i) (sorted : Sorted u)
    (retained : k ∈ u.keys) (existsHere : BookTip.Nonempty u k) :
    ∃ a j, Located (step s v).tip u k a j := by
  obtain ⟨lo,hi,_,book,limit,_⟩ := BookTipBest.selected prev
  have same : k ∈ candidates (step s v).tip u :=
    eligible_iff.mpr ⟨retained,by omega,by omega⟩
  have hit := BookTipBest.found_iff.mpr ⟨k,same,existsHere⟩
  obtain ⟨x,a,j,out⟩ := BookTipBest.best sorted hit
  have upper := out.1.2.2 k same existsHere
  have lower := (eligible_iff.mp out.1.1).2.1
  have eq : x = k := by omega
  subst x
  exact ⟨a,j,out⟩

theorem worse {a d' i' : Nat} (prev : Located s v k d i)
    (next : Located (step s v).tip u a d' i')
    (gone : k ∉ u.keys ∨ ¬ BookTip.Nonempty u k) : k < a := by
  obtain ⟨_,_,_,book,_⟩ := BookTipBest.selected prev
  obtain ⟨mem,left,_⟩ := eligible_iff.mp next.1.1
  have ne : k ≠ a := by
    rintro rfl
    exact gone.elim (fun h => h mem) (fun h => h ⟨d',i',next.1.2.1⟩)
  omega

theorem history (one : Single b s) (vs : List View) :
    ∀ c ∈ hits s vs, Marked b c ∧ s.book ≤ c.book := by
  induction vs generalizing s with
  | nil => simp [BookTipHistory.hits_nil]
  | cons v vs ih =>
    cases h : (step s v).found
    · simp [BookTipHistory.miss h]
    · rw [BookTipHistory.hit h,List.forall_mem_cons]
      have marked := selected one h
      have forward := (move h).1
      refine ⟨⟨marked,forward⟩,?_⟩
      intro c mem
      obtain ⟨good,later⟩ := ih marked.1 c mem
      exact ⟨good,Nat.le_trans forward later⟩

theorem nondecreasing (one : Single b s) (vs : List View) :
    (hits s vs).Pairwise (fun a c => a.quality ≤ c.quality) := by
  induction vs generalizing s with
  | nil => simp [BookTipHistory.hits_nil]
  | cons v vs ih =>
    cases h : (step s v).found
    · simp [BookTipHistory.miss h]
    · rw [BookTipHistory.hit h,List.pairwise_cons]
      have marked := selected one h
      refine ⟨?_,ih marked.1⟩
      intro c mem
      obtain ⟨good,later⟩ := history marked.1 vs c mem
      have first := marked.2.2.1
      have second := good.2.2.1
      omega

end XRPL.BookTipRange
