import PoolSwapSequence
import PoolSwapExamples

namespace XRPL.PoolSwapSequenceExamples
open PoolSwapSequence PoolSwapCertified

theorem paid : Steps .xrp .mpt ⟨1000,1000⟩ ⟨1002,1000⟩ [1000,1000] := by
  have f := PoolSwapExamples.charged .large320
  have g := PoolSwapExamples.charged .large330
  exact .add (u := ⟨1100,910⟩)
    (.left (.trade (s := .large320) (x := 100) (y := 90) (.inl rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) f.1))
    (.add (u := ⟨1002,1000⟩)
      (.right (.trade (s := .large330) (a := 910) (b := 1100) (x := 90) (y := 98)
        (.inr rfl) (by decide) (by decide) (by decide) (by decide) (by decide) g.2.1))
      (.empty _))

theorem free : Steps .xrp .mpt ⟨1000,1000⟩ ⟨1000,1000⟩ [0,0] := by
  have f := PoolSwapExamples.free .large330
  exact .add (u := ⟨1250,800⟩)
    (.left (.trade (s := .large330) (x := 250) (y := 200) (.inr rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) f.1))
    (.add (u := ⟨1000,1000⟩)
      (.right (.trade (s := .large330) (a := 800) (b := 1250) (x := 200) (y := 250)
        (.inr rfl) (by decide) (by decide) (by decide) (by decide) (by decide) f.2.1))
      (.empty _))

theorem tiny : Steps .xrp .mpt ⟨1000,1000⟩ ⟨1001,1000⟩ [0] :=
  .add (.left (.trade (s := .large330) (x := 1) (y := 0) (.inr rfl) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel))) (.empty _)

end XRPL.PoolSwapSequenceExamples
