import Canon.RingTheory.Filtration.AssociatedGraded
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

namespace FreeGeneratingSetWidening

/-- An instance outside the source's case: `{X}` is a free generating set of the rational
function field `(ZMod 2)(X)` over the field `ZMod 2` with two elements.
See more: Berenstein–Zelevinsky, Quantum cluster algebras, Remark 2.2 (p. 4).
Catalogue: qt-def-free-generating-set. -/
theorem isFreeGeneratingSet_X_zmod_two :
    IsFreeGeneratingSet (ZMod 2) ({RatFunc.X} : Set (RatFunc (ZMod 2))) := by
  have hind : AlgebraicIndependent (ZMod 2)
      ((↑) : ({RatFunc.X} : Set (RatFunc (ZMod 2))) → RatFunc (ZMod 2)) :=
    algebraicIndependent_unique_type_iff.mpr RatFunc.transcendental_X
  have hgen : IntermediateField.adjoin (ZMod 2)
      ({RatFunc.X} : Set (RatFunc (ZMod 2))) = ⊤ := RatFunc.adjoin_X
  refine ⟨hind.isTranscendenceBasis_iff_isAlgebraic.mpr ?_, hgen⟩
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  refine ⟨fun e => ?_⟩
  have he : e ∈ IntermediateField.adjoin (ZMod 2)
      (Set.range ((↑) : ({RatFunc.X} : Set (RatFunc (ZMod 2))) → RatFunc (ZMod 2))) := by
    rw [Subtype.range_coe, hgen]; trivial
  exact isAlgebraic_algebraMap (⟨e, he⟩ : IntermediateField.adjoin (ZMod 2)
    (Set.range ((↑) : ({RatFunc.X} : Set (RatFunc (ZMod 2))) → RatFunc (ZMod 2))))

/-- The source's standing assumption `K = ℚ` fails at this
instance: the base field `ZMod 2` is not `ℚ`, not even up to isomorphism, since `1 + 1 = 0` in
`ZMod 2` and `1 + 1 ≠ 0` in `ℚ`.
See more: Berenstein–Zelevinsky, Quantum cluster algebras, Remark 2.2 (p. 4).
Catalogue: qt-def-free-generating-set. -/
theorem not_nonempty_ringEquiv_zmod_two_rat : ¬ Nonempty (ZMod 2 ≃+* ℚ) := by
  rintro ⟨e⟩
  have h := congrArg e (show (1 + 1 : ZMod 2) = 0 from rfl)
  rw [map_add, map_one, map_zero] at h
  norm_num at h

end FreeGeneratingSetWidening
