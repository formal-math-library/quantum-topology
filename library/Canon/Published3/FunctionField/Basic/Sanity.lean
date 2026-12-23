/-
Tests of function fields of one variable.
-/
import Canon.Published3.FunctionField.Basic
import Canon.Published3.FunctionField.TranscendenceDegree
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.NumberTheory.FunctionField

/-!
# Function fields of one variable, tested

The field of rational functions in one variable is a function field, and so are its finite
extensions, Mathlib's `FunctionField`.  A function field is the same as a finitely generated
extension of transcendence degree one, so no algebraic extension of `k` is one.
-/

namespace Published3.IsFunctionFieldSanity

universe u

open scoped IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The function fields of one variable are the finitely generated extensions of transcendence
degree one. -/
theorem iff_trdeg : IsFunctionField k K ↔ Algebra.EssFiniteType k K ∧ Algebra.trdeg k K = 1 :=
  isFunctionField_iff_trdeg

/-- The function fields are Mathlib's `FunctionField`: the finite extensions of the field of
rational functions in one variable. -/
theorem isFunctionField_iff_functionField : IsFunctionField k K ↔
    ∃ (_ : Algebra (RatFunc k) K) (_ : IsScalarTower k (RatFunc k) K), FunctionField k K := by
  constructor
  · rintro ⟨t, ht, hfin⟩
    let e := RatFunc.algEquivOfTranscendental t ht
    let f : RatFunc k →+* K := (algebraMap k⟮t⟯ K).comp e.toRingEquiv.toRingHom
    refine ⟨f.toAlgebra, ?_, ?_⟩
    · let _ := f.toAlgebra
      exact IsScalarTower.of_algebraMap_eq fun c =>
        (congrArg (algebraMap k⟮t⟯ K) (e.commutes c)).symm
    · exact RingHom.Finite.comp (RingHom.finite_algebraMap.2 hfin)
        (RingHom.Finite.of_surjective _ e.surjective)
  · rintro ⟨_, _, hfin⟩
    let t : K := algebraMap (RatFunc k) K RatFunc.X
    have ht : Transcendental k t :=
      (transcendental_algebraMap_iff (algebraMap (RatFunc k) K).injective).2
        RatFunc.transcendental_X
    have h : (algebraMap k⟮t⟯ K).comp
        (RatFunc.algEquivOfTranscendental t ht).toRingEquiv.toRingHom =
          algebraMap (RatFunc k) K := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k)) (RingHom.ext fun p => ?_)
      simpa [t] using Polynomial.aeval_algebraMap_apply K (RatFunc.X : RatFunc k) p
    have hf : (algebraMap (RatFunc k) K).Finite := RingHom.finite_algebraMap.2 hfin
    exact ⟨t, ht, RingHom.finite_algebraMap.1 (RingHom.Finite.of_comp_finite (h ▸ hf))⟩

/-- The field `ℂ(X)` is a function field of one variable over `ℂ`. -/
theorem ratFunc : IsFunctionField ℂ (RatFunc ℂ) :=
  isFunctionField_iff_functionField.2 ⟨inferInstance, inferInstance, inferInstance⟩

/-- A function field over a function field over `k` is not a function field of one variable over
`k`. -/
theorem not_isFunctionField_of_two {K : Type u} {L : Type u} [Field K] [Field L] [Algebra k K]
    [Algebra k L] [Algebra L K] [IsScalarTower k L K] (h₁ : IsFunctionField k L)
    (h₂ : IsFunctionField L K) : ¬ IsFunctionField k K := fun h => by
  have h3 := trdeg_add_eq k L (A := K)
  rw [(isFunctionField_iff_trdeg.1 h₁).2, (isFunctionField_iff_trdeg.1 h₂).2,
    (isFunctionField_iff_trdeg.1 h).2] at h3
  exact absurd h3 (by norm_num)

/-- The field `ℂ(X)(Y)` of rational functions in two variables is not one. -/
theorem not_ratFunc_two : ¬ IsFunctionField ℂ (RatFunc (RatFunc ℂ)) :=
  not_isFunctionField_of_two ratFunc (isFunctionField_iff_functionField.2
    ⟨inferInstance, inferInstance, inferInstance⟩)

/-- The field `ℂ` is not a function field over itself. -/
theorem not_complex : ¬ IsFunctionField ℂ ℂ :=
  fun ⟨t, ht, _⟩ => ht (Algebra.IsAlgebraic.isAlgebraic t)

end Published3.IsFunctionFieldSanity
