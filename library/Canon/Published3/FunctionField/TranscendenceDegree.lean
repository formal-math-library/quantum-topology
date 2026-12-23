/-
Function fields of one variable and transcendence degrees.
-/
import Canon.Published3.FunctionField.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Function fields of one variable and transcendence degrees

A function field of one variable is the same as a finitely generated extension of transcendence
degree one, and it has finite degree over `k(t)` for every transcendental element `t`.

## Main results

* `Published3.isFunctionField_iff_trdeg`: the function fields have transcendence degree one.
* `Published3.IsFunctionField.finiteDimensional_adjoin`: the degree over `k(t)` is finite.
-/

namespace Published3

open scoped IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- An extension of transcendence degree one which is finitely generated has finite degree over
`k(t)` for every transcendental element `t`. -/
theorem finiteDimensional_adjoin_of_trdeg_eq_one [Algebra.EssFiniteType k K]
    (h : Algebra.trdeg k K = 1) {t : K} (ht : Transcendental k t) : FiniteDimensional k⟮t⟯ K := by
  have hb : IsTranscendenceBasis k fun _ : Unit => t :=
    (algebraicIndependent_unique_type_iff.2 ht).isTranscendenceBasis_of_lift_trdeg_le_of_finite
      (by simp [h])
  have := hb.isAlgebraic_field
  rw [Set.range_const] at this
  have : Algebra.EssFiniteType k⟮t⟯ K := Algebra.EssFiniteType.of_comp k k⟮t⟯ K
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

/-- The function fields of one variable are the finitely generated extensions of transcendence
degree one. -/
theorem isFunctionField_iff_trdeg :
    IsFunctionField k K ↔ Algebra.EssFiniteType k K ∧ Algebra.trdeg k K = 1 := by
  constructor
  · rintro ⟨t, ht, hfin⟩
    have : Algebra.EssFiniteType k k⟮t⟯ :=
      IntermediateField.essFiniteType_iff.2
        (IntermediateField.fg_adjoin_of_finite (Set.finite_singleton t))
    refine ⟨Algebra.EssFiniteType.comp k k⟮t⟯ K, ?_⟩
    have hb : IsTranscendenceBasis k fun _ : Unit => t := by
      rw [(algebraicIndependent_unique_type_iff.2 ht).isTranscendenceBasis_iff_isAlgebraic,
        Set.range_const, ← IntermediateField.isAlgebraic_adjoin_iff_top]
      infer_instance
    simpa using hb.lift_cardinalMk_eq_trdeg.symm
  · rintro ⟨hfin, h⟩
    obtain ⟨t, ht⟩ := trdeg_ne_zero_iff.1 (h.trans_ne one_ne_zero)
    exact ⟨t, ht, finiteDimensional_adjoin_of_trdeg_eq_one h ht⟩

/-- A function field of one variable has finite degree over `k(t)` for every transcendental
element `t`. -/
theorem IsFunctionField.finiteDimensional_adjoin [h : IsFunctionField k K] {t : K}
    (ht : Transcendental k t) : FiniteDimensional k⟮t⟯ K := by
  have h := isFunctionField_iff_trdeg.1 h
  have := h.1
  exact finiteDimensional_adjoin_of_trdeg_eq_one h.2 ht

end Published3
