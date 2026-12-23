import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Values to avoid in general position

By Sard's theorem in equal dimensions the critical values of a map into a space of the same
dimension, and so all values of a map from a space of smaller dimension, form a null set; such
sets contain no non-empty open set.
-/

noncomputable section

open MeasureTheory Module Set

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The values of a differentiable map at points where the derivative is not onto form a null set,
if the source has at most the dimension of the target. -/
theorem null_image_of_not_surjective (hF : finrank ℝ F ≤ finrank ℝ E) (f : F → E) {s : Set F}
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hs : ∀ x ∈ s, ¬Function.Surjective (fderiv ℝ f x)) : μ (f '' s) = 0 := by
  obtain ⟨L, hL⟩ : ∃ L : E →L[ℝ] F, Function.Surjective L := by
    let e := (Module.finBasis ℝ E).equivFun
    let e' := (Module.finBasis ℝ F).equivFun
    exact ⟨(e'.symm.toLinearMap ∘ₗ LinearMap.funLeft ℝ ℝ (Fin.castLE hF) ∘ₗ
      e.toLinearMap).toContinuousLinearMap, e'.symm.surjective.comp
      ((LinearMap.funLeft_surjective_of_injective ℝ ℝ _ (Fin.castLE_injective hF)).comp
        e.surjective)⟩
  have hsub : f '' s ⊆ (f ∘ L) '' (L ⁻¹' s) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := hL x
    exact ⟨y, hx, rfl⟩
  refine measure_mono_null hsub (addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
    (f' := fun y => (fderiv ℝ f (L y)).comp L)
    (fun y hy => ((hf _ hy).hasFDerivAt.comp y L.hasFDerivAt).hasFDerivWithinAt) fun y hy => ?_)
  by_contra h
  refine hs _ hy (Function.Surjective.of_comp (g := L) ?_)
  exact LinearMap.injective_iff_surjective.1
    (LinearMap.ker_eq_bot.1 (not_not.1 fun hk => h (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hk)))

/-- The values of a differentiable map from a space of smaller dimension form a null set. -/
theorem null_image_of_finrank_lt (hF : finrank ℝ F < finrank ℝ E) (f : F → E) {s : Set F}
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) : μ (f '' s) = 0 :=
  null_image_of_not_surjective μ hF.le f hf fun _ _ h =>
    hF.not_ge (LinearMap.finrank_le_finrank_of_surjective (f := (fderiv ℝ f _).toLinearMap) h)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Outside a null set every non-empty open set has a point. -/
theorem exists_mem_notMem_of_null [MeasurableSpace E] (μ : Measure E) [μ.IsOpenPosMeasure]
    {U B : Set E} (hU : IsOpen U) (hne : U.Nonempty) (hB : μ B = 0) : ∃ v ∈ U, v ∉ B := by
  by_contra! h
  exact (hU.measure_pos μ hne).ne' (measure_mono_null h hB)

end Canon.Skein
