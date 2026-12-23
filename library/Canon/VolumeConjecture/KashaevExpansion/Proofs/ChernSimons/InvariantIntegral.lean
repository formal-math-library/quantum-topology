/-
Integrals of invariant functions over fundamental domains of discrete groups of isometries.
-/
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Coordinates
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Transfer

/-!
# Integrals of invariant densities

A density in the coordinates `(z, t)` is read as the function `t³ ω` against the hyperbolic
volume.  An invariant function has one integral over all fundamental domains, it is integrable
when it is continuous and vanishes off the translates of a compact set, and the integral of a sum
of translates over a fundamental domain is the integral over the space.

## Main definitions

* `VolumeConjecture.Expansion.hyperbolicDensity`: the function of a density.

## Main results

* `VolumeConjecture.Expansion.setIntegral_image_coords`
* `VolumeConjecture.Expansion.integrableOn_of_invariant`
* `VolumeConjecture.Expansion.setIntegral_tsum_smul`
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A density in coordinates as a function against the hyperbolic volume. -/
def hyperbolicDensity (ω : ℂ × ℝ → E) (p : UpperHalfSpace) : E :=
  p.t ^ 3 • ω (coords p)

/-- The integral of a density over the coordinates of a set is the hyperbolic integral of its
function over the set. -/
theorem setIntegral_image_coords (ω : ℂ × ℝ → E) {F : Set UpperHalfSpace}
    (hF : NullMeasurableSet F volume) :
    ∫ y in coords '' F, ω y = ∫ p in F, hyperbolicDensity ω p := by
  obtain ⟨F', -, hF', hae⟩ := hF.exists_measurable_superset_ae_eq
  have hI : MeasurableSet (coords '' F') :=
    measurableEmbedding_coords.measurableSet_image.2 hF'
  have hpos : ∀ s : Set UpperHalfSpace, coords '' s ⊆ {y : ℂ × ℝ | 0 < y.2} := by
    rintro s _ ⟨p, -, rfl⟩
    exact p.t_pos
  have hnull : ∀ s : Set UpperHalfSpace, volume s = 0 →
      (volume : Measure (ℂ × ℝ)) (coords '' s) = 0 := fun s hs => by
    rw [volume_eq_withDensity, withDensity_apply_eq_zero (by fun_prop)] at hs
    refine measure_mono_null (fun y hy => mem_inter ?_ hy) hs
    have h0 : 0 < y.2 := hpos s hy
    simp only [mem_ofPred_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have himg : coords '' F =ᵐ[(volume : Measure (ℂ × ℝ))] coords '' F' := by
    rw [ae_eq_set, ← image_sdiff coords_injective, ← image_sdiff coords_injective]
    exact ⟨hnull _ (ae_eq_set.1 hae).2, hnull _ (ae_eq_set.1 hae).1⟩
  rw [setIntegral_congr_set himg, ← setIntegral_congr_set hae,
    ← integral_indicator hF', ← integral_indicator hI,
    show F'.indicator (hyperbolicDensity ω) = fun p => (coords '' F').indicator
      (fun y => y.2 ^ 3 • ω y) (coords p) from funext fun p => by
        by_cases hp : p ∈ F'
        · rw [indicator_of_mem hp, indicator_of_mem (mem_image_of_mem _ hp)]
          rfl
        · rw [indicator_of_notMem hp, indicator_of_notMem fun h =>
            hp ((coords_injective.mem_set_image).1 h)],
    SpineCalculus.InfinitesimalRigidity.integral_comp_coords,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      simp [indicator_of_notMem fun hm => hy (hpos F' hm)]]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ coords '' F'
  · have : y.2 ≠ 0 := ne_of_gt (hpos F' hy)
    simp [indicator_of_mem hy, smul_smul, this]
  · simp [indicator_of_notMem hy]

/-- The group of a complete structure is countable. -/
theorem countable_group {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) :
    Countable S.Γ :=
  (SpineCalculus.InfinitesimalRigidity.exists_isUnfolding S).choose_spec.countable

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- The action of a group of isometries preserves the hyperbolic volume. -/
theorem smulInvariantMeasure_subgroup :
    SMulInvariantMeasure Γ UpperHalfSpace (volume : Measure UpperHalfSpace) :=
  ⟨fun γ _ hs => (measurePreserving_isometryEquiv γ.1).measure_preimage hs.nullMeasurableSet⟩

/-- The action of a group of isometries is measurable. -/
theorem measurableConstSMul_subgroup : MeasurableConstSMul Γ UpperHalfSpace :=
  ⟨fun γ => γ.1.continuous.measurable⟩

variable [Countable Γ] {F : Set UpperHalfSpace}

omit [NormedSpace ℝ E] in
/-- An invariant continuous function that vanishes off the translates of a compact set is
integrable over every fundamental domain. -/
theorem integrableOn_of_invariant (hF : IsFundamentalDomain Γ F volume) {f : UpperHalfSpace → E}
    (hf : Continuous f) (hinv : ∀ (γ : Γ) p, f (γ • p) = f p) {K : Set UpperHalfSpace}
    (hK : IsCompact K) (hsupp : ∀ p, (∀ γ : Γ, γ • p ∉ K) → f p = 0) :
    IntegrableOn f F := by
  have := smulInvariantMeasure_subgroup (Γ := Γ)
  have := measurableConstSMul_subgroup (Γ := Γ)
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  have hle : ∀ p, ‖f p‖ₑ ≤ ∑' γ : Γ, K.indicator (fun q => ‖f q‖ₑ) (γ • p) := fun p => by
    by_cases hp : ∃ γ : Γ, γ • p ∈ K
    · obtain ⟨γ, hγ⟩ := hp
      exact le_of_eq_of_le (by rw [indicator_of_mem hγ, hinv]) (ENNReal.le_tsum γ)
    · simp [hsupp p (not_exists.1 hp)]
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  rw [lintegral_tsum (f := fun (γ : Γ) p => K.indicator (fun q => ‖f q‖ₑ) (γ • p)) fun γ =>
      ((hf.enorm.measurable.indicator hK.measurableSet).comp
        γ.1.continuous.measurable).aemeasurable,
    ← hF.lintegral_eq_tsum'' fun q => K.indicator (fun q => ‖f q‖ₑ) q,
    lintegral_indicator hK.measurableSet]
  exact (hf.continuousOn.integrableOn_compact hK).2

/-- **Unfolding**: the integral over a fundamental domain of the sum of the translates of a
continuous function of compact support is its integral over the space. -/
theorem setIntegral_tsum_smul (hF : IsFundamentalDomain Γ F volume) {f : UpperHalfSpace → E}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    ∫ p in F, ∑' γ : Γ, f (γ • p) = ∫ p, f p := by
  have := smulInvariantMeasure_subgroup (Γ := Γ)
  have := measurableConstSMul_subgroup (Γ := Γ)
  have hi : Integrable f := hf.integrable_of_hasCompactSupport hc
  rw [hF.integral_eq_tsum'' f hi]
  refine integral_tsum (fun γ => (hf.comp γ.1.continuous).aestronglyMeasurable) ?_
  rw [← hF.lintegral_eq_tsum'' fun p => ‖f p‖ₑ]
  exact hi.2.ne

end VolumeConjecture.Expansion

end
