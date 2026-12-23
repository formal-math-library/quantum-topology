/-
Tests for the variations of a closed curve.
-/
import Canon.Published3.Geometry.ClosedVariation
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Tests for `Published3.IsClosedVariation` and `Published3.variationField`

Every periodic vector field along a closed curve of a vector space is the field of a variation.  The
field of a variation is periodic, and a smooth map carries a variation to a variation and its field
to the image of the field.
-/

namespace Published3.ClosedVariationSanity

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Property. In a vector space the variation field is the derivative in the parameter of the
family. -/
theorem variationField_eq_deriv (f : ℝ → ℝ → F) (t : ℝ) :
    variationField 𝓘(ℝ, F) f t = deriv (fun s => f s t) 0 :=
  congrArg (fun L : ℝ →L[ℝ] F => L 1) mfderiv_eq_fderiv

/-- Example. A closed curve `c` of a vector space and a periodic vector field `v` along it give the
variation `c + s v`, and `v` is its field. -/
theorem isClosedVariation_add_smul {k : ℕ∞ω} {a : ℝ} (ha : 0 < a) {c v : ℝ → F}
    (hc : ContDiff ℝ k c) (hv : ContDiff ℝ k v) (hca : Function.Periodic c a)
    (hva : Function.Periodic v a) :
    IsClosedVariation 𝓘(ℝ, F) k a c (fun s t => c t + s • v t) ∧
      ∀ t, variationField 𝓘(ℝ, F) (fun s t => c t + s • v t) t = v t := by
  refine ⟨⟨ha, by simp, 1, one_pos, fun s _ t => by simp only [hca t, hva t], ?_⟩, fun t => ?_⟩
  · have h : ContDiff ℝ k (Function.uncurry fun s t : ℝ => c t + s • v t) :=
      (hc.comp contDiff_snd).add (contDiff_fst.smul (hv.comp contDiff_snd))
    exact h.contMDiff.contMDiffOn
  · refine (variationField_eq_deriv _ t).trans ?_
    exact (((hasDerivAt_id (0 : ℝ)).smul_const (v t)).const_add (c t)).deriv.trans (one_smul ℝ _)

/-- Value. The circles of radius `1 + s` are a variation of the unit circle, and its field is the
outward unit normal. -/
theorem isClosedVariation_circleMap :
    IsClosedVariation 𝓘(ℝ, ℂ) ∞ (2 * Real.pi) (circleMap 0 1) (fun s => circleMap 0 (1 + s)) ∧
      ∀ t, variationField 𝓘(ℝ, ℂ) (fun s => circleMap 0 (1 + s)) t = circleMap 0 1 t := by
  have e : (fun s => circleMap 0 (1 + s)) = fun s t => circleMap 0 1 t + s • circleMap 0 1 t := by
    ext s t
    simp [circleMap, add_mul]
  rw [e]
  have h : ContDiff ℝ ∞ (circleMap 0 1) :=
    contDiff_const.add (contDiff_const.mul (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)
  exact isClosedVariation_add_smul Real.two_pi_pos h h (periodic_circleMap 0 1)
    (periodic_circleMap 0 1)

/-- Property. The variation field of a variation through closed curves is periodic. -/
theorem variationField_add_period {k : ℕ∞ω} {a : ℝ} {c : ℝ → F} {f : ℝ → ℝ → F}
    (h : IsClosedVariation 𝓘(ℝ, F) k a c f) (t : ℝ) :
    @Eq F (variationField 𝓘(ℝ, F) f (t + a)) (variationField 𝓘(ℝ, F) f t) := by
  obtain ⟨ε, hε, hp, -⟩ := h.exists_contMDiffOn
  have h1 (t : ℝ) : @Eq F (variationField 𝓘(ℝ, F) f t) (deriv (fun s => f s t) 0) :=
    variationField_eq_deriv f t
  rw [h1, h1]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hε) hε] with s hs using hp s hs t

/-- Property. A smooth map carries a variation to a variation. -/
theorem IsClosedVariation.map {k : ℕ∞ω} {a : ℝ} {c : ℝ → M} {f : ℝ → ℝ → M}
    (h : IsClosedVariation I k a c f) {g : M → M'} (hg : ContMDiff I I' k g) :
    IsClosedVariation I' k a (g ∘ c) (fun s => g ∘ f s) := by
  obtain ⟨ε, hε, hp, hf⟩ := h.exists_contMDiffOn
  exact ⟨h.period_pos, by rw [h.zero], ε, hε, fun s hs t => congrArg g (hp s hs t),
    hg.comp_contMDiffOn hf⟩

/-- The members of a variation depend differentiably on the parameter of the family. -/
theorem mdifferentiableAt {k : ℕ∞ω} {a : ℝ} {c : ℝ → M} {f : ℝ → ℝ → M}
    (h : IsClosedVariation I k a c f) (hk : k ≠ 0) (t : ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s => f s t) 0 := by
  obtain ⟨ε, hε, -, hf⟩ := h.exists_contMDiffOn
  have hm : Set.Ioo (-ε) ε ×ˢ Set.univ ∈ nhds ((0 : ℝ), t) :=
    prod_mem_nhds (Ioo_mem_nhds (neg_lt_zero.2 hε) hε) Filter.univ_mem
  have h1 := (hf.contMDiffAt hm).mdifferentiableAt hk
  have h2 : DifferentiableAt ℝ (fun s : ℝ => (s, t)) 0 := by fun_prop
  exact h1.comp (0 : ℝ) h2.mdifferentiableAt

/-- Property. The field of the image of a variation under a smooth map is the image of the field. -/
theorem variationField_map {k : ℕ∞ω} {a : ℝ} {c : ℝ → M} {f : ℝ → ℝ → M}
    (h : IsClosedVariation I k a c f) (hk : k ≠ 0) {g : M → M'} (hg : ContMDiff I I' k g) (t : ℝ) :
    variationField I' (fun s => g ∘ f s) t = mfderiv I I' g (f 0 t) (variationField I f t) := by
  have := mfderiv_comp (0 : ℝ) ((hg (f 0 t)).mdifferentiableAt hk) (mdifferentiableAt h hk t)
  exact congrArg (fun L => L (1 : ℝ)) this

/-- Non-example. The family of points `|s|` of the line is not differentiable in `s`, so it is no
variation of the constant curve. -/
theorem not_isClosedVariation_abs :
    ¬ IsClosedVariation 𝓘(ℝ, ℝ) 1 1 (fun _ => 0) (fun s _ => |s|) := fun h =>
  not_differentiableAt_abs_zero (mdifferentiableAt_iff_differentiableAt.1
    (mdifferentiableAt h one_ne_zero 0))

/-- Non-example. The family `s t` consists of curves that do not close up, so it is no variation of
the constant curve through closed curves. -/
theorem not_isClosedVariation_mul :
    ¬ IsClosedVariation 𝓘(ℝ, ℝ) 1 1 (fun _ => 0) (fun s t => s * t) := by
  intro h
  obtain ⟨ε, hε, hp, -⟩ := h.exists_contMDiffOn
  have := hp (ε / 2) ⟨by linarith, by linarith⟩ 0
  norm_num at this
  exact hε.ne' this

/-- Non-example. A line that never closes up is not a closed curve of period `0`. -/
theorem not_isClosedVariation_period_zero :
    ¬ IsClosedVariation 𝓘(ℝ, ℝ) 1 0 (fun t => t) (fun _ t => t) := fun h =>
  lt_irrefl _ h.period_pos

/-- Non-example. A family is a variation only of its first curve. -/
theorem not_isClosedVariation_of_ne :
    ¬ IsClosedVariation 𝓘(ℝ, ℝ) 1 1 (fun _ => 1) (fun s _ => s) := fun h => by
  simpa using congrFun h.zero 0

end Published3.ClosedVariationSanity
