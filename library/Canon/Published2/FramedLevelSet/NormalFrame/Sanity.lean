import Canon.Lemmas.Links2.FramedLevelSet
import Canon.Published2.FramedLevelSet.NormalFrame
import Canon.Published2.NormalGaussMap.LevelSet
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tests for the normal framing of a regular level set

The derivative of the map takes the normal vectors of the framing back to the given vectors. For a
real function the normal vector is the gradient divided by the square of its length, a positive
multiple of the value of the Gauss map. On the unit sphere it is half of the point.
-/

namespace Published2.FramedLevelSet.NormalFrameSanity

open InnerProductSpace

open scoped Gradient

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The derivative takes the normal vector that belongs to a vector of the target to that vector. -/
theorem fderiv_normalFrame {f : V → W} {x : V} (h : Function.Surjective (fderiv ℝ f x)) (w : W) :
    fderiv ℝ f x (normalFrame f x h w : V) = w := by
  rw [← normalFrame_symm_apply h, LinearEquiv.symm_apply_apply]

/-- The vectors that belong to a basis of the target span the normal space. -/
theorem span_normalFrame {ι : Type*} {f : V → W} {x : V} (h : Function.Surjective (fderiv ℝ f x))
    (b : Module.Basis ι ℝ W) :
    Submodule.span ℝ (Set.range fun i => (normalFrame f x h (b i) : V)) = (fderiv ℝ f x).kerᗮ := by
  have h₁ := congrArg (Submodule.map (fderiv ℝ f x).kerᗮ.subtype)
    (b.map (normalFrame f x h)).span_eq
  rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at h₁

/-- For a real function the normal vector is the gradient divided by the square of its length. -/
theorem normalFrame_one [CompleteSpace V] {f : V → ℝ} {x : V}
    (h : Function.Surjective (fderiv ℝ f x)) :
    (normalFrame f x h 1 : V) = (‖∇ f x‖ ^ 2)⁻¹ • ∇ f x := by
  have hg : ∇ f x ∈ (fderiv ℝ f x).kerᗮ := fun v hv => by
    rw [real_inner_comm, inner_gradient_left]
    exact hv
  have h₀ : ∇ f x ≠ 0 := by
    obtain ⟨v, hv⟩ := h 1
    rintro h₀
    rw [← inner_gradient_left, h₀, inner_zero_left] at hv
    exact zero_ne_one hv
  have h₁ : normalFrame f x h 1 = ⟨(‖∇ f x‖ ^ 2)⁻¹ • ∇ f x, Submodule.smul_mem _ _ hg⟩ := by
    rw [← LinearEquiv.eq_symm_apply, normalFrame_symm_apply, map_smul, ← inner_gradient_left,
      real_inner_self_eq_norm_sq, smul_eq_mul, inv_mul_cancel₀]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 h₀)
  rw [h₁]

/-- The unit sphere is a level set of the square of the norm. At a point `x` of it the normal vector
that belongs to `1` is `x / 2`. -/
theorem normalFrame_sphere [CompleteSpace V] {x : V} (hx : ‖x‖ = 1) :
    ∃ h : Function.Surjective (fderiv ℝ (fun y : V => ‖y‖ ^ 2) x),
      (normalFrame (fun y : V => ‖y‖ ^ 2) x h 1 : V) = (2 : ℝ)⁻¹ • x := by
  have hg : ∇ (fun y : V => ‖y‖ ^ 2) x = (2 : ℝ) • x := by
    refine ext_inner_right ℝ fun v => ?_
    rw [inner_gradient_left, fderiv_norm_sq_apply, real_inner_smul_left]
    simp
  have hs : Function.Surjective (fderiv ℝ (fun y : V => ‖y‖ ^ 2) x) := fun w => ⟨(w / 2) • x, by
    rw [← inner_gradient_left, hg, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hx]
    ring⟩
  refine ⟨hs, (normalFrame_one hs).trans ?_⟩
  rw [hg, norm_smul, hx, smul_smul]
  norm_num

/-- For a real function the normal vector is a positive multiple of the value of the Gauss map. -/
theorem unitNormal_eq [CompleteSpace V] {f : V → ℝ} {a : ℝ} (h : ∀ x, f x = a → ∇ f x ≠ 0)
    (x : f ⁻¹' {a}) (h' : Function.Surjective (fderiv ℝ f x)) :
    (NormalGaussMap.unitNormal f h x : V) = ‖∇ f (x : V)‖ • (normalFrame f x h' 1 : V) := by
  have h₀ := norm_ne_zero_iff.2 (h x x.2)
  rw [normalFrame_one, smul_smul, NormalGaussMap.unitNormal]
  field_simp

end Published2.FramedLevelSet.NormalFrameSanity
