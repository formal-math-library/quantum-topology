import Mathlib.Analysis.Normed.Module.Basic

/-!
# Pressing one homogeneous gauge onto another along rays

For two continuous functions that are positively homogeneous and positive off the origin, the
map along the rays which carries the levels of the first onto those of the second.

## Main definitions

* `Canon.rayPress`

## Main results

* `Canon.rayPress_rayPress`, `Canon.continuous_rayPress`
-/

noncomputable section

open Filter Topology Function

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}

/-- The point on the ray of `p` at which `g` is `f p`. -/
def rayPress (f g : E → ℝ) (p : E) : E := (f p / g p) • p

/-- At a point where the two agree the press does nothing. -/
theorem rayPress_eq_self {p : E} (hg : p ≠ 0 → 0 < g p) (h : f p = g p) : rayPress f g p = p := by
  by_cases hp : p = 0
  · simp [rayPress, hp]
  · rw [rayPress, h, div_self (hg hp).ne', one_smul]

/-- The press carries the levels of `f` to those of `g`. -/
theorem apply_rayPress (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hf : ∀ p ≠ 0, 0 < f p)
    (hg : ∀ p ≠ 0, 0 < g p) (hgs : ∀ c, 0 ≤ c → ∀ p, g (c • p) = c * g p) (p : E) :
    g (rayPress f g p) = f p := by
  by_cases hp : p = 0
  · simp [rayPress, hp, hf0, hg0]
  · rw [rayPress, hgs _ (div_nonneg (hf p hp).le (hg p hp).le), div_mul_cancel₀ _ (hg p hp).ne']

/-- The press back undoes the press. -/
theorem rayPress_rayPress (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hf : ∀ p ≠ 0, 0 < f p)
    (hg : ∀ p ≠ 0, 0 < g p) (hfs : ∀ c, 0 ≤ c → ∀ p, f (c • p) = c * f p)
    (hgs : ∀ c, 0 ≤ c → ∀ p, g (c • p) = c * g p) (p : E) :
    rayPress g f (rayPress f g p) = p := by
  by_cases hp : p = 0
  · simp [rayPress, hp]
  · have h1 := (hf p hp).ne'
    have h2 := (hg p hp).ne'
    rw [rayPress, apply_rayPress hf0 hg0 hf hg hgs, rayPress,
      hfs _ (div_nonneg (hf p hp).le (hg p hp).le), smul_smul]
    rw [show f p / (f p / g p * f p) * (f p / g p) = 1 by field_simp, one_smul]

/-- The press is continuous when the first function is bounded by a multiple of the second. -/
theorem continuous_rayPress (hfc : Continuous f) (hgc : Continuous g) (hf : ∀ p ≠ 0, 0 < f p)
    (hg : ∀ p ≠ 0, 0 < g p) {C : ℝ} (hC : ∀ p, f p ≤ C * g p) : Continuous (rayPress f g) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p = 0
  · subst hp
    rw [ContinuousAt, show rayPress f g (0 : E) = 0 from smul_zero _]
    refine squeeze_zero_norm (a := fun p : E => |C| * ‖p‖) (fun p => ?_)
      (by simpa using (tendsto_norm_zero (E := E)).const_mul |C|)
    by_cases hp : p = 0
    · simp [rayPress, hp]
    rw [rayPress, norm_smul, Real.norm_of_nonneg (div_nonneg (hf p hp).le (hg p hp).le)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [div_le_iff₀ (hg p hp)]
    exact (hC p).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (hg p hp).le)
  · exact ((hfc.continuousAt.div hgc.continuousAt (hg p hp).ne').smul continuousAt_id)

end Canon

end
