import Canon.Published2.TangentProjector
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the projector onto the tangent space of a Grassmannian

* It is a projector, and its image consists of the maps from the image of `p` to the kernel.
* For the first coordinate line of the plane it keeps the entry below the diagonal.
* Along a curve of idempotents the velocity is the sum of its projections to the tangent spaces at
  the image and at the kernel.
-/

namespace Published2.Grassmannian.Sanity

/-- The operator is a projector. -/
theorem tangentProjector_tangentProjector {R A : Type} [CommRing R] [Ring A] [Algebra R A] {p : A}
    (hp : p * p = p) (X : A) :
    tangentProjector R p (tangentProjector R p X) = tangentProjector R p X := by
  have h : (1 - p) * (1 - p) = 1 - p := by rw [sub_mul, one_mul, mul_sub, mul_one, hp, sub_self,
    sub_zero]
  change (1 - p) * ((1 - p) * (X * p) * p) = (1 - p) * (X * p)
  rw [← mul_assoc, ← mul_assoc, h, mul_assoc, mul_assoc, hp]

/-- The image consists of the maps from the image of `p` to the kernel of `p`. -/
theorem mem_range_tangentProjector {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {p : Module.End R V} (hp : p * p = p) (X : Module.End R V) :
    X ∈ LinearMap.range (tangentProjector R p) ↔ LinearMap.ker p ≤ LinearMap.ker X ∧
      LinearMap.range X ≤ LinearMap.ker p := by
  have hpp (v : V) : p (p v) = p v := LinearMap.congr_fun hp v
  constructor
  · rintro ⟨Y, rfl⟩
    refine ⟨fun v hv => ?_, ?_⟩
    · change Y (p v) - p (Y (p v)) = 0
      rw [LinearMap.mem_ker.1 hv, map_zero, map_zero, sub_zero]
    · rintro _ ⟨v, rfl⟩
      change p (Y (p v) - p (Y (p v))) = 0
      rw [map_sub, hpp, sub_self]
  · rintro ⟨h1, h2⟩
    refine ⟨X, LinearMap.ext fun v => ?_⟩
    change X (p v) - p (X (p v)) = X v
    have h3 : p (X (p v)) = 0 := h2 ⟨p v, rfl⟩
    have h4 : X (v - p v) = 0 := h1 (by rw [LinearMap.mem_ker, map_sub, hpp, sub_self])
    rw [h3, sub_zero, ← sub_eq_zero, ← map_sub, ← neg_sub, map_neg, h4, neg_zero]

/-- For a coordinate line of the plane the entry below the diagonal is kept. -/
theorem tangentProjector_line (a b c d : ℚ) :
    tangentProjector ℚ !![1, 0; 0, 0] !![a, b; c, d] = !![0, 0; c, 0] := by
  change (1 - !![1, 0; 0, 0]) * (!![a, b; c, d] * !![1, 0; 0, 0]) = !![0, 0; c, 0]
  rw [Matrix.one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The velocity of a curve of idempotents is the sum of its projections to the tangent spaces at
the image and at the kernel. -/
theorem tangentProjector_add_of_hasDerivAt {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {p : ℝ → A}
    (hp : ∀ t, p t * p t = p t) {t : ℝ} {v : A} (hv : HasDerivAt p v t) :
    tangentProjector ℝ (p t) v + tangentProjector ℝ (1 - p t) v = v := by
  have h : v * p t + p t * v = v := by
    have h := hv.mul hv
    rw [show p * p = p from funext hp] at h
    exact h.unique hv
  have h2 : p t * v * p t = 0 := by
    have h3 := congrArg (fun x => p t * x * p t) h
    simp only [mul_add, add_mul] at h3
    rw [← mul_assoc, mul_assoc (p t * v), hp, ← mul_assoc, hp] at h3
    simpa using h3
  change (1 - p t) * (v * p t) + (1 - (1 - p t)) * (v * (1 - p t)) = v
  rw [sub_sub_cancel, sub_mul, one_mul, mul_sub, mul_one, mul_sub, ← mul_assoc, h2, sub_zero,
    sub_zero, h]

end Published2.Grassmannian.Sanity
