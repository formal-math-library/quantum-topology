/-
The map from the three-sphere to the two-sphere whose fibres are torus knots.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Seifert fibrations of the three-sphere

The three-sphere is the unit sphere of `ℝ⁴ = ℂ²`: a point `x = (x₀, x₁, x₂, x₃)` has the complex
coordinates `u = x₀ + i x₁` and `v = x₂ + i x₃`.

## Main definition

* `Published3.Seifert.sphereOrbitMap a b`: the map `S³ → S²` that identifies the points of each
  orbit of the circle action with the weights `a` and `b`.
-/

noncomputable section

namespace Published3.Seifert

open Metric

/-- The horizontal coordinate `2 |u| |v| (u / |u|) ^ b (v / |v|) ^ (-a)` of the image of the point
`(u, v)` in the space `ℂ × ℝ`. It is `0` if `u = 0` or `v = 0`. -/
def orbitPhase (a b : ℤ) (u v : ℂ) : ℂ :=
  (2 * ‖u‖ * ‖v‖ : ℝ) * (u / ‖u‖) ^ b * (v / ‖v‖) ^ (-a)

theorem norm_orbitPhase (a b : ℤ) (u v : ℂ) : ‖orbitPhase a b u v‖ = 2 * ‖u‖ * ‖v‖ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [orbitPhase]
  rcases eq_or_ne v 0 with rfl | hv
  · simp [orbitPhase]
  simp [orbitPhase, hu, hv]

/-- The complex coordinates `u` and `v` of a point of the three-sphere satisfy
`|u| ^ 2 + |v| ^ 2 = 1`. -/
theorem norm_sq_add_norm_sq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ ^ 2 + ‖(⟨x.1 2, x.1 3⟩ : ℂ)‖ ^ 2 = 1 := by
  have h := mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at h
  simpa [Complex.sq_norm, Complex.normSq_apply, ← sq, add_assoc] using h

/-- The **orbit map** `S³ → S²` of the circle action `θ • (u, v) = (θ ^ a u, θ ^ b v)` on the unit
sphere of `ℂ²`, for coprime weights `a` and `b` different from `0`.  With `S²` in `ℂ × ℝ`, the point
`(u, v)` goes to `(2 |u| |v| (u / |u|) ^ b (v / |v|) ^ (-a), |u|² - |v|²)`.

The fibres of this map are the orbits: the circles `v = 0` and `u = 0`, where the action is not
free if `|a| > 1` or `|b| > 1`, and torus knots of type `(a, b)`.  So it is the projection of a
Seifert fibration of `S³`; for `a = b = 1` it is the Hopf map.

See more: standard textbooks
Convention: the space of orbits is identified with `S²` by the argument of `u ^ b v ^ (-a)` and the height `|u|² - |v|²`; the formula is kept for all integers `a` and `b`. -/
def sphereOrbitMap (a b : ℤ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  let u : ℂ := ⟨x.1 0, x.1 1⟩
  let v : ℂ := ⟨x.1 2, x.1 3⟩
  ⟨!₂[(orbitPhase a b u v).re, (orbitPhase a b u v).im, ‖u‖ ^ 2 - ‖v‖ ^ 2], by
    have h1 : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1 := norm_sq_add_norm_sq x
    have h2 : (orbitPhase a b u v).re ^ 2 + (orbitPhase a b u v).im ^ 2 =
        (2 * ‖u‖ * ‖v‖) ^ 2 := by
      rw [← norm_orbitPhase a b, Complex.sq_norm, Complex.normSq_apply, sq, sq]
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    change (orbitPhase a b u v).re ^ 2 + (orbitPhase a b u v).im ^ 2 + (‖u‖ ^ 2 - ‖v‖ ^ 2) ^ 2 = 1
    linear_combination h2 + (‖u‖ ^ 2 + ‖v‖ ^ 2 + 1) * h1⟩

end Published3.Seifert

end
