/-
Tests for the holomorphic differentials of a hyperelliptic surface.
-/
import Canon.Lemmas.Links2.Hyperelliptic.Genus

/-!
# Tests for `Published2.Hyperelliptic.differential`

The differentials `A(x) dx / y`, for the polynomials `A` of degree less than the genus `g`, are
holomorphic on the whole surface, and every holomorphic differential is one of them, for exactly one
`A`.  At a point of the affine curve the differential times `y` is `A(x) dx`, and times `p'(x)` it
is `2 A(x) dy`.  Its value at a point at infinity depends on the coefficient of degree `g - 1` of
`A`.  On the plane `y ^ 2 = x`, with the coordinates `x = t ^ 2` and `y = t`, the differential
`A(x) dx / y` is `2 A(t ^ 2) dt`.
-/

namespace Published2.Hyperelliptic.DifferentialSanity

open Polynomial Manifold TopologicalRecursion

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {E : Equation g} {U V : Set S} {x y u v : S → ℂ}

/-- The differential `A(x) dx / y` is holomorphic on the whole surface. -/
theorem isHolomorphicForm (h : IsModel E U V x y u v) (A : degreeLT ℂ g) :
    IsHolomorphicForm (differential h A) :=
  h.isHolomorphicForm_differential A

/-- Every holomorphic differential is `A(x) dx / y` for exactly one polynomial `A` of degree less
than the genus. -/
theorem existsUnique_eq (h : IsModel E U V x y u v) {η : S → ℂ} (hη : IsHolomorphicForm η) :
    ∃! A : degreeLT ℂ g, η = differential h A :=
  h.existsUnique_eq_differential hη

/-- On the affine curve the differential times `y` is `A(x) dx`, and times `p'(x)` it is
`2 A(x) dy`. -/
theorem mul_of_mem (h : IsModel E U V x y u v) (A : degreeLT ℂ g) {z : S} (hz : z ∈ U) :
    differential h A z * y z = A.1.eval (x z) * deriv (x ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) ∧
      differential h A z * E.1.derivative.eval (x z) =
        2 * A.1.eval (x z) * deriv (y ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) := by
  rw [differential, if_pos hz]
  exact h.affine.pieceCoeff_mul A.1 hz

/-- At a point at infinity, where `u = 0`, let `a` be the coefficient of degree `g - 1` of `A`.  The
differential times `v` is `-a du`, and times the derivative `q'(0)` of the polynomial with
`v ^ 2 = q(u)` it is `-2 a dv`. -/
theorem mul_of_eq_zero (h : IsModel E U V x y u v) (A : degreeLT ℂ g) {z : S} (hz : z ∈ V)
    (hu : u z = 0) :
    differential h A z * v z =
        -A.1.coeff (g - 1) * deriv (u ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) ∧
      differential h A z * E.atInfinity.1.derivative.eval 0 =
        -2 * A.1.coeff (g - 1) * deriv (v ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) := by
  have h₁ := h.infinity.pieceCoeff_mul (A.1.reflect (g - 1)) hz
  rw [hu, ← coeff_zero_eq_eval_zero (A.1.reflect _), coeff_reflect, revAt_zero] at h₁
  rw [h.differential_of_mem A hz]
  exact ⟨by linear_combination -h₁.1, by linear_combination -h₁.2⟩

/-- On the plane, with the coordinates `x = t ^ 2` and `y = t`, the differential `A(x) dx / y` is
`2 A(t ^ 2) dt`, also at the branch point. -/
theorem pieceCoeff_plane (A : ℂ[X]) (t : ℂ) :
    pieceCoeff X A (fun t : ℂ => t ^ 2) (fun t => t) t = 2 * A.eval (t ^ 2) := by
  simp only [pieceCoeff, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm, Function.comp_id, id_eq]
  split_ifs with h
  · simp [h]
  · simp
    field_simp

end Published2.Hyperelliptic.DifferentialSanity
