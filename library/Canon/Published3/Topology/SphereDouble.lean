/-
The double of a subset of the ball, and of a map of balls, in the sphere.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Real.Sign

/-!
# Doubles in the sphere

The unit sphere of `ℝⁿ⁺¹` is the double of the closed unit ball of `ℝⁿ`: its two closed hemispheres
are copies of the ball, glued along the equator.  So a subset of the ball, for instance a slice disc
of a knot, has a double in the sphere, for instance a knotted two-sphere, and a map of balls which
sends the boundary to the boundary has a double, a map of spheres.

## Main definitions

* `Published3.sphereDouble D`: the double of a subset `D` of the closed unit ball.
* `Published3.sphereDoubleMap f hf`: the double of a map `f` of closed unit balls.
-/

open Metric

namespace Published3

variable {m n : ℕ}

/-- The fold of the unit sphere of `ℝⁿ⁺¹` onto the closed unit ball of `ℝⁿ`: it forgets the last
coordinate. -/
def sphereFold (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨WithLp.toLp 2 fun i => x.1 i.castSucc, by
    have h := EuclideanSpace.norm_sq_eq x.1
    rw [norm_eq_of_mem_sphere, Fin.sum_univ_castSucc] at h
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs] at h ⊢
    nlinarith [sq_nonneg (x.1 (Fin.last n))]⟩

theorem norm_sphereFold_sq (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ‖(sphereFold x).1‖ ^ 2 + x.1 (Fin.last n) ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq x.1
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_castSucc] at h
  simpa [sphereFold, EuclideanSpace.norm_sq_eq] using h.symm

/-- The *double* of a subset `D` of the closed unit ball of `ℝⁿ`, in the unit sphere of `ℝⁿ⁺¹`: the
points of the sphere that lie over `D` when the last coordinate is forgotten.  It is made of two
copies of `D`, one in each closed hemisphere, which are glued along the part of `D` in the boundary
of the ball.

See more: standard notion (the double of a manifold with boundary, for a subset of the ball)
Convention: the two closed hemispheres are those where the last coordinate is `≥ 0` and `≤ 0`. -/
def sphereDouble (D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  sphereFold ⁻¹' D

/-- The *double* of a map `f` of closed unit balls that sends the boundary to the boundary: the map
of the unit spheres, one dimension higher, that is `f` on each of the two closed hemispheres.  It
sends the point over `y` in the upper or lower hemisphere to the point over `f y` in the upper or
lower hemisphere.

See more: standard notion (the double of a map of manifolds with boundary, for balls)
Convention: the upper hemisphere is the one where the last coordinate is `≥ 0`. -/
noncomputable def sphereDoubleMap
    (f : closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hf : ∀ y, ‖y.1‖ = 1 → ‖(f y).1‖ = 1) (x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨WithLp.toLp 2 <| Fin.snoc (α := fun _ => ℝ) (f (sphereFold x)).1
      (Real.sign (x.1 (Fin.last m)) * √(1 - ‖(f (sphereFold x)).1‖ ^ 2)), by
    have h := norm_sphereFold_sq x
    have hy := mem_closedBall_zero_iff.1 (f (sphereFold x)).2
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs, mul_pow, one_pow]
    rw [Real.sq_sqrt (by nlinarith [norm_nonneg (f (sphereFold x)).1]), EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rcases lt_trichotomy (x.1 (Fin.last m)) 0 with hx | hx | hx
    · rw [Real.sign_of_neg hx]
      ring
    · have := hf (sphereFold x) (by nlinarith [norm_nonneg (sphereFold x).1])
      rw [hx, Real.sign_zero]
      have h2 := EuclideanSpace.norm_sq_eq (f (sphereFold x)).1
      simp only [Real.norm_eq_abs, sq_abs, this] at h2
      linarith
    · rw [Real.sign_of_pos hx]
      ring⟩

end Published3
