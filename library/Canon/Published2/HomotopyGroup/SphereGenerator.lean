/-
The standard generator of the n-th homotopy group of the n-sphere.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# The standard generator of `π_n(S^n)`

The cube `I^n` with its boundary collapsed to a point is an `n`-sphere.  The class of the collapse
map, which is the class of the identity of the sphere, generates the homotopy group `π_n(S^n)`.

## Main definitions

* `Published2.HomotopyGroup.sphereCollapse n`: a map from the cube `I^n` to the unit sphere of
  `ℝ^(n + 1)` that collapses the boundary of the cube to a point.
* `Published2.HomotopyGroup.sphereGenerator n`: its class in `π_n(S^n)`.
-/

open Metric
open scoped unitInterval Topology Topology.Homotopy

noncomputable section

namespace Published2.HomotopyGroup

variable (n : ℕ)

/-- The denominator in the formula of the collapse map is positive. -/
private theorem denominator_pos {n : ℕ} (y : Fin n → ℝ) :
    0 < (∏ i, (1 - y i ^ 2)) ^ 2 + ∑ i, y i ^ 2 := by
  have h : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases h.eq_or_lt with h0 | h0
  · have hy : ∀ i, y i ^ 2 = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (y i)).1 h0.symm i (Finset.mem_univ i)
    simp [hy]
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) h0

/-- The map from the cube `I^n` to the unit sphere `S^n` of `ℝ^(n + 1)` that **collapses the
boundary** of the cube to the base point `(-1, 0, …, 0)`, and maps the interior homeomorphically
onto the rest of the sphere.

For a point `x` of the cube let `y = 2 x - 1`, which is zero at the centre, and let `q` be the
product of the numbers `1 - yᵢ ^ 2`, which is zero exactly on the boundary.  The image of `x` is the
point `(q ^ 2 - |y| ^ 2, 2 q y₁, …, 2 q yₙ) / (q ^ 2 + |y| ^ 2)`, which the stereographic projection
from the base point sends to `y / q`.

See more: standard textbooks
Convention: the base point is `(-1, 0, …, 0)`, and the map preserves the orientation, where the sphere has the orientation of the boundary of the ball. -/
def sphereCollapse : Ω^ (Fin n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    ⟨-EuclideanSpace.single 0 1, by simp⟩ :=
  ⟨⟨fun x =>
    let y : Fin n → ℝ := fun i => 2 * x i - 1
    let q : ℝ := ∏ i, (1 - y i ^ 2)
    ⟨(q ^ 2 + ∑ i, y i ^ 2)⁻¹ •
      WithLp.toLp 2 (Fin.cons (q ^ 2 - ∑ i, y i ^ 2) fun i => 2 * q * y i), by
        have h := denominator_pos y
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg h.le,
          inv_mul_eq_one₀ h.ne', EuclideanSpace.norm_eq, eq_comm, Real.sqrt_eq_iff_mul_self_eq
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) h.le, Fin.sum_univ_succ]
        simp only [Real.norm_eq_abs, sq_abs, Fin.cons_zero, Fin.cons_succ, mul_pow,
          ← Finset.mul_sum]
        ring⟩, by
    refine Continuous.subtype_mk (Continuous.smul
      (Continuous.inv₀ (by fun_prop) fun x => (denominator_pos _).ne')
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_))) _
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cons_zero]
      fun_prop
    · simp only [Fin.cons_succ]
      fun_prop⟩, by
    rintro x ⟨i, hi⟩
    have hq : ∏ i, (1 - (2 * (x i : ℝ) - 1) ^ 2) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rcases hi with h | h <;> norm_num [h])
    have h := denominator_pos fun i => 2 * (x i : ℝ) - 1
    refine Subtype.ext (PiLp.ext fun j => ?_)
    rw [hq, zero_pow two_ne_zero, zero_add] at h
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [hq, h.ne']
    · simp [hq]⟩

/-- The **standard generator of `π_n(S^n)`**: the class of the map from the cube `I^n` to the sphere
`S^n` that collapses the boundary of the cube to the base point.

See more: standard textbooks
Convention: for `n = 0`, where there is no group, it is the class of the point that is not the base point. -/
def sphereGenerator : π_ n (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    ⟨-EuclideanSpace.single 0 1, by simp⟩ :=
  ⟦sphereCollapse n⟧

end Published2.HomotopyGroup
