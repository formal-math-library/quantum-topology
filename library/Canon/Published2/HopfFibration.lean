/-
The fibres of the Hopf fibration of the 3-sphere.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Manifold.SphereCurve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The fibres of the Hopf fibration

The circle of the complex numbers of absolute value `1` acts on the unit sphere of `ℂ² = ℝ⁴` by
`u (z, w) = (u z, u w)`.  The orbits are great circles, the fibres of the Hopf fibration.

## Main definition

* `Published2.HopfFibration.fibre x`: the fibre through the point `x`, as a smooth knot.
-/

open Metric
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Published2.HopfFibration

/-- The point `i x` for a point `x` of `ℂ² = ℝ⁴`. -/
private def rot (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[-x 1, x 0, -x 3, x 2]

/-- The unit vectors `x` and `i x` are orthogonal, so they span a great circle. -/
private theorem mem_sphere (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (t : ℝ) :
    Real.cos t • x.1 + Real.sin t • rot x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have h := EuclideanSpace.real_norm_sq_eq x.1
  rw [mem_sphere_zero_iff_norm.1 x.2, Fin.sum_univ_four] at h
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  simp [rot]
  linear_combination (-Real.cos t ^ 2 - Real.sin t ^ 2) * h + Real.sin_sq_add_cos_sq t

/-- A point of the great circle is a combination of `x` and `i x` in one way. -/
private theorem coeff_eq {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {a b c d : ℝ}
    (h : a • x.1 + b • rot x = c • x.1 + d • rot x) : a = c ∧ b = d := by
  have hx := EuclideanSpace.real_norm_sq_eq x.1
  rw [mem_sphere_zero_iff_norm.1 x.2, Fin.sum_univ_four] at hx
  have h0 := congrArg (fun y => y 0) h
  have h1 := congrArg (fun y => y 1) h
  have h2 := congrArg (fun y => y 2) h
  have h3 := congrArg (fun y => y 3) h
  simp [rot] at h0 h1 h2 h3
  constructor
  · linear_combination x.1 0 * h0 + x.1 1 * h1 + x.1 2 * h2 + x.1 3 * h3 + (a - c) * hx
  · linear_combination -x.1 1 * h0 + x.1 0 * h1 - x.1 3 * h2 + x.1 2 * h3 + (b - d) * hx

/-- The **fibre of the Hopf fibration** of the 3-sphere through the point `x = (z, w)`, as a smooth
knot: the great circle `t ↦ (e^{it} z, e^{it} w)`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.159.
See more: Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, §10.2.4; Miller, Lectures
on Algebraic Topology; Etingof, Lie groups and Lie algebras, arXiv:2201.09397
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.158.
See more: Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, §10.2.4; Miller, Lectures
on Algebraic Topology; Etingof, Lie groups and Lie algebras, arXiv:2201.09397 -/
def fibre (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h : ContDiff ℝ ∞ fun t => Real.cos t • x.1 + Real.sin t • rot x := by fun_prop
  { toFun := fun _ t => ⟨Real.cos t • x.1 + Real.sin t • rot x, mem_sphere x t⟩
    contMDiff' := fun _ => Manifold.contMDiff_sphere_of_contDiff h (mem_sphere x)
    periodic' := fun _ t => by simp
    mfderiv_ne_zero' := fun _ t => by
      refine Manifold.mfderiv_sphere_ne_zero_of_deriv_ne_zero
        ((Manifold.contMDiff_sphere_of_contDiff h (mem_sphere x)).mdifferentiableAt (by simp))
        fun h0 => ?_
      have hd := ((Real.hasDerivAt_cos t).smul_const x.1).add
        ((Real.hasDerivAt_sin t).smul_const (rot x))
      obtain ⟨hs, hc⟩ := coeff_eq (x := x) (c := 0) (d := 0)
        ((hd.deriv.symm.trans h0).trans (by simp))
      nlinarith [Real.sin_sq_add_cos_sq t]
    injective' := fun i j s t hst => by
      obtain ⟨hc, hs⟩ := coeff_eq (congrArg Subtype.val hst)
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
      exact ⟨Subsingleton.elim _ _, k, hk.trans (mul_comm _ _)⟩ }

end Published2.HopfFibration
