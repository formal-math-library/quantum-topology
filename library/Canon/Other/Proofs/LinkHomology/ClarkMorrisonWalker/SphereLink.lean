import Canon.Other.Proofs.Knot.Cobordism.Category
import Canon.Other.Proofs.Lemmas.Knot.SphereThree

/-!
# Oriented links in the three-sphere

Parametrised smooth oriented links in the unit sphere of `ℝ⁴`, and the link in the sphere of a
link in space, by inverse stereographic projection.
-/

noncomputable section

open scoped ContDiff

namespace Canon

/-- A parametrised smooth oriented link in the three-sphere: finitely many closed curves of period
one on the unit sphere of `ℝ⁴`, immersed, injective modulo the period and pairwise disjoint.


-/
structure SphereLink where
  /-- The number of components. -/
  numComponents : ℕ
  /-- The components. -/
  curve : Fin numComponents → ℝ → EuclideanSpace ℝ (Fin 4)
  norm_curve : ∀ i t, ‖curve i t‖ = 1
  smooth : ∀ i, ContDiff ℝ ∞ (curve i)
  periodic : ∀ i, Function.Periodic (curve i) 1
  deriv_ne_zero : ∀ i t, deriv (curve i) t ≠ 0
  eq_imp : ∀ i j s t, curve i s = curve j t → i = j ∧ ∃ k : ℤ, t = s + k

namespace Link

/-- A link in `ℝ³` as one in the three-sphere, by inverse stereographic projection.

-/
def toSphereLink (L : Link) : SphereLink where
  numComponents := L.numComponents
  curve i t := (toSphereThree (L.curve i t)).1
  norm_curve i t := mem_sphere_zero_iff_norm.1 (toSphereThree (L.curve i t)).2
  smooth i := contDiff_coe_toSphereThree.comp (L.smooth i)
  periodic i t := by simp only [L.periodic i t]
  deriv_ne_zero i t := deriv_coe_toSphereThree_comp_ne_zero
    ((L.smooth i).differentiable (by simp) t) (L.deriv_ne_zero i t)
  eq_imp i j s t h := L.eq_imp i j s t (toSphereThree_injective (Subtype.ext h))

end Link

end Canon
