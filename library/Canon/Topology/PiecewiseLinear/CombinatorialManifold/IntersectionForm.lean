/-
The intersection form and the signature of an oriented combinatorial 4-manifold with boundary.
-/
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# The signature of a combinatorial 4-manifold

The intersection form of a compact oriented 4-manifold `W` is `φ ↦ ⟨φ ∪ φ, [W, ∂W]⟩` on the
relative classes of degree two.  On simplicial cochains that alternate in their vertices the cup
product is averaged over all listings of each 4-simplex, and the classes need no quotient: a
relative coboundary pairs to zero with every relative cocycle.

## Main definitions

* `Geometry.SimplicialComplex.relativeTwoCocycles`: the alternating relative 2-cocycles.
* `Geometry.SimplicialComplex.Orientation.intersectionForm`: the form on them.
* `Geometry.SimplicialComplex.Orientation.signature`: its signature.
-/

noncomputable section

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- The relative simplicial 2-cocycles of `W` modulo its boundary: real functions on triples of
points that vanish on those listing no triangle of `W` or a triangle of the boundary, change by
the sign of a reordering, and have coboundary zero on every tetrahedron.

Convention: the boundary is that of dimension 4. -/
def relativeTwoCocycles (W : SimplicialComplex ℝ E) : Submodule ℝ ((Fin 3 → E) → ℝ) where
  carrier := {φ |
    (∀ v, ¬W.IsOrderedFace v → φ v = 0) ∧ (∀ v, (W.boundary 4).IsOrderedFace v → φ v = 0) ∧
      (∀ v (π : Equiv.Perm (Fin 3)), φ (v ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℝ) * φ v) ∧
        ∀ u : Fin 4 → E, W.IsOrderedFace u →
          ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * φ (u ∘ i.succAbove) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro φ ψ ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩
    refine ⟨fun v h => ?_, fun v h => ?_, fun v π => ?_, fun u h => ?_⟩
    · simp [a v h, a' v h]
    · simp [b v h, b' v h]
    · simp [c v π, c' v π, mul_add]
    · simp [mul_add, Finset.sum_add_distrib, d u h, d' u h]
  smul_mem' := by
    rintro r φ ⟨a, b, c, d⟩
    refine ⟨fun v h => ?_, fun v h => ?_, fun v π => ?_, fun u h => ?_⟩
    · simp [a v h]
    · simp [b v h]
    · simp [c v π, mul_left_comm]
    · simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, ← Finset.mul_sum, d u h, mul_zero]

/-- The product of a cochain with itself on a listing `v` of a 4-simplex, as the bilinear map in
the two cochains. -/
def cupAt (v : Fin 5 → E) :
    ((Fin 3 → E) → ℝ) →ₗ[ℝ] ((Fin 3 → E) → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj ![v 0, v 1, v 2]) (LinearMap.proj ![v 2, v 3, v 4])

/-- The intersection form of `W` for the orientation `ω` on relative 2-cocycles: the sum over the
listings `v` of 4-simplices of the sign of `v` times `φ (v 0, v 1, v 2) * φ (v 2, v 3, v 4)`,
divided by the 120 listings of a simplex. -/
def Orientation.intersectionForm {W : SimplicialComplex ℝ E} (ω : W.Orientation 4) :
    QuadraticForm ℝ W.relativeTwoCocycles :=
  LinearMap.BilinMap.toQuadraticMap
    ((((120 : ℝ)⁻¹ • ∑ᶠ v : {v : Fin 5 → E // W.IsOrderedFace v},
      (ω.toFun v.1 : ℝ) • cupAt v.1)).compl₁₂ W.relativeTwoCocycles.subtype
        W.relativeTwoCocycles.subtype)

/-- The signature of the compact oriented combinatorial 4-manifold `W`, boundary allowed: the
signature of its intersection form.

Convention: positive less negative squares of the form on relative cocycles, whose radical holds coboundaries; a boundary only adds radical. Any oriented complex is allowed; off the compact case, with infinitely many 4-simplices or independent cocycles, the value is `0`.

See more: standard textbooks -/
def Orientation.signature {W : SimplicialComplex ℝ E} (ω : W.Orientation 4) : ℤ :=
  (sigPos ω.intersectionForm : ℤ) - sigNeg ω.intersectionForm

end Geometry.SimplicialComplex
