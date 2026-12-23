/-
Tests for linear simplices and for the group of linear chains.
-/
import Canon.AlgebraicTopology.SingularHomology.BarycentricSubdivision
import Canon.Published2.SingularHomology.AffineSimplex
import Canon.Published2.Subdivision.LinearSimplex
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Tests for linear simplices

The group of linear chains is free on the lists of points.  A linear simplex is the affine map with
the given values on the vertices; its image is their convex hull.
-/

namespace Published2.LinearChain.SimplexSanity

universe u

open CategoryTheory Finsupp Opposite Simplicial

section Group

variable {E : Type u} {Y : Set E} {n : ℕ}

/-- Example. The linear chains of dimension zero are the formal sums of points. -/
theorem zeroChains_equiv : Nonempty (LinearChain Y 0 ≃ₗ[ℤ] (Y →₀ ℤ)) :=
  ⟨Finsupp.domLCongr (Equiv.funUnique (Fin 1) Y)⟩

/-- Example. The empty set has no linear chain but zero. -/
theorem subsingleton_empty : Subsingleton (LinearChain (∅ : Set E) n) :=
  inferInstance

/-- Property. The group of linear chains is free: a homomorphism is determined by its values on the
linear simplices, which are arbitrary. -/
theorem existsUnique_hom (f : (Fin (n + 1) → Y) → ℤ) :
    ∃! φ : LinearChain Y n →ₗ[ℤ] ℤ, ∀ w, φ (single w 1) = f w := by
  refine ⟨linearCombination ℤ f, fun w => by rw [linearCombination_single, one_smul],
    fun φ hφ => ?_⟩
  refine Finsupp.lhom_ext' fun w => LinearMap.ext_ring ?_
  change φ (single w 1) = linearCombination ℤ f (single w 1)
  rw [hφ, linearCombination_single, one_smul]

/-- Link. The linear chains are those of the library, where the degree counts vertices. -/
theorem linearChain_eq_library : LinearChain Y n = _root_.LinearChain Y (n + 1) :=
  rfl

end Group

section Simplices

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {Y : Set E} (hY : Convex ℝ Y) {n : ℕ}

/-- Property. A linear simplex sends the vertices of the standard simplex to the listed points. -/
theorem simplex_vertex (w : Fin (n + 1) → Y) (i : Fin (n + 1)) :
    simplex hY w (stdSimplex.vertex i) = w i := by
  refine Subtype.ext ?_
  change ∑ j, (Pi.single i 1 : Fin (n + 1) → ℝ) j • (w j : E) = w i
  simp [Pi.single_apply]

/-- Property. A linear simplex is affine. -/
theorem simplex_affine (w : Fin (n + 1) → Y) {x y z : stdSimplex ℝ (Fin (n + 1))} {a b : ℝ}
    (h : (z : Fin (n + 1) → ℝ) = a • (x : Fin (n + 1) → ℝ) + b • (y : Fin (n + 1) → ℝ)) :
    (simplex hY w z : E) = a • (simplex hY w x : E) + b • (simplex hY w y : E) := by
  change ∑ i, (z : Fin (n + 1) → ℝ) i • (w i : E) = a • ∑ i, (x : Fin (n + 1) → ℝ) i • (w i : E) +
    b • ∑ i, (y : Fin (n + 1) → ℝ) i • (w i : E)
  simp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, Finset.smul_sum]

/-- Property. The image of a linear simplex is the convex hull of its vertices. -/
theorem range_simplex (w : Fin (n + 1) → Y) :
    Set.range (fun t => (simplex hY w t : E)) = convexHull ℝ (Set.range fun i => (w i : E)) := by
  let f : (Fin (n + 1) → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ fun i => (w i : E)
  have h1 : (Set.range fun i => (w i : E)) = f '' Set.range fun i => Pi.single i (1 : ℝ) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun i => by
      simp [f, Fintype.linearCombination_apply, Pi.single_apply])
  rw [h1, ← f.image_convexHull, convexHull_rangle_single_eq_stdSimplex, Set.image_eq_range]
  rfl

/-- Property. Different lists of points give different linear simplices. -/
theorem simplex_injective : Function.Injective (simplex hY (n := n)) := fun v w h =>
  funext fun i => by rw [← simplex_vertex hY v, h, simplex_vertex]

/-- Link. The linear simplices are those of the library. -/
theorem simplex_eq_library (w : Fin (n + 1) → Y) :
    simplex hY w = _root_.LinearChain.linearSimplex hY w :=
  rfl

/-- Link. As a singular simplex of the convex set it is the affine simplex on the listed points. -/
theorem simplex_eq_affineSimplexIn (w : Fin (n + 1) → Y) :
    (TopCat.of Y).toSSetObjEquiv (op ⦋n⦌) (SingularHomology.affineSimplexIn hY w) = simplex hY w :=
  rfl

end Simplices

end Published2.LinearChain.SimplexSanity
