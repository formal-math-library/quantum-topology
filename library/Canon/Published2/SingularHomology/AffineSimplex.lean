/-
Affine singular simplices with given vertices.
-/
import Canon.Published3.SingularHomology.LinearSimplex

/-!
# Affine singular simplices

Points `v₀, …, vₙ` of a real topological vector space are the vertices of one affine map from the
standard `n`-simplex.  It is a singular simplex of the space, and of every convex set that contains
the points.

## Main definitions

* `Published2.SingularHomology.affineSimplex v`: the affine simplex with vertices `v`.
* `Published2.SingularHomology.affineSimplexIn hC v`: the same as a singular simplex of a convex
  set `C` that contains the vertices.
-/

open CategoryTheory Simplicial

universe u

noncomputable section

namespace Published2.SingularHomology

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {n : ℕ}

/-- The **affine simplex** `[v₀, …, vₙ]`, also called the linear or straight simplex: the singular
simplex `α` of a real topological vector space that is given in barycentric coordinates by
`α (t₀, …, tₙ) = ∑ᵢ tᵢ vᵢ`.  The points `vᵢ` may be affinely dependent.

See more: thurston-gt3m-notes p.137 -/
def affineSimplex (v : Fin (n + 1) → E) : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌ :=
  SingularSimplex.ofMap (SingularSimplex.affine v)

/-- The affine simplex `[v₀, …, vₙ]` on points of a convex set `C`, as a singular simplex of `C`.
These simplices generate the linear chains of `C`.

See more: Boardman, The Cone Operator in Singular Homology, 'Linear chains', (1); Gallier, The
Classification Theorem for Compact Surfaces, arXiv:0805.0562; Gathmann, Algebraic Topology of Smooth
Manifolds, Construction 6.4 -/
def affineSimplexIn {C : Set E} (hC : Convex ℝ C) (v : Fin (n + 1) → C) :
    (TopCat.toSSet.obj (TopCat.of C)) _⦋n⦌ :=
  SingularSimplex.ofMap (Published3.linearSimplex (fun i => (v i : E))
    (convexHull_min (Set.range_subset_iff.2 fun i => (v i).2) hC))

end Published2.SingularHomology
