/-
Simplicial fans.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Convex.Cone.Face.Basic
import Mathlib.Geometry.Convex.Cone.Simplicial
import Mathlib.Topology.Defs.Filter

/-!
# Simplicial fans

A simplicial fan divides a cone of a real vector space into simplicial cones, each spanned by
linearly independent vectors, that meet face to face. A fan that fills an open cone of `ℝ³` is a
division of it into cones over triangles.

## Main definitions

* `Published3.IsSimplicialFan Δ U`: the set `Δ` of cones is a locally finite simplicial fan, and
  `U` is the set of the nonzero vectors of its cones.
-/

namespace Published3

open Topology

/-- The set `Δ` of cones of a real topological vector space is a simplicial fan with support
`U ∪ {0}`:

* every cone of `Δ` is spanned by a finite linearly independent set of vectors;
* every face of a cone of `Δ` belongs to `Δ`;
* two cones of `Δ` meet in a common face;
* the nonzero vectors of the cones of `Δ` are the elements of `U`;
* every element of `U` has a neighbourhood that meets only finitely many cones of `Δ`.

Original citation: Fulton, Introduction to Toric Varieties.
See more: standard notion (Telen, Introduction to Toric Geometry, arXiv:2203.01690, Definition 2.38, Definition
3.42, paragraph before Theorem 4.17)
Convention: the cones need not be rational for a lattice; a fan may have infinitely many cones, which then are locally finite away from the origin. -/
structure IsSimplicialFan {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (Δ : Set (PointedCone ℝ E)) (U : Set E) : Prop where
  /-- Every cone is spanned by a finite linearly independent set. -/
  isSimplicial : ∀ σ ∈ Δ, σ.IsSimplicial
  /-- Every face of a cone of the fan belongs to the fan. -/
  mem_of_isFaceOf : ∀ σ ∈ Δ, ∀ τ : PointedCone ℝ E, τ.IsFaceOf σ → τ ∈ Δ
  /-- Two cones of the fan meet in a face of the first, and so in a common face. -/
  isFaceOf_inf : ∀ σ ∈ Δ, ∀ τ ∈ Δ, (σ ⊓ τ).IsFaceOf σ
  /-- The nonzero vectors of the cones are the elements of `U`. -/
  mem_iff : ∀ x, x ∈ U ↔ x ≠ 0 ∧ ∃ σ ∈ Δ, x ∈ σ
  /-- The cones are locally finite away from the origin. -/
  locallyFinite : ∀ x ∈ U, ∃ V ∈ 𝓝 x, {σ ∈ Δ | ((σ : Set E) ∩ V).Nonempty}.Finite

end Published3
