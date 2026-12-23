/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.StateSum.Spherical
import Canon.SimplicialComplex.SingularManifold

/-!
# The state sum invariant `C(M)` of a closed oriented simplicial 3-manifold

For a finite semisimple spherical category of non-zero dimension, with a set `J` of simple
objects that has one member in every isomorphism class, Barrett and Westbury attach to a closed
oriented simplicial 3-manifold `M` with `v` vertices the scalar
`C(M) = K⁻ᵛ ∑_ℓ Z(M, ℓ) ∏_e dim ℓ(e)`, a state sum of the kind introduced by Turaev and Viro.
Here the sum runs over the labellings `ℓ` of the edges of `M` by members of `J`, and
`K = ∑_{a ∈ J} (dim a)²`.  The simplicial structure of `M` is a total order of the vertices of
every simplex, compatible with passing to faces; it need not come from one order of all the
vertices.

## Main definitions

* `StateSum.stateSumInvariant k J M P`: the scalar `C(M)` of the manifold `M` with positively
  ordered tetrahedra `P`, computed with the set `J` of simple objects, the number `K` being
  the sum of the squares of the dimensions of the members of `J`.
-/

open CategoryTheory MonoidalCategory

universe u u₁ v₁

namespace StateSum

open Classical in
/-- The state sum invariant `C(M) = K⁻ᵛ ∑_ℓ Z(M, ℓ) ∏_e dim ℓ(e)`, of Turaev–Viro type, of a
closed oriented simplicial 3-manifold `M`, for a finite semisimple spherical category of
non-zero dimension over the field `k` and a set `J` of simple objects that has exactly one
member in each isomorphism class of simple objects.

The manifold is given as a complex whose vertices carry a relation `<` that is a strict total
order on the vertices of every simplex, so that every simplex is ordered compatibly with its
faces (a total order of all the vertices is one case), together with the set `P` of its
positively ordered tetrahedra.  In the formula `v` is the number of vertices of `M`; `ℓ` runs
through the labellings of `M`, the functions from the set of edges of `M` to `J`; `Z(M, ℓ)` is
the simplicial invariant of the labelled manifold `(M, ℓ)` for the state sum model of the
category, the contraction of the partition functions of the tetrahedra, each taken with the sign
that the orientation gives it, along the faces they share; `dim a` is the dimension of the
object `a`, the trace of its identity; and `K = ∑_{a ∈ J} (dim a)²` is the dimension of the
category, computed from `J`.

The formula is written for every additive spherical category and every oriented singular
manifold; a closed manifold is a singular manifold in which the link of every vertex is a
sphere.

See more: barrett-westbury-pl-invariants p.19
Convention: zero unless `M` is a singular manifold, `P` orients it, `J` has exactly one simple object per isomorphism class and `<` is a strict total order on each simplex; `K⁻¹ = 0` if `K = 0`; a sum with infinitely many non-zero terms is zero; the formula is kept for categories not finite semisimple. -/
noncomputable def stateSumInvariant (k : Type u) [Field k] {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
    (J : Set {X : C // IsSimpleObject k X}) {V : Type*} [LT V] [DecidableEq V]
    (M : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V)) : k :=
  if M.IsSingularManifold ∧ M.IsOrientation P ∧
      ∀ X : C, IsSimpleObject k X →
        ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)) then
    (∑ᶠ a : J, sphericalTrace k ((a : {X : C // IsSimpleObject k X}) : C) (𝟙 _) ^ 2)⁻¹ ^
        M.vertices.ncard *
      ∑ᶠ ℓ : M.OrdEdge → J,
        simplicialInvariant (categoryModel k C) M P
            (fun e => (ℓ e : {X : C // IsSimpleObject k X})) *
          ∏ᶠ e : M.OrdEdge,
            sphericalTrace k ((ℓ e : {X : C // IsSimpleObject k X}) : C) (𝟙 _)
  else 0

end StateSum
