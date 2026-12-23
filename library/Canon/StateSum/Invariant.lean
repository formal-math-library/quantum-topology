/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.StateSum.Spherical
import Canon.SimplicialComplex.SingularManifold

/-!
# The state sum invariant of a spherical category

The invariant of Barrett and Westbury (section 5 of their paper): for an additive spherical
category with one simple object chosen in every isomorphism class and an oriented simplicial
singular 3-manifold, that is, one in which every simplex carries a total order of its vertices,
compatibly with passing to faces, the weighted sum over all labellings of the edges by the
chosen objects of the simplicial invariants of the state sum model of the category.  For a
finite semisimple spherical category of non-zero dimension it is an invariant of oriented
singular 3-manifolds.
-/

open CategoryTheory MonoidalCategory

universe u u₁ v₁

namespace StateSum

open Classical in
/-- The state sum invariant `C(M) = K⁻ᵛ ∑_ℓ Z(M, ℓ) ∏_e dim ℓ(e)` of an oriented simplicial
singular 3-manifold `M`, for an additive spherical category and a set `J` of simple objects that
contains exactly one object from each isomorphism class of simple objects.  The manifold is given
as a complex whose vertices carry a relation `<` that is a strict total order on the vertices of
every simplex, so that every simplex is ordered compatibly with its faces (a total order of all
the vertices is one case), together with the set `P` of its positively ordered tetrahedra.  In
the formula `ℓ` runs through the labellings of the edges by members of `J`, `Z(M, ℓ)` is the
simplicial invariant of the state sum model of the category, `dim` is the dimension of an
object, that is the trace of its identity, `K` is the dimension of the category, and `v` is the
number of vertices of `M`.  The source takes the category finite semisimple of non-zero
dimension; the formula is written for every additive spherical category.

Convention: zero unless `M` is a singular manifold, `P` an orientation of it and `J` has exactly one simple object per isomorphism class, and also zero, every `Z(M, ℓ)` being so, unless `<` is a strict total order on each simplex; `K⁻¹ = 0` if `K = 0`; a sum with infinitely many non-zero terms is zero; for a category that is not finite semisimple, where the source defines nothing, the formula is kept.

See more: barrett-westbury-pl-invariants p.19 -/
noncomputable def invariant (k : Type u) [Field k] {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
    (J : Set {X : C // IsSimpleObject k X}) {V : Type*} [LT V] [DecidableEq V]
    (M : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V)) : k :=
  if M.IsSingularManifold ∧ M.IsOrientation P ∧
      ∀ X : C, IsSimpleObject k X →
        ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)) then
    (IsAdditiveSpherical.categoryDim k C)⁻¹ ^ M.vertices.ncard *
      ∑ᶠ ℓ : M.OrdEdge → J,
        simplicialInvariant (categoryModel k C) M P
            (fun e => (ℓ e : {X : C // IsSimpleObject k X})) *
          ∏ᶠ e : M.OrdEdge,
            sphericalTrace k ((ℓ e : {X : C // IsSimpleObject k X}) : C) (𝟙 _)
  else 0

end StateSum
