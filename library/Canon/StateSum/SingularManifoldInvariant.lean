/-
The state sum invariant of Barrett and Westbury of an oriented singular 3-manifold, as a relation.
-/
import Canon.StateSum.Invariant

/-!
# The state sum invariant of an oriented singular 3-manifold, as a relation

The state sum `StateSum.invariant` of Barrett and Westbury is a formula in a complex with
totally ordered vertices, a set of positively ordered tetrahedra and a choice of one simple
object in each isomorphism class; it is `0` where the source defines nothing.  Here the state
sum invariant is given as a relation between an oriented singular 3-manifold and a scalar, as
the Reshetikhin–Turaev invariant is: it holds only where the source defines the state sum, for a
finite semisimple spherical category of non-zero dimension and an oriented singular manifold,
and then the scalar is the state sum for some choice of the simple objects.

That the scalar depends neither on this choice, nor on the order of the vertices, nor on the
triangulation of the piecewise-linear manifold is the main theorem of Barrett and Westbury; it
is not part of the definition.

## Main definitions

* `StateSum.IsSingularManifoldInvariant k C M P z`: the scalar `z` is the state sum invariant of
  the oriented singular 3-manifold `(M, P)` for the finite semisimple spherical category `C`
  over `k`.
-/

open CategoryTheory MonoidalCategory

universe u u₁ v₁

namespace StateSum

variable (k : Type u) [Field k]

/-- The scalar `z` is the state sum invariant `C(M)` of Barrett and Westbury of the oriented
singular 3-manifold `(M, P)` for the spherical category `C` over the field `k`.

Here `M` is a complex with totally ordered vertices and `P` is the set of its positively ordered
tetrahedra.  The relation means: `C` is a finite semisimple spherical category (spherical
fusion categories are the main case) whose dimension `K`, the sum of the squares of the
dimensions of its simple objects, one from each isomorphism class, is not zero; `M` is a
singular manifold and `P` is an orientation of it; and `z` is the state sum
`K⁻ᵛ ∑_ℓ Z(M, ℓ) ∏_e dim ℓ(e)` (`StateSum.invariant`) of `(M, P)`, where `v` is the number of
vertices of `M`, computed with some set `J` of simple objects of `C` that has exactly one
member in each isomorphism class, `ℓ` running over the labellings of the edges of `M` by members
of `J`.

See more: barrett-westbury-pl-invariants p.19
Convention: a relation: no `z` unless `C` is finite semisimple spherical, `K ≠ 0`, `M` is a singular manifold and `P` an orientation of it, the case in which the source defines the state sum; `z` is the state sum for some choice `J` of the simple objects, and that the choice, the order of the vertices and the triangulation do not matter is the theorem of the source. -/
def IsSingularManifoldInvariant (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {V : Type} [LinearOrder V]
    (M : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V)) (z : k) : Prop :=
  ∃ _ : IsAdditiveSpherical k C,
    IsFiniteSemisimpleSpherical k C ∧
      IsAdditiveSpherical.categoryDim k C ≠ 0 ∧
      M.IsSingularManifold ∧
      M.IsOrientation P ∧
      ∃ J : Set {X : C // IsSimpleObject k X},
        (∀ X : C, IsSimpleObject k X →
          ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C))) ∧
        z = invariant k J M P

end StateSum
