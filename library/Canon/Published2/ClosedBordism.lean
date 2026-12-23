/-
Closed oriented manifolds as endomorphisms of the empty manifold in the bordism category.
-/
import Canon.Bordism.Category
import Canon.Bordism.Empty
import Canon.Manifold.Orientation.ModelChange

/-!
# Closed manifolds as bordisms

A closed oriented manifold of dimension `m + 1` has no boundary, so it is a bordism from the empty
manifold of dimension `m` to itself.

## Main definitions

* `Published2.ClosedBordism.toBordism X`: the closed manifold `X` as such a bordism.
* `Published2.ClosedBordism.toHom X`: its class, an endomorphism of the empty manifold in the
  oriented bordism category.
-/

open BordismB
open scoped Manifold ContDiff

noncomputable section

namespace Published2.ClosedBordism

variable {m : ℕ}

/-- A closed oriented manifold `X` of dimension `m + 1`, regarded as a bordism from the empty
manifold of dimension `m` to itself. The bordism is `X`, with its smooth structure and its
orientation; it has no boundary, and its two ends and their collars are empty.

See more: freed-remarks-chern-simons p.11
See more: atiyah-tqft-1988 p.7
Convention: bordisms are charted over the half-space and closed manifolds over Euclidean space, so the charts of `X` are carried into the open half-space; the identity map is a diffeomorphism that preserves orientation. -/
def toBordism (X : ClosedOrientedManifold (m + 1)) :
    BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m) where
  carrier := Manifold.OverHalfSpace (m + 1) X.carrier
  orientation := Manifold.OverHalfSpace.orientation (m + 1) X.orientation
  inCollar p := isEmptyElim p.2
  outCollar p := isEmptyElim p.2
  isLocalDiffeomorph_inCollar p := isEmptyElim p.2
  injective_inCollar p := isEmptyElim p.2
  preserves_inCollar p := isEmptyElim p.2
  isLocalDiffeomorph_outCollar p := isEmptyElim p.2
  injective_outCollar p := isEmptyElim p.2
  reverses_outCollar p := isEmptyElim p.2
  disjoint_range := Set.disjoint_left.2 fun _ ⟨p, _⟩ => isEmptyElim p.2
  boundary_eq := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    refine (Set.eq_empty_of_forall_notMem ?_).symm
    rintro _ (⟨p, -⟩ | ⟨p, -⟩) <;> exact isEmptyElim p.2

/-- A closed oriented manifold `X` of dimension `m + 1` as a morphism from the empty manifold of
dimension `m` to itself in the oriented bordism category: the class of `X` as a bordism.

See more: freed-remarks-chern-simons p.11 -/
def toHom (X : ClosedOrientedManifold (m + 1)) :
    ClosedOrientedManifold.empty m ⟶ ClosedOrientedManifold.empty m :=
  Hom.mk (toBordism X)

end Published2.ClosedBordism
