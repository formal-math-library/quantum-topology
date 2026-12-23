/-
The closed unit ball as an oriented bordism.
-/
import Canon.Bordism.Empty
import Canon.Bordism.Reverse
import Canon.Lemmas.Links2.Manifold.ClosedBallCollar
import Canon.Published2.ClosedManifold.Sphere

/-!
# The closed unit ball as a bordism

## Main definitions

* `Published2.ClosedBall.fromEmpty m`: the closed unit ball of `ℝᵐ⁺¹` as an oriented bordism from
  the empty manifold to the unit sphere `Sᵐ`.
* `Published2.ClosedBall.toEmpty m`: the same ball as a bordism from the sphere to the empty
  manifold.
-/

noncomputable section

namespace Published2.ClosedBall

open BordismB

/-- The closed unit ball of `ℝᵐ⁺¹`, with its standard orientation, as an oriented bordism from the
empty manifold to its boundary, the unit sphere `Sᵐ`.

See more: sawin-direct-sum-indecomposable-tqft p.3
See more: sawin-direct-sum-indecomposable-tqft p.3
See more: sawin-direct-sum-indecomposable-tqft p.4
Convention: the collar that a bordism has as part of its structure is `(t, z) ↦ z / (1 + t)`. -/
def fromEmpty (m : ℕ) : BordismB (ClosedOrientedManifold.empty m) (ClosedManifold.sphere m) where
  carrier := ClosedBall (m + 1)
  orientation := orientation (m + 1)
  inCollar q := isEmptyElim q.2
  outCollar := collar
  isLocalDiffeomorph_inCollar q := isEmptyElim q.2
  injective_inCollar q := isEmptyElim q.2
  preserves_inCollar q := isEmptyElim q.2
  isLocalDiffeomorph_outCollar := isLocalDiffeomorph_collar
  injective_outCollar := injective_collar
  reverses_outCollar := reverses_collar
  disjoint_range := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, -⟩
    exact isEmptyElim q.2
  boundary_eq := by
    refine boundary_eq_image_collar.trans (Set.union_eq_right.2 ?_).symm
    rintro _ ⟨q, -⟩
    exact isEmptyElim q.2

/-- The closed unit ball of `ℝᵐ⁺¹` as an oriented bordism from the unit sphere `Sᵐ` to the empty
manifold, that is, as a null-bordism of the sphere: the bordism `Published2.ClosedBall.fromEmpty`
read backwards.

See more: sawin-direct-sum-indecomposable-tqft p.4
See more: sawin-direct-sum-indecomposable-tqft p.3
See more: sawin-direct-sum-indecomposable-tqft p.4
Convention: its orientation is the opposite of the standard one, since the sphere is incoming. -/
def toEmpty (m : ℕ) : BordismB (ClosedManifold.sphere m) (ClosedOrientedManifold.empty m) :=
  (fromEmpty m).reverse

end Published2.ClosedBall
