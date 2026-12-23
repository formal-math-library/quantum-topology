import Canon.Other.Proofs.Lemmas.Manifold.Disc.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Orientation
import Canon.Other.Proofs.TQFT.Bordism
import Canon.Other.Proofs.TQFT.Circle

/-!
# The two discs as bordisms

The closed disc is a bordism from the circle to the empty manifold and, with the opposite
orientation, one from the empty manifold to the circle.

## Main definitions

* `Canon.TQFT.discTo`: the disc as a bordism out of the circle (the cap);
* `Canon.TQFT.discFrom`: the disc as a bordism into the circle (the cup).
-/

open scoped Manifold ContDiff Topology
open Set Topology

noncomputable section

namespace Canon.TQFT

open Canon.Manifold

theorem isOrientationPreserving_discCollar :
    IsOrientationPreserving circle.collarOrientation CollaredDisc.orientation
      CollaredDisc.collar :=
  CollaredDisc.isOrientationPreserving_collar _ isOrientationPreserving_halfLineCoord

/-- The closed disc as a bordism from the circle to the empty manifold, entered along its
boundary circle.

-/
def discTo : Bordism circle (ClosedOrientedManifold.empty 1) where
  carrier := CollaredDisc
  orientation := CollaredDisc.orientation
  inCollar := CollaredDisc.collar
  outCollar := isEmptyElim
  isOpenEmbedding_inCollar := CollaredDisc.isOpenEmbedding_collar
  isOpenEmbedding_outCollar :=
    ⟨⟨⟨Subsingleton.elim _ _⟩, isEmptyElim⟩, by simp [range_eq_empty]⟩
  isLocalDiffeomorph_inCollar := CollaredDisc.isLocalDiffeomorph_collar
  isLocalDiffeomorph_outCollar := isEmptyElim
  isOrientationPreserving_inCollar := isOrientationPreserving_discCollar
  isOrientationReversing_outCollar := isEmptyElim
  disjoint_collars := by simp [range_eq_empty]
  boundary_eq := by simp [CollaredDisc.boundary_eq, Set.eq_empty_of_isEmpty]

/-- The closed disc as a bordism from the empty manifold to the circle, left along its boundary
circle.

-/
def discFrom : Bordism (ClosedOrientedManifold.empty 1) circle where
  carrier := CollaredDisc
  orientation := -CollaredDisc.orientation
  inCollar := isEmptyElim
  outCollar := CollaredDisc.collar
  isOpenEmbedding_inCollar :=
    ⟨⟨⟨Subsingleton.elim _ _⟩, isEmptyElim⟩, by simp [range_eq_empty]⟩
  isOpenEmbedding_outCollar := CollaredDisc.isOpenEmbedding_collar
  isLocalDiffeomorph_inCollar := isEmptyElim
  isLocalDiffeomorph_outCollar := CollaredDisc.isLocalDiffeomorph_collar
  isOrientationPreserving_inCollar := isEmptyElim
  isOrientationReversing_outCollar := by
    rw [IsOrientationReversing, neg_neg]
    exact isOrientationPreserving_discCollar
  disjoint_collars := by simp [range_eq_empty]
  boundary_eq := by simp [CollaredDisc.boundary_eq, Set.eq_empty_of_isEmpty]

end Canon.TQFT
