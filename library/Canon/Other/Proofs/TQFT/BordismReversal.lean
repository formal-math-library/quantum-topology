import Canon.Other.Proofs.TQFT.Bordism

/-!
# Reversal of bordisms

A bordism from `X` to `Y` with its orientation reversed is a bordism from `Y` to `X`.

## Main definitions

* `Canon.Bordism.reverse W`.
-/

open Set

noncomputable section

namespace Canon.Bordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d}

/-- The reversed bordism: the same manifold with the opposite orientation and with the two collars
exchanged, read from `Y` to `X`.


-/
def reverse (W : Bordism X Y) : Bordism Y X where
  carrier := W.carrier
  orientation := -W.orientation
  inCollar := W.outCollar
  outCollar := W.inCollar
  isOpenEmbedding_inCollar := W.isOpenEmbedding_outCollar
  isOpenEmbedding_outCollar := W.isOpenEmbedding_inCollar
  isLocalDiffeomorph_inCollar := W.isLocalDiffeomorph_outCollar
  isLocalDiffeomorph_outCollar := W.isLocalDiffeomorph_inCollar
  isOrientationPreserving_inCollar := W.isOrientationReversing_outCollar
  isOrientationReversing_outCollar := by
    rw [IsOrientationReversing, neg_neg]
    exact W.isOrientationPreserving_inCollar
  disjoint_collars := W.disjoint_collars.symm
  boundary_eq := W.boundary_eq.trans (union_comm _ _)

end Canon.Bordism

end
