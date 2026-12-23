/-
Unoriented bordisms read with other parts of their boundary as the incoming end.
-/
import Canon.Bordism.Unoriented.Monoidal

/-!
# Reading an unoriented bordism in other ways

A compact manifold is a bordism in as many ways as its boundary can be divided into an incoming and
an outgoing part. So a bordism from `M` to `N` without orientation is also one from `N` to `M`, one
from the empty manifold to `N ⊔ M` and one from `N ⊔ M` to the empty manifold.

## Main definitions

* `Published3.UnorientedBordism.reverse W`: the bordism `W` with its two ends exchanged.
* `Published3.UnorientedBordism.allOutgoing W`: the bordism `W` with both ends outgoing.
* `Published3.UnorientedBordism.allIncoming W`: the bordism `W` with both ends incoming.
-/

open Manifold Unoriented Unoriented.BordismB

noncomputable section

namespace Published3.UnorientedBordism

variable {m : ℕ} {M N : ClosedManifold m}

/-- The **reverse** of the unoriented bordism `W` from `M` to `N`: the same manifold, read as a
bordism from `N` to `M`. The outgoing end of `W` is now the incoming one, and the incoming end of
`W` the outgoing one.

See more: lurie-classification-tft-cobordism-hypothesis p.4
Convention: the source has oriented bordisms, where an end changes its orientation when it is moved to the other side; without orientations `M` and `N` remain as they are. -/
def reverse (W : BordismB M N) : BordismB N M where
  carrier := W.carrier
  inCollar := W.outCollar
  outCollar := W.inCollar
  isLocalDiffeomorph_collar :=
    isLocalDiffeomorph_elimCollar W.isLocalDiffeomorph_outCollar W.isLocalDiffeomorph_inCollar
  injective_collar :=
    injective_elimCollar W.injective_outCollar W.injective_inCollar W.disjoint_range.symm
  boundary_eq_image_collar := boundary_eq_elimCollar (by rw [W.boundary_eq, Set.union_comm])

/-- The unoriented bordism `W` from `M` to `N` with **both ends outgoing**: the same manifold, read
as a bordism from the empty manifold to `N ⊔ M`.

See more: lurie-classification-tft-cobordism-hypothesis p.4
Convention: the source has oriented bordisms, where an end changes its orientation when it is moved to the other side; without orientations `M` and `N` remain as they are. The former outgoing end comes first. -/
def allOutgoing (W : BordismB M N) : BordismB (ClosedManifold.empty m) (N.sum M) where
  carrier := W.carrier
  inCollar p := isEmptyElim p.2
  outCollar := elimCollar W.outCollar W.inCollar
  isLocalDiffeomorph_collar := isLocalDiffeomorph_elimCollar (fun p => isEmptyElim p.2)
    (isLocalDiffeomorph_elimCollar W.isLocalDiffeomorph_outCollar W.isLocalDiffeomorph_inCollar)
  injective_collar := injective_elimCollar (fun p => isEmptyElim p.2)
    (injective_elimCollar W.injective_outCollar W.injective_inCollar W.disjoint_range.symm)
    (Set.disjoint_left.2 fun _ ⟨p, _⟩ => isEmptyElim p.2)
  boundary_eq_image_collar := boundary_eq_elimCollar <| by
    have h := image_elimCollar W.outCollar W.inCollar {t : EuclideanHalfSpace 1 | t.1 0 = 0}
    rw [W.boundary_eq, Set.union_comm, Set.eq_empty_of_isEmpty
      {p : EuclideanHalfSpace 1 × (ClosedManifold.empty m).carrier | p.1.1 0 = 0}, Set.image_empty,
      Set.empty_union]
    exact h.symm

/-- The unoriented bordism `W` from `M` to `N` with **both ends incoming**: the same manifold, read
as a bordism from `N ⊔ M` to the empty manifold.

See more: lurie-classification-tft-cobordism-hypothesis p.4
Convention: the source has oriented bordisms, where an end changes its orientation when it is moved to the other side; without orientations `M` and `N` remain as they are. The former outgoing end comes first. -/
def allIncoming (W : BordismB M N) : BordismB (N.sum M) (ClosedManifold.empty m) :=
  reverse (allOutgoing W)

end Published3.UnorientedBordism
