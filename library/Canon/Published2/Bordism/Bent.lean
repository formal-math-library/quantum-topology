/-
Bordisms whose whole boundary is outgoing.
-/
import Canon.Bordism.GlueAlong

/-!
# Bent bordisms

An end of an oriented bordism may be read as incoming or as outgoing, at the price of reversing its
orientation. A bordism from `M` to `N` so becomes a manifold with boundary `N ⊔ M̄`, which is a
bordism from the empty manifold to `N ⊔ M̄`. In the duality of the bordism category the bent
cylinder over `M` is the coevaluation.

## Main definitions

* `Published2.Bordism.bend W`: the bordism `W : M → N` as a bordism from the empty manifold to
  `N ⊔ M̄`.
* `Published2.Bordism.bentCylinder M`: the cylinder over `M` as a bordism from the empty manifold
  to `M ⊔ M̄`.
* `Published2.Bordism.oppositeFilling S`: an oriented manifold `S` with boundary `N`, with the
  opposite orientation, as an oriented manifold with boundary `N̄`.
-/

open BordismB BordismB.ClosedOrientedManifold

noncomputable section

namespace Published2.Bordism

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The oriented bordism `W` from `M` to `N` **bent** to a bordism from the empty manifold to the
disjoint union of `N` and `M` with the opposite orientation: the same compact oriented manifold,
whose incoming end `M` is now outgoing too.

See more: carqueville-runkel-introductory-lectures-tqft p.13 ; atiyah-tqft-1988 p.6 -/
def bend (W : BordismB M N) : BordismB (empty m) (N.sum M.reverse) :=
  W.bendIn

/-- The **bent cylinder** over `M`: the cylinder `M × [0, 1]` viewed as a bordism from the empty
manifold to the disjoint union of `M` and `M` with the opposite orientation. It is the coevaluation
of the duality between a closed oriented manifold and the same manifold with the opposite
orientation.

See more: carqueville-runkel-introductory-lectures-tqft p.13 -/
def bentCylinder (M : ClosedOrientedManifold m) : BordismB (empty m) (M.sum M.reverse) :=
  bend (cylinder M)

/-- The compact oriented manifold `S` with boundary `N`, a bordism from the empty manifold to `N`,
with the **opposite orientation**: a bordism from the empty manifold to `N` with the opposite
orientation.

See more: atiyah-tqft-1988 p.8 -/
def oppositeFilling (S : BordismB (empty m) N) : BordismB (empty m) N.reverse :=
  S.opposite

end Published2.Bordism
