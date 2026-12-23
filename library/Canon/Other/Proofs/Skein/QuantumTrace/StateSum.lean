import Canon.Other.Proofs.Manifold.Surface.Cutting
import Canon.Other.Proofs.Skein.Stated.Tangle
import Mathlib.Data.Fintype.Pi

/-!
# Stated tangles cut into the pieces of a cut surface

A tangle that meets the cut arcs well is cut into tangles in the pieces. States on these are
compatible when they agree at the two ends lying over one point of a cut arc and extend the given
state elsewhere; state sums run over the compatible ones.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.SurfaceGluing

open Skein

variable {S : MarkedSurface} (G : SurfaceGluing S)

/-- The projection of a piece, applied to the first factor of the thickening. -/
def thickProj (k : Fin G.numPieces) (z : (G.piece k).punctured × ℝ) : S.punctured × ℝ :=
  (G.proj k z.1, z.2)

/-- The projection of a piece on framed points: the differential of `G.thickProj k`. -/
def framedProj (k : Fin G.numPieces) :
    FramedPoint (G.piece k).punctured → FramedPoint S.punctured :=
  tangentMap thickeningModel thickeningModel (G.thickProj k)

/-- The tangles `β k` in the pieces form the inverse image of the tangle `α` of the glued surface:
the framed points of each `β k` are exactly those that project to framed points of `α`. Such `β`
exist only for `α` vertically transverse to the cut, since the ends of a tangle are transverse,
vertically framed and of different heights over each boundary edge. A lift of a stated `α` is
such a `β` with a compatible state. -/
def IsPreimage (α : Tangle S.punctured) (β : ∀ k, Tangle (G.piece k).punctured) : Prop :=
  ∀ k, (β k).support = G.framedProj k ⁻¹' α.support

/-- States `s` of tangles `β k` in the pieces are compatible with the stated tangle `α` and with
each other: two ends over one point of the glued surface carry the same sign, and an end over an
end of `α` carries the sign that `α` has there.

-/
def IsCompatibleState (α : StatedTangle S.punctured) (β : ∀ k, Tangle (G.piece k).punctured)
    (s : ∀ k, (β k).End → ℤˣ) : Prop :=
  (∀ k p k' p', G.thickProj k ((β k).endPoint p).proj = G.thickProj k' ((β k').endPoint p').proj →
    s k p = s k' p') ∧
  ∀ k p q, G.thickProj k ((β k).endPoint p).proj = (α.endPoint q).proj → s k p = α.state q

open scoped Classical in
/-- The finitely many states of the tangles in the pieces that are compatible with a stated
tangle. For the inverse image of the tangle they are the lifts over which a state sum runs: one
for every choice of signs at its points over the cut.

-/
def compatibleStates (α : StatedTangle S.punctured) (β : ∀ k, Tangle (G.piece k).punctured) :
    Finset (∀ k, (β k).End → ℤˣ) :=
  Finset.univ.filter (G.IsCompatibleState α β)

end Canon.SurfaceGluing
