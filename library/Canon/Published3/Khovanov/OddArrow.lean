import Canon.Khovanov.Odd.EdgeMap

/-!
# The circles joined by the arrows of a resolution

Every crossing of a diagram carries an arrow between the two strands of its 0-resolution.  In a
resolution of the whole diagram the arrow of a crossing runs from one circle to another, or back
to the same circle; at a crossing with the 1-resolution it is turned by a quarter turn.  The
resolution is thus a directed graph, with the circles as vertices and the arrows as edges, and
its boundary map gives the differences of circles by which odd Khovanov homology multiplies along
the edges that split a circle.

## Main definitions

* `Published3.OddKhovanov.arrowBoundary R a s`: the boundary map of the graph of circles and
  arrows in the resolution `s`.
-/

noncomputable section

namespace Published3.OddKhovanov

open Diagram _root_.OddKhovanov

universe u

/-- A dart on the strand at which the arrow of the crossing `c` starts in the resolution `s`. -/
def arrowTail {D : PD} (a : Arrows D) (s : D.State) (c : D.Crossing) : D.Dart :=
  if s c = true then a.turnedTail c else a.tail c

/-- A dart on the strand at which the arrow of the crossing `c` ends in the resolution `s`. -/
def arrowHead {D : PD} (a : Arrows D) (s : D.State) (c : D.Crossing) : D.Dart :=
  if s c = true then a.turnedHead c else a.head c

/-- The boundary map `d : R⟨x₁, …, xₙ⟩ → V(D_s)` of a resolution `D_s`, from the free module on
the crossings of `D` to the free module on the circles of `D_s`.  The generator `x_c` of a
crossing `c` stands for the arrow at `c`, and `d x_c` is the circle of `D_s` at which this arrow
starts minus the circle at which it ends.  If `c` has the 0-resolution in `s`, this is the chosen
arrow itself; if `c` has the 1-resolution, it is that arrow turned by a quarter turn.

See more: bloom-odd-khovanov-homology p.6
See more: ors-odd-khovanov-homology p.4
Convention: the quarter turn is counterclockwise, as for Ozsváth, Rasmussen and Szabó; Bloom turns clockwise, which changes the sign of `d x_c` where `c` has the 1-resolution; any commutative ring of coefficients is allowed, the source's being ℤ. -/
def arrowBoundary (R : Type u) [CommRing R] {D : PD} (a : Arrows D) (s : D.State) :
    (D.Crossing →₀ R) →ₗ[R] (D.Circle s →₀ R) :=
  Finsupp.linearCombination R fun c =>
    Finsupp.single (D.dartCircle s (arrowTail a s c)) 1 -
      Finsupp.single (D.dartCircle s (arrowHead a s c)) 1

end Published3.OddKhovanov
