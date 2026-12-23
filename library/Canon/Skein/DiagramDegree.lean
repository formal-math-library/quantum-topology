/-
The degree of a positively ordered stated tangle diagram.
-/
import Canon.Skein.TangleDiagram
import Canon.Skein.MullerBasis

/-!
# The degree of a stated diagram

In Lê's proof that the stated skein algebra has a basis of simple diagrams, a rewriting relation
on the stated diagrams in the positive order is shown to terminate by means of a degree: twice
the number of double points, plus the number of components, plus the number of boundary points,
plus the number of pairs of boundary points at which the state decreases.

A diagram is given by a stated tangle in diagram position over it
(`Skein.StatedTangle.IsInDiagramPosition`).

## Main definitions

* `Skein.StatedTangle.decreasingPairs o T`: the pairs of boundary points at which the state of
  `T` decreases, for the direction of the boundary induced by the orientation `o`.
* `Skein.PositiveDiagram o`: the type of positively ordered stated diagrams of the surface.
* `Skein.PositiveDiagram.degree D`: the degree of a positively ordered stated diagram.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The *decreasing pairs* of the stated tangle `T` of the oriented surface `S`: the pairs
`(x, y)` of boundary points of `S` such that an end of `T` with the state `-` lies over `x`, an
end of `T` with the state `+` lies over `y`, and `x > y` on a boundary edge, which means that
`y` comes before `x` in the direction that the orientation `o` induces on the boundary
(`Skein.BoundaryPrecedes`).  The states `+` and `-` are the units `1` and `-1` of `ℤ`. -/
def StatedTangle.decreasingPairs (o : Manifold.Orientation I S) (T : StatedSurfaceTangle I S) :
    Set (S × S) :=
  {p | (∃ h, (p.1, h) ∈ T.1.2 (-1)) ∧ (∃ h, (p.2, h) ∈ T.1.2 1) ∧ BoundaryPrecedes o p.2 p.1}

/-- The type of the *positively ordered stated tangle diagrams* of the oriented surface `S`.
Such a diagram is given by the stated tangle of `S` over it: a stated tangle `T` of `S`
(`Skein.StatedSurfaceTangle`) that stands in diagram position
(`Skein.StatedTangle.IsInDiagramPosition`), so that its framing is vertical and its projection
to `S` is an immersion whose only singular points are finitely many transversal double points
away from the boundary, and that is positively ordered
(`Skein.StatedTangle.IsPositivelyOrdered`), so that on every boundary edge the heights of its
ends increase in the direction induced by the orientation `o` of `S`. -/
def PositiveDiagram (o : Manifold.Orientation I S) : Type _ :=
  {T : StatedSurfaceTangle I S // T.IsInDiagramPosition ∧ T.IsPositivelyOrdered o}

/-- The *degree* of a positively ordered stated tangle diagram `D` of the oriented surface `S`,
the quantity that decreases under the rewriting rules of the diamond lemma for the stated skein
algebra.  It is the sum of four terms:

* twice the number of double points of `D` (`Skein.StatedTangle.doublePoints`);
* the number of components of `D`, the arcs and closed curves of the tangle: the connected
  components of the set of points of its bands in `S × ℝ`, not those of its projection;
* the number of boundary points of `D`, the points of the boundary of `S` under the tangle;
* the number `nd(D)` of decreasing pairs (`Skein.StatedTangle.decreasingPairs`): the pairs
  `(x, y)` of boundary points of `D` on one boundary edge with `x > y` in the order of the
  edge, the state `-` at `x` and the state `+` at `y`.

See more: le-triangular p.10
See more: le-triangular p.10
Convention: a stated diagram is given by a stated tangle in diagram position over it (higher strand above); x > y on an edge means that y comes before x in the boundary direction (decreasing x₁ on the half-plane x₀ ≥ 0); S is any oriented manifold with boundary; isotopy classes are not formed. -/
def PositiveDiagram.degree {o : Manifold.Orientation I S} (D : PositiveDiagram o) : ℕ :=
  2 * D.1.doublePoints.ncard + Nat.card (ConnectedComponents D.1.1.1) +
    (Prod.fst '' D.1.1.1 ∩ I.boundary S).ncard + (D.1.decreasingPairs o).ncard

end Skein
