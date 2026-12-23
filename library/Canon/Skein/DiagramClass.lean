/-
The class of a stated diagram in the stated skein module.
-/
import Canon.Skein.TangleDiagram
import Canon.Skein.MullerBasis

/-!
# The class of a stated diagram

A stated tangle of a thickened surface in standard position is drawn on the surface by its
stated diagram: the projection of the tangle, with the upper strand marked at every double point
and with the states of the ends.  The diagram does not show which of two ends on one boundary
edge is the higher one, so it does not determine the tangle.  By convention a stated diagram
stands for the tangle over it whose ends, on every boundary edge, are the higher the later they
come in the direction that the orientation of the surface induces on the boundary, and the
class `[D, s]` of the diagram in the stated skein module is the class of this tangle.

A stated diagram is given by a stated tangle in diagram position over it
(`Skein.StatedTangle.IsInDiagramPosition`), whose ends may have any heights.  Two such tangles
have the same stated diagram when one is carried to the other by a map of the thickened surface
that moves every point along its vertical line and keeps the order of the heights on every
vertical line.

## Main definitions

* `Skein.StatedTangle.HasDiagramOf T D`: the stated tangle `T` has the stated diagram of the
  stated tangle `D`.
* `Skein.StatedSkein.IsDiagramClass.IsLift o D T`: the stated tangle `T` satisfies the two
  conditions of the convention for the stated diagram of `D`.
* `Skein.StatedSkein.IsDiagramClass o R r D x`: the element `x` of the stated skein module is the
  class `[D, s]` of the stated diagram of `D`.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The stated tangle `T` of the surface `S` *has the stated diagram of* the stated tangle `D`:
it is the image of `D` under a map `(z, h) ↦ (z, f (z, h))` of the thickened surface `S × ℝ`,
where `f` is a smooth function whose derivative in the height `h` is positive everywhere, and
the ends of `T` with the state `l` are the images of the ends of `D` with the state `l`.

Such a map moves every point along the vertical line through it and is increasing on every
vertical line.  So `T` and `D` have the same projection to `S`, over every double point the
upper strand of `T` is the image of the upper strand of `D`, and corresponding ends have the
same state, while the heights of the ends over two different boundary points may come in
another order. -/
def StatedTangle.HasDiagramOf (T D : StatedSurfaceTangle I S) : Prop :=
  ∃ f : S × ℝ → ℝ, ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f ∧
    (∀ z h, 0 < deriv (fun t => f (z, t)) h) ∧
    T.1.1 = (fun p : S × ℝ => (p.1, f p)) '' D.1.1 ∧
    ∀ l, T.1.2 l = (fun p : S × ℝ => (p.1, f p)) '' D.1.2 l

/-- The stated tangle `T` of the oriented surface `S` is a *lift of the stated diagram* of the
stated tangle `D`: it satisfies the two conditions of the convention.

* `T` is in standard position (`Skein.StatedTangle.IsInDiagramPosition`), that is, vertically
  framed and in general position for the projection to `S`, and its stated diagram is that of
  `D` (`Skein.StatedTangle.HasDiagramOf`).
* `T` is positively ordered (`Skein.StatedTangle.IsPositivelyOrdered`): on every boundary edge
  the heights of the ends of `T` increase in the direction that the orientation `o` of `S`
  induces on the boundary. -/
def StatedSkein.IsDiagramClass.IsLift (o : Manifold.Orientation I S)
    (D T : StatedSurfaceTangle I S) : Prop :=
  T.IsInDiagramPosition ∧ T.HasDiagramOf D ∧ T.IsPositivelyOrdered o

/-- The element `x` of the stated skein module of the oriented surface `S`, over the commutative
ring `R` at the unit `r`, is the *class* `[D, s]` *of the stated diagram* of the stated tangle
`D` of `S`.  The surface `S` is a smooth manifold with boundary whose model space has dimension
two.

* `D` stands in diagram position (`Skein.StatedTangle.IsInDiagramPosition`), so it has a stated
  diagram: its projection, the upper strand at every double point, the states of its ends.
* Some stated tangle `T` satisfies the two conditions of the convention
  (`Skein.StatedSkein.IsDiagramClass.IsLift`): standard position with the stated diagram of
  `D`, and ends whose heights increase along every boundary edge.
* `x` is the class of every such tangle `T`.

Nothing is chosen, and a stated diagram has at most one class; it need not be the class of `D`.
A diagram without such a tangle has no class: the boundary edges of the source are arcs, and
with two ends on a boundary circle of the closed annulus there is no such tangle.

See more: karuo-korinman-semi-weight p.8
See more: karuo-korinman-semi-weight p.8
Convention: a stated diagram is given by a stated tangle in diagram position, up to changes of height that increase on every vertical line; the surface is a manifold with boundary modelled on a space of dimension two, thickened to S × ℝ, not Σ × (0, 1); its boundary edges are the components of its boundary. -/
def StatedSkein.IsDiagramClass [Fact (Module.finrank ℝ E = 2)] (o : Manifold.Orientation I S)
    (R : Type*) [CommRing R] (r : Rˣ) (D : StatedSurfaceTangle I S) (x : StatedSkein o R r) :
    Prop :=
  D.IsInDiagramPosition ∧ (∃ T, IsDiagramClass.IsLift o D T) ∧
    ∀ T, IsDiagramClass.IsLift o D T → x = StatedSkein.mk o R r T

end Skein
