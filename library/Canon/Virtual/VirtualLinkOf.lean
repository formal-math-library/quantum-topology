/-
The virtual link of a link in a thickened surface.
-/
import Canon.Virtual.GaussDiagramOf
import Canon.Virtual.VirtualLink

/-!
# The virtual link of a link in a thickened surface

Let `S` be a compact oriented surface, with or without boundary and not necessarily connected.  A
link in the thickened surface `S × [0, 1]` can be moved by an isotopy until its projection to the
surface is regular.  The projection then has a Gauss diagram, and the Gauss diagram is a diagram
of a virtual link.  This file defines the relation between a link in a thickened surface and the
virtual link obtained in this way.

## Main definitions

* `Virtual.HasVirtualLink o L V`: `V` is the virtual link of the link `L` in the thickened
  surface `S × [0, 1]`, where `o` is the orientation of `S`.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Virtual

variable {E H S : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-- The tangent vector, at the parameter `t`, of the projection to the surface `S` of the `i`-th
component of a link in the thickened surface `S × [0, 1]`. -/
def projTangent (L : Knot.Link (I.prod (𝓡∂ 1)) (S × unitInterval) n) (i : Fin n) (t : ℝ) :
    TangentSpace I (L i t).1 :=
  mfderiv 𝓘(ℝ, ℝ) I (fun u => (L i u).1) t (1 : ℝ)

/-- `G` is a Gauss diagram of the projection of the link `L` in the thickened surface `S × [0, 1]`
to the surface `S` with the orientation `o`.

The projection is regular: the projected curves are immersed; of three points of the link over
one point of the surface two have the same height, so that there is no triple point; and two
points of the link at different heights over one point of the surface have linearly independent
projected tangent vectors, so that the double points are transversal.

The diagram `G` records the crossings.  Its circles are the parametrizing circles of the
components of the link.  Two points of the link over the same point of the surface form a
crossing; the arrow of the crossing points from the higher of the two points to the lower one, and
its sign is `1` if the tangent vector of the projection at the higher point followed by the
tangent vector at the lower point is a positively oriented basis of the tangent plane of the
surface, and `-1` otherwise. -/
def IsGaussDiagramOfProjection [IsManifold I ∞ S] (o : Manifold.Orientation I S)
    (L : Knot.Link (I.prod (𝓡∂ 1)) (S × unitInterval) n) (G : GaussDiagramB n) : Prop :=
  ((∀ i t, projTangent L i t ≠ 0) ∧
      (∀ i j k s t u, (L i s).1 = (L j t).1 → (L j t).1 = (L k u).1 →
        ((L i s).2 : ℝ) = (L j t).2 ∨ ((L j t).2 : ℝ) = (L k u).2 ∨
          ((L i s).2 : ℝ) = (L k u).2) ∧
      ∀ i j s t, (L i s).1 = (L j t).1 → ((L i s).2 : ℝ) ≠ (L j t).2 →
        LinearIndependent ℝ ![projTangent L i s, projTangent L j t]) ∧
    IsGaussDiagramOfCrossings
      (fun i s j t => (L i s).1 = (L j t).1 ∧ ((L j t).2 : ℝ) < (L i s).2)
      (fun i s j t =>
        IsPositivePair (o.toFun (L i s).1) (projTangent L i s) (projTangent L j t))
      G

/-- `V` is the virtual link of the link `L` in the thickened surface `S × [0, 1]`, where `S` is a
compact surface with the orientation `o`; the surface may have a boundary and it need not be
connected.  For this every connected component of the thickened surface has to contain a point of
`L`.  The link is taken up to isotopy: there is a link `L'` in the interior of the thickened
surface, isotopic to `L` as an oriented link, whose projection to the surface is regular, and a
Gauss diagram `G` of this projection is one of the Gauss diagrams of `V`.  The Gauss diagram has
a circle for each component of the link and an arrow for each crossing of the projection, from
the upper branch to the lower one, with the sign of the crossing, as in
`Virtual.IsGaussDiagramOfProjection`; the virtual link `V` has as many components as the link.
The relation holds as soon as one regular projection of one isotopic link gives a diagram of
`V`; that only one virtual link is obtained in this way is a theorem, which the relation does not
assert.

See more: kuperberg-what-is-a-virtual-link p.1
See more: kuperberg-what-is-a-virtual-link p.2
Convention: a relation, since that a regular projection exists after an isotopy and that the virtual link does not depend on it are theorems; false if a component of the surface contains no part of the link; the link that is projected misses the boundary of the thickened surface; links are oriented. -/
def HasVirtualLink [IsManifold I ∞ S] [T2Space S] [CompactSpace S] [Fact (finrank ℝ E = 2)]
    (o : Manifold.Orientation I S) (L : Knot.Link (I.prod (𝓡∂ 1)) (S × unitInterval) n)
    (V : VirtualLink n) : Prop :=
  (∀ x : S × unitInterval, ∃ i t, L i t ∈ connectedComponent x) ∧
    ∃ (L' : Knot.Link (I.prod (𝓡∂ 1)) (S × unitInterval) n) (G : GaussDiagramB n),
      L.Equivalent L' ∧ (∀ i t, L' i t ∉ (I.prod (𝓡∂ 1)).boundary (S × unitInterval)) ∧
        IsGaussDiagramOfProjection o L' G ∧ G ∈ V.diagrams

end Virtual
