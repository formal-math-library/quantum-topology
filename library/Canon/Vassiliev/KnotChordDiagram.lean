/-
The chord diagram of a singular knot, as a chord diagram of the order given by the double points.
-/
import Canon.Vassiliev.Symbol
import Canon.Lemmas.ChordDiagram.Endpoints

/-!
# The chord diagram of a singular knot

A singular knot in `ℝ³` with `n` double points marks `n` pairs of points on its parametrising
circle: the two preimages of each double point. The circle with these pairs, up to the
diffeomorphisms that keep its direction, is a chord diagram of order `n`, the chord diagram of the
singular knot.

## Main definitions

* `Knot.MarkedSingularLink.knotChordDiagram K`: the chord diagram of the singular knot `K`, an
  element of the set of chord diagrams of order `n` on one circle.
-/

open scoped Manifold

namespace Knot

namespace MarkedSingularLink

/-- The chord diagram `σ(K)` of a singular knot `K` in `ℝ³` with `n` double points: the chord
diagram on one circle with `n` chords whose `j`-th chord joins the two points of the circle that
`K` maps to the `j`-th double point. It is given as an element of the set of the chord diagrams
of order `n` on one circle. The feet of the chords are met along the circle in the order of
their parameters in `[0, 2π)`, so in the direction of the increasing parameter; the diagram
`ChordDiagram.ofEndpoints` of such a configuration of feet does not change under the
diffeomorphisms of the circle that keep this direction.

See more: cdm-vassiliev-book p.80
See more: cdm-vassiliev-book p.80
Convention: the marking of `K` only indexes the chords, the value depends on the singular knot alone; the circle is the line modulo `2π` with the direction of the increasing parameter, the counterclockwise one of the unit circle, and a point of it is placed by its parameter `θ`, `0 ≤ θ < 2π`; the set `A_n` is the type of the chord diagrams on one circle whose order is `n`. -/
noncomputable def knotChordDiagram {n : ℕ}
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 n) :
    {D : ChordDiagram.OnCircles 1 // D.order = n} :=
  ⟨ChordDiagram.ofEndpoints fun j b => (0, toIcoMod Real.two_pi_pos 0 (K.branch j b).2),
    ChordDiagram.order_ofEndpoints _⟩

end MarkedSingularLink

end Knot
