import Canon.Knot.TorusKnot
import Canon.Knot.Satellite

/-!
# Classes of knots in the 3-sphere: torus knots and satellite knots

A knot is a map `f : Circle → S³` of the circle into the unit sphere of `ℝ⁴`.

## Main definitions

* `IsTorusKnot f`: the knot `f` is a torus knot. It is a simple closed curve whose image is a
  torus knot in the sense of `Knot.IsTorusKnot`, the notion for subsets of the sphere.
* `KnotTube.IsSatellite f`: the knot `f` is a satellite knot. It is a simple closed curve whose
  image is a satellite knot in the sense of `Knot.IsSatellite`, the notion for subsets of the
  sphere.
-/

noncomputable section

open Topology

/-- A knot `f : S¹ → S³` is a *torus knot* if it is a simple closed curve, that is a continuous
injective map of the circle into the 3-sphere, and its image is a torus knot in the sense of
`Knot.IsTorusKnot`: an ambient isotopy of the 3-sphere moves it onto a simple closed curve lying
on the standard unknotted torus, the Clifford torus `x₀² + x₁² = x₂² + x₃²`.

See more: purcell-hyperbolic-knot-theory p.19
Convention: a knot is a continuous injective map of the circle into the unit sphere of ℝ⁴; the unknotted torus is the Clifford torus, the boundary of a tube about the unknot x₂ = x₃ = 0; equivalent knots are ambient isotopic ones, as for `Knot.IsTorusKnot`; the unknot is a torus knot. -/
def IsTorusKnot (f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop :=
  Continuous f ∧ Function.Injective f ∧ Knot.IsTorusKnot (Set.range f)

/-- A knot `f : S¹ → S³` is a *satellite knot* if it is a simple closed curve, that is a
continuous injective map of the circle into the 3-sphere, and its image is a satellite knot in
the sense of `Knot.IsSatellite`: the image of a pattern, a tame knot of the solid torus `S¹ × D²`
that lies in no ball of the solid torus and is not isotopic to its core, under an embedding of
the solid torus in the 3-sphere whose core circle goes to a non-trivial knot, the companion.

The image of the boundary torus `S¹ × S¹` of the solid torus is then a torus in the complement
of the knot: it bounds the tube around the companion, and the knot lies inside the tube.

See more: purcell-hyperbolic-knot-theory p.163
See more: purcell-hyperbolic-knot-theory p.162
See more: purcell-hyperbolic-knot-theory p.163
See more: purcell-hyperbolic-knot-theory p.164
Convention: a knot is a continuous injective map of the circle into the unit sphere of ℝ⁴; of the two descriptions of a satellite knot that the source gives as equivalent, by an incompressible torus in the complement that is not boundary parallel and by a pattern and a non-trivial companion, the second is taken, as for `Knot.IsSatellite`. -/
def KnotTube.IsSatellite (f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop :=
  Continuous f ∧ Function.Injective f ∧ Knot.IsSatellite (Set.range f)
