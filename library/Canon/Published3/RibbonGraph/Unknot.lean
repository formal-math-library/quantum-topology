/-
The coloured unknot as a ribbon graph of space, and ribbon graphs of space in the 3-sphere.
-/
import Canon.Lemmas.RibbonGraph.SphereGraph

/-!
# The coloured unknot

A knot with a framing and a colour is a ribbon graph with a single annulus.  The simplest one is
the unknot with framing zero.  Closed ribbon graphs of space are the ribbon diagrams of the cube
without ends, and `ℝ³` lies in the 3-sphere as the complement of a point, so that a ribbon graph of
space is one of the 3-sphere as well.

## Main definitions

* `Published3.RibbonGraph.unknot X`: the unknot coloured by `X`, in space.
* `Published3.RibbonGraph.toSphere D`: the ribbon graph of the 3-sphere given by the ribbon graph
  `D` of space.
-/

open CategoryTheory MonoidalCategory RibbonGraphB
open scoped Manifold

universe v u

noncomputable section

namespace Published3.RibbonGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The **unknot coloured by `X`** as a ribbon graph of space: one annulus of colour `X`, without
coupons.  Its core is the horizontal circle of radius `1/4` around the centre of the cube, run
counterclockwise when seen from above, and the annulus lies flat in the plane of this circle, which
is the blackboard framing of a round circle and has framing number zero.

See more: costantino-geer-patureau-surgery-non-semisimple p.12
See more: bcgp-non-semisimple-tqft p.26
Convention: space is the open cube; the framing vector is the normal `(0, 0, 1)` to the band, and the annulus is directed as its core is parametrised. -/
def unknot (X : C) : Diagram (Boundary.empty : Boundary C) Boundary.empty :=
  { Diagram.roundAnnulus X true with
    strand := fun _ s => (1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * s),
      1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * s), 1 / 2)
    framing := fun _ _ => (0, 0, 1) }

/-- The closed ribbon graph `D` of space seen as a ribbon graph of the 3-sphere `S³ = ℝ³ ∪ {∞}`.
Its points are the images of the points of `D` under the inverse stereographic projection, its
ribbons are the images of those of `D` with their colours, directions and framings, and its coupons
are the images of the coupons of `D` with their colours.

See more: costantino-geer-patureau-surgery-non-semisimple p.11
See more: standard textbooks
Convention: the projection is from the pole `(0, 0, 0, 1)` of the unit sphere of `ℝ⁴`, whose standard orientation it respects; tangent and framing vectors are carried over by the differential. -/
def toSphere (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    InManifold C (Manifold.sphereOrientation 3) where
  carrier := (fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) '' D.support
  strands := (Figure.image (𝓡 3)
    (fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) D.figure).1
  coupons := (Figure.image (𝓡 3)
    (fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) D.figure).2
  exists_drawing := Or.inr ⟨sphereDrawing D, rfl, rfl⟩

end Published3.RibbonGraph

end
