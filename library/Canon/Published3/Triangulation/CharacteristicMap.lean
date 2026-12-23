/-
The map of a tetrahedron into the space glued from tetrahedra.
-/
import Canon.Topology.PiecewiseLinear.Pachner
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Characteristic maps

A triangulation is given by tetrahedra whose faces are glued in pairs. The quotient map from the
disjoint union of the tetrahedra to the glued space is a map on each tetrahedron.

## Main definitions

* `Published3.characteristicMap g t`: the map of the tetrahedron `t` into the space of the gluing
  `g`. -/

namespace Published3

/-- The **characteristic map** of the tetrahedron `t` in the triangulation given by the gluing `g`:
the restriction to `t` of the quotient map from the disjoint union of the tetrahedra to the glued
space. It takes the vertices, edges and faces of `t` to those of the triangulation. It is injective
inside the tetrahedron, and points of the faces may be identified.

See more: chen-yang-volume-conjectures-rt-tv p.3
Convention: the tetrahedron is the standard simplex with barycentric coordinates; any gluing of the faces in pairs is allowed. -/
def characteristicMap {τ : Type*} (g : TetrahedralGluing τ) (t : τ) :
    C(stdSimplex ℝ (Fin 4), g.space) where
  toFun y := Quot.mk g.Glued ⟨t, y⟩
  continuous_toFun := continuous_quot_mk.comp continuous_sigmaMk

end Published3
