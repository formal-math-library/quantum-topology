/-
The gluing map of an ideal triangulation.
-/
import Canon.Lemmas.Surface.PuncturedTriangulation

/-!
# The gluing map of an ideal triangulation

An ideal triangulation presents a surface as the quotient of finitely many disjoint triangles, whose
sides are glued in pairs.

## Main definition

* `Published2.IdealTriangulation.gluingMap T`: the map from the disjoint union of the triangles to
  the surface.
-/

open Surface

namespace Published2.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {P : Set S} {F E : Type*}
  (T : PuncturedIdealTriangulation S P F E)

/-- The **gluing map** of an ideal triangulation of the surface `S`: the map from the disjoint union
of its closed triangles to `S`, by which `S` is the quotient of the triangles with their sides glued
in pairs.

See more: le-yu-quantum-traces-sl p.64
See more: bonahon-wong-quantum-traces p.4
See more: le-quantum-teichmuller-trace-map p.8
Convention: the triangles are copies of the standard triangle, in barycentric coordinates; a side on the boundary of the surface is glued to no other side. -/
def gluingMap (p : (_ : F) × stdSimplex ℝ (Fin 3)) : S :=
  T.faceMap p.1 p.2

end Published2.IdealTriangulation
