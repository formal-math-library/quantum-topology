/-
The objects at the vertices of the cube of resolutions of a tangle diagram.
-/
import Canon.BarNatan.DottedShifted

/-!
# The objects of the cube of resolutions

The complex of a tangle diagram is built from the resolutions at the vertices of a cube. Each of
them is shifted by the height of its vertex, so that the saddles along the edges get the degree `0`.

## Main definitions

* `Published2.TangleCube.vertexObject R T s`: the shifted resolution of `T` at the vertex `s`.
-/

namespace Published2.TangleCube

open BarNatan

/-- The **shifted resolution** `D_s{|s|}` at a vertex `s` of the cube of resolutions of a tangle
diagram `D`: the crossingless diagram `D_s` with the formal degree shift `|s|`, the number of
crossings with the `1`-smoothing.

See more: bpw-quantum-link-homology p.30
Convention: the diagram lies in a disk, and the resolution is an object of the category of dotted cobordisms over `R`, which has the flat tangles with formal degree shifts as its objects too. -/
noncomputable def vertexObject (R : Type) [CommRing R] {k : ℕ} (T : TangleDiagram k) (s : T.State) :
    ShiftedDotted R k :=
  ShiftedDotted.of R (T.smoothing s) (cubeHeight s)

end Published2.TangleCube
