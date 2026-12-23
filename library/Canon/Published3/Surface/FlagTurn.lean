import Canon.Published3.Surface.FlagSurface

/-!
# The rotation about the vertices of a surface

Around an inner vertex of a surface glued from polygons the edges and the faces follow one another.
On the flags the step from one edge to the next is the product of two switches.

## Main definitions

* `Published3.FlagSurface.turn`: the rotation about the vertices.
-/

namespace Published3.FlagSurface

variable {Φ : Type*}

/-- The **rotation about the vertices** of a surface given by flags.  It keeps the vertex of a flag
and takes its edge to the next one: first the flag passes through its face to the other edge there,
and then across this edge to the next face.

See more: standard notion (Jones and Poulton, Maps admitting trialities but not dualities, arXiv:0911.2672, §2
(r_0, r_1, r_2); §3 (after Jones and Singerman, 1978); Kawarabayashi, Mohar, Nedela and Zeman,
Automorphism groups of maps in linear time, arXiv:2008.01616)
Convention: a flag turns towards its own face, so the two flags of an edge at a vertex turn in opposite senses; at an edge on the boundary the flag stays in its face and turns back. -/
def turn (S : FlagSurface Φ) : Equiv.Perm Φ :=
  S.switch 2 * S.switch 1

end Published3.FlagSurface
