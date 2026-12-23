import Canon.CombinatorialMap.Branching
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Submonoid.Defs

/-!
# Normal curves on a triangulated surface

A closed oriented surface with a triangulation, in the wide sense in which a triangle may meet
itself, is a combinatorial map `M` all of whose faces are triangles, that is, whose dual is
trivalent. A family of disjoint simple closed curves on the surface is normal when it avoids the
vertices and meets every triangle in arcs that each cut off one corner. Up to an isotopy that
preserves the triangulation it is known from the numbers of arcs at the corners, and these numbers
are subject to one equation for each edge.

A corner of a triangle is named by the dart `d` that starts there with the triangle on its left.
The next corner of the triangle in the positive sense is then that of `M.dual.rot d`.

## Main definitions

* `Published3.CombinatorialMap.sideWeight`: the number of crossings with a side of a triangle.
* `Published3.CombinatorialMap.cornerCoordinates`: the vectors that satisfy the matching equations.
* `Published3.CombinatorialMap.NormalMulticurve`: the oriented normal multicurves.
* `Published3.CombinatorialMap.NormalMulticurve.corners`: the corner coordinates of a multicurve.
-/

namespace Published3

namespace CombinatorialMap

variable {D V E F : Type*} [Finite D]

/-- The number of times that a normal curve on a triangulated surface crosses the edge of the
dart `d`, when `w` gives the number of its arcs at each corner. The arcs that cross this side of
the triangle on the left of `d` are those that cut off one of the two corners at the ends of the
side: the corner at which `d` starts and the next one, at which it ends.

See more: moon-wong-roger-yang-skein p.15
Convention: the corner `w d` is the one at which `d` starts, with the triangle on its left. -/
def sideWeight (M : CombinatorialMapB D V E F) (w : D → ℕ) (d : D) : ℕ :=
  w d + w (M.dual.rot d)

/-- The corner coordinates of the normal curves on a triangulated closed oriented surface: the
vectors `w` of natural numbers, one for each corner of each triangle, that satisfy the matching
equation of every edge. The equation says that the two triangles at the edge count the same number
of crossings with it.

See more: moon-wong-roger-yang-skein p.15
Convention: a corner is named by the dart that starts there with the triangle on its left; for a map `M` with other faces than triangles the same equations stand as a default. -/
def cornerCoordinates (M : CombinatorialMapB D V E F) : AddSubmonoid (D → ℕ) where
  carrier := {w | ∀ d, sideWeight M w (M.flip d) = sideWeight M w d}
  zero_mem' _ := rfl
  add_mem' {v w} hv hw d := by
    have h1 := hv d
    have h2 := hw d
    simp only [sideWeight, Pi.add_apply] at h1 h2 ⊢
    omega

/-- The crossings of a family of arcs with the side `d` of the triangle on the left of `d`, in
order from the start of `d` to its end. The value `true` stands for a crossing out of the triangle
and `false` for one into it. -/
def sideCrossings (M : CombinatorialMapB D V E F) (arcs : D → List Bool) (d : D) : List Bool :=
  (arcs d).map not ++ (arcs (M.dual.rot d)).reverse

/-- An oriented normal multicurve on a triangulated closed oriented surface: a finite disjoint
union of oriented simple closed curves that avoid the vertices and meet each triangle in arcs that
cut off one corner, up to an isotopy that preserves the triangulation. It is given by the list, for
each corner, of the directions of the arcs that cut it off, beginning with the arc nearest to the
corner: `true` for an arc that turns anticlockwise around the corner, with the corner on its left,
and `false` for one that turns clockwise. On each edge the crossings seen from the two triangles
agree in number, order and direction.

See more: ghrs-1-efficient-triangulations p.18
Convention: a corner is named by the dart that starts there with the triangle on its left; the empty multicurve is included; for a map `M` with other faces than triangles the same data stand as a default. -/
@[ext]
structure NormalMulticurve (M : CombinatorialMapB D V E F) where
  /-- The directions of the arcs at a corner, from the corner outwards. -/
  arcs : D → List Bool
  /-- The two triangles at an edge see the same crossings. -/
  glue : ∀ d, sideCrossings M arcs (M.flip d) = (sideCrossings M arcs d).reverse.map not

/-- The corner coordinates of a normal multicurve: the number of its arcs at each corner.

See more: moon-wong-roger-yang-skein p.15 -/
def NormalMulticurve.corners {M : CombinatorialMapB D V E F} (γ : NormalMulticurve M) :
    cornerCoordinates M :=
  ⟨fun d => (γ.arcs d).length, fun d => by
    simpa only [sideCrossings, sideWeight, List.length_append, List.length_map,
      List.length_reverse] using congrArg List.length (γ.glue d)⟩

end CombinatorialMap

end Published3
