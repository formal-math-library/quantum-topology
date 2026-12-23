import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Surgery on a surface along discs

Let `D` be an embedded disc in a 4-manifold that meets a surface `F` in its boundary circle. If the
framing of `D` which `F` gives along this circle extends over `D`, the surface can be surgered: a
band of `F` around the circle is cut out, and the two new boundary circles are filled with discs
next to `D`.

## Main definitions

* `Published3.Surface.IsFramedDisc e F`: the parametrisation `e` of an open set belongs to a disc
  with such a framing.
* `Published3.Surface.surgery e F`: the surface surgered along a family of discs.
-/

open Set

namespace Published3.Surface

/-- The coordinates `(z, s, t)` near a disc in a 4-manifold: a point `z` of the plane and two real
numbers. -/
abbrev DiscCoordinates : Type := EuclideanSpace ℝ (Fin 2) × ℝ × ℝ

variable {M : Type*} [TopologicalSpace M]

/-- The map `e` parametrises a neighbourhood of a **framed disc** for the surface `F` in a
4-manifold. The domain of `e` consists of the triples `(z, s, t)` of a point `z` of the plane with
`‖z‖ < 2` and two real numbers `s` and `t`. The disc is the image of the points `(z, 0, 0)` with
`‖z‖ ≤ 1`, and the coordinates `s` and `t` give its framing. Within the neighbourhood the surface is
the annulus of the points `(z, s, 0)` with `‖z‖ = 1`. So it meets the disc in the boundary circle,
where the coordinate `s` runs along `F` and the coordinate `t` across `F`.

See more: kronheimer-mrowka-tait-colorings-instanton p.37
Convention: topological discs and surfaces; that `F` is transverse to the disc and that the framing along the boundary extends is expressed by the coordinates of the neighbourhood. -/
structure IsFramedDisc (e : OpenPartialHomeomorph DiscCoordinates M) (F : Set M) : Prop where
  /-- The coordinates `z`, `s`, `t` take all values with `‖z‖ < 2`. -/
  source_eq : e.source = {p | ‖p.1‖ < 2}
  /-- The surface is the annulus `‖z‖ = 1`, `t = 0`. -/
  mem_iff : ∀ z s t, ‖z‖ < 2 → (e (z, s, t) ∈ F ↔ ‖z‖ = 1 ∧ t = 0)

/-- The **surgery** on the surface `F` along the framed discs with the neighbourhoods `e i`. For
each disc the band of the points `(z, s, 0)` of `F` with `‖z‖ = 1` and `-1 < s < 1` is cut out, and
its two boundary circles are filled: by the points `(z, 1, 0)` and by the points `(z, -1, 0)` with
`‖z‖ ≤ 1`.

See more: kronheimer-mrowka-tait-colorings-instanton p.37
Convention: along any number of discs at once, their neighbourhoods being disjoint; the source has one disc. -/
def surgery {ι : Type*} (e : ι → OpenPartialHomeomorph DiscCoordinates M) (F : Set M) : Set M :=
  (F \ ⋃ i, e i '' {p | ‖p.1‖ = 1 ∧ |p.2.1| < 1 ∧ p.2.2 = 0}) ∪
    ⋃ i, e i '' {p | ‖p.1‖ ≤ 1 ∧ |p.2.1| = 1 ∧ p.2.2 = 0}

end Published3.Surface
