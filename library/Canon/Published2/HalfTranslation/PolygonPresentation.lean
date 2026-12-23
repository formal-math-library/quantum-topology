/-
Half-translation surfaces glued from plane polygons.
-/
import Canon.Lemmas.Jordan.Components
import Canon.Published2.Polygon.Simple
import Mathlib.Topology.UnitInterval

/-!
# Half-translation surfaces from polygons

A translation surface is made of finitely many polygons in the plane by gluing their sides in pairs
by translations.  For a half-translation surface the sides may also be glued by half turns, so that
the gluing maps are `z ↦ ± z + c`.

## Main definitions

* `Published2.HalfTranslation.PolygonPresentation`: polygons with a pairing of their sides.
* `Published2.HalfTranslation.PolygonPresentation.Surface`: the surface glued from the polygons,
  with the map `toSurface` of the polygons onto it.
-/

open Filter Set
open scoped Topology

namespace Published2.HalfTranslation

/-- A **polygonal presentation of a half-translation surface**: finitely many simple polygons in the
plane, whose vertices are listed counterclockwise, and a pairing of their sides, such that for each
pair a map `z ↦ ± z + c` takes one side to the other.  So paired sides are parallel and have the
same length.  They are glued by this map, and then the two polygons lie on different sides of the
common edge.  If all the signs are positive, this is a translation surface.

See more: standard textbooks
Convention: a side may be paired with itself; then the half turn about its midpoint folds it. There may be no polygon, and the surface need not be connected. -/
structure PolygonPresentation where
  /-- The polygons. -/
  Face : Type
  /-- There are finitely many polygons. -/
  finite_face : Finite Face
  /-- The number of sides of a polygon. -/
  numSides : Face → ℕ
  /-- The polygons as polygons in the plane. -/
  polygon : ∀ f, Polygon ℂ (numSides f)
  /-- No polygon meets itself. -/
  isSimple : ∀ f, Polygon.IsSimple (polygon f)
  /-- A polygon lies to the left of each of its sides: when the side is the interval from `0` to
  `1`, the points `1 / 2 + ε i` are inside for small `ε > 0`. -/
  left_mem_inside : ∀ f i, ∀ᶠ ε : ℝ in 𝓝[>] 0, polygon f i + (1 / 2 + ε * Complex.I) *
    (polygon f (finRotate _ i) - polygon f i) ∈ Jordan.inside ((polygon f).boundary ℝ)
  /-- The side to which a side is glued. -/
  pair : (Σ f, Fin (numSides f)) → Σ f, Fin (numSides f)
  /-- The sides are glued in pairs. -/
  pair_pair : ∀ s, pair (pair s) = s
  /-- Paired sides are glued by a map `z ↦ ± z + c`, which reverses their direction. -/
  exists_gluing : ∀ s, ∃ (σ : ℤˣ) (c : ℂ), ∀ t : ℝ,
    (polygon (pair s).1).edgePath ℝ (pair s).2 (1 - t) =
      ((σ : ℤ) : ℂ) * (polygon s.1).edgePath ℝ s.2 t + c

namespace PolygonPresentation

variable (P : PolygonPresentation)

/-- The closed region of the plane that is bounded by a polygon.

See more: standard textbooks -/
def region (f : P.Face) : Set ℂ :=
  Jordan.inside ((P.polygon f).boundary ℝ) ∪ (P.polygon f).boundary ℝ

/-- The point of a side of a polygon at the time `t`, when the side is run through at constant
speed, counterclockwise around the polygon.

See more: standard textbooks -/
noncomputable def sidePoint (s : Σ f, Fin (P.numSides f)) (t : unitInterval) : Σ f, P.region f :=
  ⟨s.1, (P.polygon s.1).edgePath ℝ s.2 t,
    Or.inr (mem_iUnion.2 ⟨s.2, mem_image_of_mem _ t.2⟩)⟩

/-- The **half-translation surface** glued from the polygons: the quotient space of their disjoint
union in which every side is glued to the one with which it is paired.

See more: standard textbooks -/
def Surface : Type :=
  Quot fun a b : Σ f, P.region f =>
    ∃ s t, a = P.sidePoint s t ∧ b = P.sidePoint (P.pair s) (unitInterval.symm t)

instance : TopologicalSpace P.Surface :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The map of the polygons onto the surface that is glued from them.

See more: standard textbooks -/
def toSurface (a : Σ f, P.region f) : P.Surface :=
  Quot.mk _ a

end PolygonPresentation

end Published2.HalfTranslation
