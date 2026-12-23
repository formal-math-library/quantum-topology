import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Polygonal presentations of surfaces

A surface is presented by polygons whose sides carry signed letters: sides with the same letter are
glued together.

## Main definitions

* `Published2.PolygonalPresentation ι L`: polygonal presentations.
* `PolygonalPresentation.Side`: the sides of the polygons, with their labels
  (`PolygonalPresentation.Side.label`) and parametrisations (`PolygonalPresentation.Side.point`).
* `PolygonalPresentation.Realisation`: the presented surface, the quotient by the gluing relation
  (`PolygonalPresentation.Glue`).
* `PolygonalPresentation.freeBoundary`: its boundary, made of the sides that are not glued to
  another side.
-/

open Metric Real

namespace Published2

/-- A **polygonal presentation**: a family of polygons, indexed by `ι`, whose sides are labelled by
signed letters. The word of a polygon lists the labels of its sides in counterclockwise order. The
label `(a, true)` is the letter `a`, on a side that is directed counterclockwise, and `(a, false)`
is its inverse, on a side that is directed clockwise.

Convention: polygons with one or two sides are allowed, the family may be infinite, and a letter may label any number of sides, even none.

Original citation: Lee, Introduction to Topological Manifolds.
See more: Gallier, The Classification Theorem for Compact Surfaces And A Detour On Fractals,
arXiv:0805.0562, Definition 5.1.1 and Section 5.2; Erickson, One-Dimensional Computational Topology,
Surface Maps; Colin de Verdière, Computational topology of graphs on surfaces, arXiv:1702.05358 -/
structure PolygonalPresentation (ι L : Type*) where
  /-- The labels of the sides of a polygon, in counterclockwise order. -/
  word : ι → List (L × Bool)
  /-- Every polygon has a side. -/
  word_ne_nil : ∀ i, word i ≠ []

namespace PolygonalPresentation

variable {ι L : Type*} (P : PolygonalPresentation ι L)

/-- The **sides** of the polygons of a polygonal presentation: a side is given by its polygon and by
its number in the word of this polygon.

Original citation: Lee, Introduction to Topological Manifolds.
See more: Gallier, The Classification Theorem for Compact Surfaces And A Detour On Fractals,
arXiv:0805.0562, Definition 5.1.1 and Section 5.2; Erickson, One-Dimensional Computational Topology,
Surface Maps; Colin de Verdière, Computational topology of graphs on surfaces, arXiv:1702.05358 -/
abbrev Side := Σ i, Fin (P.word i).length

variable {P}

/-- The **label** of a side of a polygonal presentation: a letter with its sign.

Original citation: Lee, Introduction to Topological Manifolds.
See more: Gallier, The Classification Theorem for Compact Surfaces And A Detour On Fractals,
arXiv:0805.0562, Definition 5.1.1 and Section 5.2; Erickson, One-Dimensional Computational Topology,
Surface Maps; Colin de Verdière, Computational topology of graphs on surfaces, arXiv:1702.05358 -/
def Side.label (s : P.Side) : L × Bool := (P.word s.1)[s.2]

/-- The **parametrisation of a side** by the interval from `0` to `1`, counterclockwise. A polygon
with `n` sides is the closed unit disc, and its sides are `n` consecutive arcs of equal length of
the unit circle, the first of which begins at the point `1`. For other times the parametrisation
runs on around the circle.

Original citation: Lee, Introduction to Topological Manifolds.
See more: Gallier, The Classification Theorem for Compact Surfaces And A Detour On Fractals,
arXiv:0805.0562, Definition 5.1.1 and Section 5.2 -/
noncomputable def Side.point (s : P.Side) (t : ℝ) : Σ _ : ι, closedBall (0 : ℂ) 1 :=
  ⟨s.1, Circle.exp (2 * π * ((s.2 + t) / (P.word s.1).length)),
    mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩

variable (P)

/-- The **gluing relation** of a polygonal presentation, on the disjoint union of its polygons:
sides with the same letter are glued along their whole length such that their directions agree.

Original citation: Lee, Introduction to Topological Manifolds.
See more: Gallier, The Classification Theorem for Compact Surfaces And A Detour On Fractals,
arXiv:0805.0562, Definition 5.1.1 and Section 5.2; Erickson, One-Dimensional Computational Topology,
Surface Maps; Colin de Verdière, Computational topology of graphs on surfaces, arXiv:1702.05358 -/
inductive Glue : (Σ _ : ι, closedBall (0 : ℂ) 1) → (Σ _ : ι, closedBall (0 : ℂ) 1) → Prop
  /-- If two sides have the same signed letter, both are run through counterclockwise. -/
  | same (s s' : P.Side) (h : s.label = s'.label) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    Glue (s.point t) (s'.point t)
  /-- If two sides have inverse signed letters, one of them is run through clockwise. -/
  | inverse (s s' : P.Side) (h : s.label = (s'.label.1, !s'.label.2)) (t : ℝ)
    (ht : t ∈ Set.Icc 0 1) : Glue (s.point t) (s'.point (1 - t))

/-- The **realisation** of a polygonal presentation: the quotient space of the disjoint union of its
polygons in which sides with the same letter are glued. It is a compact surface, possibly with
boundary, if there are finitely many polygons and no letter labels more than two sides.

Original citation: Lee, Introduction to Topological Manifolds.
See more: Gallier, The Classification Theorem for Compact Surfaces And A Detour On Fractals,
arXiv:0805.0562, Definition 5.1.1 and Section 5.2; Erickson, One-Dimensional Computational Topology,
Surface Maps; Colin de Verdière, Computational topology of graphs on surfaces, arXiv:1702.05358 -/
def Realisation := Quot P.Glue

noncomputable instance : TopologicalSpace P.Realisation :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The **free boundary** of the realisation of a polygonal presentation: the image of the free
sides, those whose letter labels no other side. Their end points belong to it.

See more: Gallier, The Classification Theorem for Compact Surfaces And A Detour On Fractals,
arXiv:0805.0562, Definition 5.1.2 -/
def freeBoundary : Set P.Realisation :=
  {x | ∃ s : P.Side, (∀ s' : P.Side, s'.label.1 = s.label.1 → s' = s) ∧
    ∃ t ∈ Set.Icc (0 : ℝ) 1, x = Quot.mk _ (s.point t)}

end PolygonalPresentation

end Published2
