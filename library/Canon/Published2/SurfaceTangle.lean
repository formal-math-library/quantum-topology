/-
Framed tangles of a surface with boundary, with labelled ends, and their isotopy classes.
-/
import Canon.Skein.TangleMonoid

/-!
# Tangles of a surface with boundary

A tangle of a surface `S` with boundary is a compact framed unoriented one-dimensional submanifold
of the thickened surface `S × ℝ` that meets the boundary exactly in its end points.  The framing is
vertical at the end points, and the end points over one boundary edge have distinct heights.  Each
end may carry a label.  With the two signs as labels these are the stated tangles of the surface,
`Skein.StatedSurfaceTangle I S`; with a single label they are the tangles themselves.

The stated skein algebra is spanned by the isotopy classes of the stated tangles, and the empty
tangle represents its unit.

## Main definitions

* `Published2.SurfaceTangle.IsPresentation I c a`: the bands `c i` and `a j` form a tangle.
* `Published2.SurfaceTangle I S L`: the type of tangles of `S` whose ends are labelled in `L`.
* `Published2.SurfaceTangle.empty I S L`: the empty tangle.
* `Published2.SurfaceTangle.IsotopyStep T T'`: a smooth isotopy of tangles leads from `T` to `T'`.
* `Published2.SurfaceTangle.IsIsotopic T T'`: isotopy of tangles, an equivalence relation.
* `Published2.SurfaceTangle.IsotopyClass I S L`, `Published2.SurfaceTangle.IsotopyClass.mk T`: the
  type of isotopy classes of tangles, and the class of a tangle.
-/

open scoped Manifold ContDiff

namespace Published2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- The set of points over which a tangle of the surface `S` may end: the boundary of `S`, whose
connected components are the boundary edges. -/
abbrev SurfaceTangle.endLocus (I : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S]
    [ChartedSpace H S] : Set S :=
  I.boundary S

/-- The bands `c i` and `a j` in the thickened surface `S × ℝ` *present a tangle* of `S`.  The
`c i` are the framed closed components: disjoint embedded annuli over the interior of `S`.  The
`a j` are the framed arcs: disjoint embedded rectangles that meet the boundary exactly in their two
ends.  Each end is a vertical segment, run through upwards, and two ends over the same boundary edge
have no height in common.

See more: le-triangular p.5
See more: costantino-le-stated-skein p.11
Convention: a framed curve is given by a band; S is any manifold with boundary modelled on I, its boundary edges are the connected components of the boundary, and heights are any reals. -/
def SurfaceTangle.IsPresentation (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ} (c : Fin n → ℝ × ℝ → S × ℝ)
    (a : Fin m → ℝ × ℝ → S × ℝ) : Prop :=
  Skein.IsTangleParam I (SurfaceTangle.endLocus I S) c a

/-- The type of framed tangles of the surface `S` with labels in `L` at their ends.  A tangle is
recorded by the set of points of its bands, presented as in
`Published2.SurfaceTangle.IsPresentation`, and by the sets of points of the ends with each label.

See more: le-triangular p.5
See more: le-triangular p.6
See more: costantino-le-stated-skein p.12
Convention: the labels come from any type L: the two signs for the stated tangles of the sources, a single label for their tangles without states. -/
abbrev SurfaceTangle (I : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (L : Type*) : Type _ :=
  Skein.StatedTangle I (SurfaceTangle.endLocus I S) L

namespace SurfaceTangle

variable (I : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] (L : Type*)

/-- The empty tangle of the surface `S`: it has no component, no point and no end.

See more: le-triangular p.5
See more: costantino-le-stated-skein p.11 -/
def empty : SurfaceTangle I S L :=
  Skein.StatedTangle.empty I _ _

variable {I S L}

/-- A smooth isotopy of tangles leads from `T` to `T'`: a family of tangles of `S`, depending
smoothly on a parameter `u`, with `T` at `u = 0` and `T'` at `u = 1`, in which every end keeps its
label.

See more: le-triangular p.5
See more: costantino-le-stated-skein p.11 -/
def IsotopyStep (T T' : SurfaceTangle I S L) : Prop :=
  Skein.StatedTangle.IsotopicB T T'

/-- The tangles `T` and `T'` of the surface `S` are *isotopic*: a finite chain of smooth isotopies
of tangles, each run forwards or backwards, leads from `T` to `T'`.

See more: le-triangular p.5
See more: costantino-le-stated-skein p.11 -/
def IsIsotopic (T T' : SurfaceTangle I S L) : Prop :=
  Relation.EqvGen IsotopyStep T T'

variable (I S L) in
/-- The type of isotopy classes of tangles of the surface `S` with labels in `L`.

See more: le-triangular p.7
See more: costantino-le-stated-skein p.12 -/
abbrev IsotopyClass : Type _ :=
  Quot (IsotopyStep (I := I) (S := S) (L := L))

/-- The isotopy class of a tangle.

See more: le-triangular p.7
See more: costantino-le-stated-skein p.12 -/
def IsotopyClass.mk (T : SurfaceTangle I S L) : IsotopyClass I S L :=
  Quot.mk _ T

end SurfaceTangle

end Published2
