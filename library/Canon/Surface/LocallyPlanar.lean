/-
Locally planar punctured surfaces.
-/
import Canon.Surface.IdealTriangulation
import Canon.Surface.Punctured

/-!
# Locally planar surfaces

The edges of an ideal triangulation of a punctured surface form a graph whose vertices are the
punctures.  A punctured surface is locally planar when it has an ideal triangulation whose graph has
no cycle of one or of two edges, and is not the sphere with three punctures.

The introduction of the paper of Moon and Wong (p. 3) describes these surfaces by ideal
triangulations without self-folded edges and triangles.  Such a triangulation may have two edges
with the same ends, so this describes more surfaces than the definition on p. 12.  Both notions are
here, and the tests compare them.

## Main definitions

* `Surface.IdealTriangulation.ends ι T e`: the ends of the edge `e`.
* `Surface.IsLocallyPlanar ι`: the punctured surface presented by `ι` is locally planar.
* `Surface.IsWeaklyLocallyPlanar ι`: it is locally planar in the wider sense of the introduction.
-/

namespace Surface

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]

/-- The ends of the edge `e` of an ideal triangulation `T` of a punctured surface, which `ι`
includes in the closed surface: the punctures in the closure of the edge. -/
def IdealTriangulation.ends {F E : Type*} (ι : S → Sbar) (T : IdealTriangulation S F E) (e : E) :
    Set Sbar :=
  closure (ι '' T.edgeSet e) ∩ (Set.range ι)ᶜ

/-- The punctured surface, included by `ι` in the closed surface, is *locally planar*: it is not
the sphere with three punctures, and some ideal triangulation of it has no cycle of one edge and no
cycle of two edges.  So each edge has two ends, and different edges have different pairs of ends.

See more: moon-wong-roger-yang-skein p.12
See more: moon-wong-roger-yang-skein p.3
Convention: the definition is that of p. 12; the introduction (p. 3) allows cycles of two edges, see `Surface.IsWeaklyLocallyPlanar`; spaces that `ι` does not present as a punctured surface are not locally planar. -/
def IsLocallyPlanar (ι : S → Sbar) : Prop :=
  (∃ g n, IsPuncturedSurface ι g n ∧ ¬ (g = 0 ∧ n = 3)) ∧
    ∃ (F E : Type) (T : IdealTriangulation S F E),
      (∀ e, ¬ (T.ends ι e).Subsingleton) ∧ Function.Injective (T.ends ι)

/-- The punctured surface, included by `ι` in the closed surface, is *locally planar in the wider
sense*: it is not the sphere with three punctures, and some ideal triangulation of it has no
self-folded triangle and no self-folded edge.  A triangle is self-folded when two of its sides are
on one edge, and an edge is self-folded when it has only one end.

See more: moon-wong-roger-yang-skein p.3
Convention: the introduction calls these surfaces locally planar, although they are more than those of the definition on p. 12; an edge is self-folded when its two ends are at one puncture; spaces that `ι` does not present as a punctured surface are left out. -/
def IsWeaklyLocallyPlanar (ι : S → Sbar) : Prop :=
  (∃ g n, IsPuncturedSurface ι g n ∧ ¬ (g = 0 ∧ n = 3)) ∧
    ∃ (F E : Type) (T : IdealTriangulation S F E),
      (∀ f, Function.Injective (T.side f)) ∧ ∀ e, ¬ (T.ends ι e).Subsingleton

end Surface
