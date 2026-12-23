/-
Subtangles: some of the components of a tangle.
-/
import Canon.Lemmas.Links2.SurfaceTangle.Subtangle

/-!
# Subtangles

The components of a tangle are framed circles and framed arcs.  Any choice of them forms a tangle
again, as the components of a link form sublinks.

## Main definitions

* `Published2.SurfaceTangle.subtangle T K`: the tangle formed by the components in `K` of the tangle
  `T`.
-/

open scoped Manifold ContDiff

namespace Published2.SurfaceTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {L : Type*}

/-- The *subtangle* of the tangle `T` with the components in `K`.  It has the framing of `T`, and
its ends have the labels that they have in `T`.  For a tangle without ends it is a sublink.

See more: standard textbooks
Convention: the components of a tangle are the connected components of its set of points, and K is any set of them. -/
def subtangle (T : SurfaceTangle I S L) (K : Set (ConnectedComponents ↥T.1.1)) :
    SurfaceTangle I S L :=
  ⟨(Subtype.val '' (ConnectedComponents.mk ⁻¹' K),
    fun l => T.1.2 l ∩ Subtype.val '' (ConnectedComponents.mk ⁻¹' K)),
    isStatedTangle_components T K⟩

end Published2.SurfaceTangle
