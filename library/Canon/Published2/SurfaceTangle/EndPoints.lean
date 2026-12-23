/-
Tangles with prescribed end points on the surface.
-/
import Canon.Published2.SurfaceTangle

/-!
# Tangles with prescribed end points

The skein modules of a surface `S` with marked points on its boundary are spanned by tangles with
ends over these points.  Here the points of the boundary of `S` are prescribed over which the tangle
ends, with the number of ends over each, and the heights of its ends are free.

## Main definitions

* `Published2.SurfaceTangle.HasEndsOver T x`: the tangle `T` has one end over each of the points
  `x i` of the surface and no other ends.
-/

open scoped Manifold ContDiff

namespace Published2.SurfaceTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {L : Type*}

/-- The tangle `T` of the surface `S` has its *ends over the points* `x i`, one end over each of
them.  That is, the ends can be numbered by the indices `i` in such a way that the end with number
`i` lies over `x i`; a point that occurs several times among the `x i` has as many ends over it.  An
end is a vertical segment, a connected component of the set of points of `T` over the boundary of
`S`.

See more: le-triangular p.28
See more: le-roots-of-unity p.4
See more: przytycki-fundamentals-kbsm p.13
Convention: the heights of the ends are free, as for the `P`-tangles of the first source, which may have any number of ends over each marked point; the relative framed links of the second have one end over each, at height `0`. -/
def HasEndsOver (T : SurfaceTangle I S L) {ι : Type*} (x : ι → S) : Prop :=
  ∃ e : ι ≃ ConnectedComponents ↥(T.1.1 ∩ Prod.fst ⁻¹' I.boundary S),
    ∀ p, p.1.1 = x (e.symm (ConnectedComponents.mk p))

end Published2.SurfaceTangle
