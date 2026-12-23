/-
Curves on a surface that are isotopic relative to a set of marked points.
-/
import Canon.Published2.AmbientIsotopy.Basic

/-!
# Isotopy of curves relative to marked points

Two simple closed curves on a surface with marked points are isotopic relative to these points when
one can be moved onto the other by an isotopy of the surface that never moves a marked point.

## Main definition

* `Published2.CurveIsotopy.IsotopicRel I P S T`: an ambient isotopy that fixes `P` carries `S` onto
  `T`.
-/

open scoped Manifold

namespace Published2.CurveIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- The subsets `S` and `T` of the manifold `M`, for instance two simple closed curves on a surface,
are *isotopic relative to* the subset `P` of `M`: some ambient isotopy of `M` fixes every point of
`P` at all times and carries `S` onto `T` at time `1`.

Original citation: Farb, Margalit, A Primer on Mapping Class Groups.
See more: Bonk, Hlushchanka and Iseli, Eliminating Thurston obstructions and controlling dynamics on
curves, arXiv:2105.06938, Section 2, before Lemma 2.1; Friedl, Nagel, Orson and Powell, A survey of
the foundations of four-manifold theory in the topological category, arXiv:1910.07372, Definition
2.6
Convention: isotopy is smooth isotopy of the whole surface; a curve is the set of its points, without parametrisation or direction. -/
def IsotopicRel (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (P S T : Set M) : Prop :=
  ∃ F : AmbientIsotopy I M, (∀ t, ∀ p ∈ P, F.stage t p = p) ∧ F.stage 1 '' S = T

end Published2.CurveIsotopy
