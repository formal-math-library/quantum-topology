import Canon.Skein.Relative

/-!
# Framed points on the boundary of a 3-manifold

A framed point on the boundary of a manifold is an interval in the boundary, used in place of a
point: a relative framed link ends on the boundary in finitely many disjoint intervals.

* `Skein.IsFramedPoint I N A`: the set `A` is a framed point on the boundary of the region `N`.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- The subset `A` of the manifold `W` is a *framed point* on the boundary of the region `N` of
`W`: it is an interval lying in the boundary of `N`, that is, the image of `[-1, 1]` under a
smooth embedded arc with nowhere vanishing velocity that runs in the boundary of `N`. For `N`
all of `W` these are the intervals in the boundary of the manifold `W`.
See more: przytycki-fundamentals-kbsm p.13
Convention: the interval is a smooth arc, as the bands of a framed link are smooth; the manifold is given as a region `N` of a manifold `W`, the source's case being `N = Set.univ` with `W` a 3-manifold. -/
def IsFramedPoint [T2Space W] [IsManifold I ∞ W] (N : Set W) (A : Set W) : Prop :=
  ∃ ξ : ℝ → W, IsFramedPoints I N (fun _ : Fin 1 => ξ) ∧ ξ '' Icc (-1) 1 = A

end Skein
