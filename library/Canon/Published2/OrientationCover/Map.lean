/-
Maps of orientation coverings and lifts to orientation coverings.
-/
import Canon.Lemmas.Links2.OrientationCoverMap

/-!
# Maps of orientation coverings

Let `f : N → M` be a map of class `C¹` between manifolds whose differential is bijective at every
point, such as a covering map, the inclusion of an open subset or a diffeomorphism.  It carries
orientations of the tangent spaces of `N` to orientations of the tangent spaces of `M`, and so it
induces a map from the orientation covering of `N` to that of `M`.  If `N` is oriented, it also
lifts to the orientation covering of `M`, whether or not `M` is orientable.

## Main definitions

* `Published2.OrientationCover.map`: the induced map of the orientation coverings.
* `Published2.OrientationCover.orientedLift`: the lift of a map of an oriented manifold.
-/

open scoped Manifold
open Module

noncomputable section

namespace Published2.OrientationCover

universe u v u' v'

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' H' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type v'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

/-- The **induced map of orientation coverings** of a map `f : N → M` of class `C¹` whose
differential is bijective at every point.  It sends the pair of a point `y` of `N` and an
orientation of the tangent space at `y` to the pair of `f y` and the orientation of the tangent
space at `f y` to which the differential of `f` carries the given one.

See more: standard textbooks -/
def map (f : N → M) (hf : ContMDiff J I 1 f) (hf' : ∀ y, Function.Bijective (mfderiv J I f y)) :
    C(OrientationCover J N, OrientationCover I M) where
  toFun ξ := mk (f ξ.proj) (Orientation.congr
    (LinearEquiv.ofBijective (mfderiv J I f ξ.proj).toLinearMap (hf' ξ.proj)) ξ.localOrientation)
  continuous_toFun := continuous_mk_congr hf hf'

/-- The **lift to the orientation covering** of a map `f : N → M` of class `C¹` from an oriented
manifold `N` whose differential is bijective at every point.  It sends a point `y` of `N` to the
pair of `f y` and the orientation of the tangent space at `f y` to which the differential of `f`
carries the orientation of `N` at `y`.

See more: standard textbooks -/
def orientedLift (f : N → M) (hf : ContMDiff J I 1 f)
    (hf' : ∀ y, Function.Bijective (mfderiv J I f y)) (o : Manifold.Orientation J N) :
    C(N, OrientationCover I M) where
  toFun y := map f hf hf' (mk y (o.toFun y))
  continuous_toFun := (map f hf hf').continuous.comp
    (Manifold.TwistedIBundle.Cover.continuous_mk_orientation o)

end Published2.OrientationCover
