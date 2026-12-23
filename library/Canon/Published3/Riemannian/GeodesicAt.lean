/-
Geodesics on a Riemannian manifold.
-/
import Canon.Published3.Riemannian.Geodesic
import Canon.Riemannian.Pinched

/-!
# Geodesics on a Riemannian manifold

* `Published3.Riemannian.IsGeodesicAt g γ t`: the curve `γ` on the Riemannian manifold `(M, g)` is a
  geodesic near the time `t`. It is a geodesic over an open interval when it is one near each of the
  times of the interval.
* `Published3.Riemannian.IsUnitSpeedGeodesicAt g γ t`: it is moreover parametrised by arc length.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The curve `γ` on the manifold `M` with the Riemannian metric `g` is a **geodesic** near the time
`t`: in some chart of the atlas, whose domain contains the curve at all times near `t`, it solves
there the differential equation of the geodesics. If the model space is complete, for instance of
finite dimension, it does so then in every chart of the atlas at `γ t`.

Original citation: do Carmo, Riemannian Geometry.
See more: Morgan, Tian, Ricci Flow and the Poincaré Conjecture, arXiv:math/0607607, Definition 1.17
Convention: do Carmo's geodesic at t satisfies the equation at the single time t, here it holds on an open interval around t; manifolds have no boundary; constant curves are geodesics; for an incomplete model space the Christoffel symbols take their default value 0. -/
def IsGeodesicAt (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))
    (γ : ℝ → M) (t : ℝ) : Prop :=
  ∃ e ∈ atlas E M, ∃ s : Set ℝ, t ∈ s ∧ Set.MapsTo γ s e.source ∧
    IsGeodesicOn (Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner e) (e ∘ γ) s

/-- The curve `γ` on the manifold `M` with the Riemannian metric `g` is near the time `t` a geodesic
of **unit speed**: it is a geodesic near `t`, and its velocity at `t` has length `1`. If the model
space is complete, for instance of finite dimension, geodesics have constant speed, so the curve is
parametrised by arc length near `t`.

See more: Bär, Differential Geometry (lecture notes, Summer Term 2013), Definitions 2.6.11 and 2.6.14
Convention: the velocity is the derivative of the curve, applied to the unit vector of the line. -/
def IsUnitSpeedGeodesicAt
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))
    (γ : ℝ → M) (t : ℝ) : Prop :=
  IsGeodesicAt g γ t ∧
    g.inner (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t (1 : ℝ)) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t (1 : ℝ)) = 1

end Published3.Riemannian
