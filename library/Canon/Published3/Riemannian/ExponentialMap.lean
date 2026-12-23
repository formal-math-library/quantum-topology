/-
The exponential map of a Riemannian manifold.
-/
import Canon.Published3.Riemannian.GeodesicAt

/-!
# The exponential map of a Riemannian manifold

The exponential map at a point `p` of a Riemannian manifold follows the geodesics from `p`: a
tangent vector `v` is sent to the point at time `1` of the geodesic with initial velocity `v`.

* `Published3.Riemannian.exponentialDomain g p`: the tangent vectors at `p` for which this geodesic
  exists up to the time `1`.
* `Published3.Riemannian.exponentialMap g p`: the exponential map at `p`.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The curve `γ` is a geodesic at all times from `0` to `1`, which starts at the point `p` with the
velocity `v`. -/
def IsGeodesicFrom
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))
    (p : M) (v : TangentSpace 𝓘(ℝ, E) p) (γ : ℝ → M) : Prop :=
  γ 0 = p ∧ mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ 0 (1 : ℝ) = v ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, IsGeodesicAt g γ t

/-- The domain of the exponential map at the point `p` of the Riemannian manifold `(M, g)`: the
tangent vectors `v` at `p` for which the geodesic from `p` with initial velocity `v` exists up to
the time `1`. -/
def exponentialDomain
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)) (p : M) :
    Set (TangentSpace 𝓘(ℝ, E) p) :=
  {v | ∃ γ, IsGeodesicFrom g p v γ}

open Classical in
/-- The **exponential map** `exp_p` at the point `p` of the Riemannian manifold `(M, g)`: it sends a
tangent vector `v` at `p` to `γ 1`, for the geodesic `γ` with `γ 0 = p` and `γ' 0 = v`. It is
defined on the domain `exponentialDomain g p`, where this geodesic exists up to the time `1`.

See more: standard textbooks
See more: milne-intro-shimura-varieties p.14
Convention: the value at a vector outside the domain is p; the manifold has no boundary, and geodesics with the same initial velocity agree when it is Hausdorff. -/
noncomputable def exponentialMap
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)) (p : M)
    (v : TangentSpace 𝓘(ℝ, E) p) : M :=
  if h : v ∈ exponentialDomain g p then h.choose 1 else p

end Published3.Riemannian
