/-
The thick and the thin part of a Riemannian manifold after a long time of the Ricci flow.
-/
import Canon.Published3.Riemannian.CurvatureDerivative
import Canon.Published3.Riemannian.Diameter
import Canon.Published3.Riemannian.SectionalCurvatureIn
import Canon.Published3.Riemannian.TwoTensor
import Canon.Riemannian.Ball
import Canon.Riemannian.VolumeMeasure

/-!
# The thick and the thin part

After a long time the Ricci flow with surgery decomposes a closed three-manifold into a thick part,
where the rescaled metric is almost hyperbolic, and a thin part, which is locally collapsed with a
lower bound for the curvature.

* `Published3.RicciFlow.IsThinAt g w x`: the metric `g` is `w`-thin at the point `x`.
* `Published3.RicciFlow.IsAlmostHyperbolicOn g t s ξ`: on the set `s` the metric `g` of a Ricci flow
  at the time `t` is hyperbolic up to an error `ξ`.
* `Published3.RicciFlow.HasLocalCurvatureControl g w ρ N K`: at the centre of a ball of small radius
  that is not collapsed the curvature is bounded.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.RicciFlow

open _root_.Riemannian (ball volumeMeasure)
open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Published3.Riemannian (SectionalCurvatureIn curvatureDerivNormSqAt diameter ricciComponents
  tensorNormSq)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The Riemannian metric `g` on the `n`-manifold `M` is **`w`-thin** at the point `x`: for some
radius `0 < r < 1`, not exceeding the diameter of `M`, the ball of radius `r` about `x` has volume
at most `w rⁿ` and sectional curvatures at least `-r⁻²`.

See more: standard notion (Perelman, Ricci flow with surgery on three-manifolds, Section 7.4)
Convention: in dimension n the ratio is that of the volume to rⁿ. -/
def IsThinAt
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (w : ℝ) (x : M) : Prop :=
  letI : MeasurableSpace M := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  ∃ r ∈ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal r ≤ diameter g Set.univ ∧
    volumeMeasure g (ball g x r) ≤ ENNReal.ofReal (w * r ^ n) ∧
    SectionalCurvatureIn g (ball g x r) (Set.Ici (-(r ^ 2)⁻¹))

/-- On the set `s` the Riemannian metric `g`, as the metric of a Ricci flow at the time `t`, is
**almost hyperbolic** up to the error `ξ`: `|2 t Ric + g| < ξ`. The tensor is zero for the flow of
hyperbolic metrics that starts with the volume zero, whose metric at the time `t` has the constant
curvature `-1 / (2 (n - 1) t)`.

See more: standard notion (Perelman, Ricci flow with surgery on three-manifolds, Sections 7.2 and 7.3)
Convention: the norm is that of `tensorNormSq`, the root of the sum of the squares of all components in an orthonormal basis. -/
def IsAlmostHyperbolicOn
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (t : ℝ) (s : Set M) (ξ : ℝ) : Prop :=
  ∀ x ∈ s, √(tensorNormSq (chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) x))
    (fun I y => 2 * t * ricciComponents (chartMetric g.inner (chartAt _ x)) I y +
      chartMetric g.inner (chartAt _ x) y (EuclideanSpace.single (I 0) 1)
        (EuclideanSpace.single (I 1) 1))
    (chartAt (EuclideanSpace ℝ (Fin n)) x x)) < ξ

/-- The Riemannian metric `g` on the `n`-manifold `M` has **locally controlled curvature** for the
volume ratio `w`, up to the scale `ρ` and the order `N`, with the constants `K`: if a ball of radius
`r ≤ ρ` has volume at least `w rⁿ` and sectional curvatures at least `-r⁻²`, then at its centre
`|∇ᵐRm| ≤ K m r^{-(m + 2)}` for `m ≤ N`.

See more: standard notion (Perelman, Ricci flow with surgery on three-manifolds, Sections 6.8 and 7.4)
Convention: all derivatives are bounded for N = ⊤, as in the source; a bound for |Rm| alone is the case N = 0. -/
def HasLocalCurvatureControl
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (w ρ : ℝ) (N : ℕ∞) (K : ℕ → ℝ) : Prop :=
  letI : MeasurableSpace M := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  ∀ (x : M) (r : ℝ), 0 < r → r ≤ ρ →
    ENNReal.ofReal (w * r ^ n) ≤ volumeMeasure g (ball g x r) →
    SectionalCurvatureIn g (ball g x r) (Set.Ici (-(r ^ 2)⁻¹)) →
    ∀ m : ℕ, m ≤ N → √(curvatureDerivNormSqAt g m x) ≤ K m * (r ^ (m + 2))⁻¹

end Published3.RicciFlow
