/-
Metric surgery on a Riemannian three-manifold.
-/
import Canon.Published5.RicciSurgery.Removable
import Canon.Published5.RicciSurgery.StandardCap

/-!
# Surgery on a Riemannian three-manifold

In a Ricci flow with surgery the flow is stopped when the scalar curvature reaches a threshold. The
manifold is then cut in thin necks, the pieces of high curvature are thrown away, and the cut ends
are closed with caps. This is one step from a Riemannian three-manifold `M` to a Riemannian
three-manifold `N`.

* `Published5.RicciSurgery.IsSurgery r δ δ' h Θ k g g' e φ c`: the metric `g'` on `N` is obtained
  from the metric `g` on `M` by surgery in the necks `e i`, with the map `φ` from the part that is
  kept and with the caps `c i`.
-/

open scoped Manifold ContDiff
open Set

namespace Published5.RicciSurgery

open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-- The Riemannian three-manifold `N` with metric `g'` is obtained by surgery from the Riemannian
three-manifold `M` with metric `g`, whose scalar curvature has reached the threshold `Θ`.

* The scale `h` of the surgery is less than `δ r`, and the threshold `Θ` is `2 D h⁻²` for a number
  `D > 10`.
* `M` is cut along the middle spheres of finitely many necks `e i`. These are `δ`-necks of scale
  `h`: the scalar curvature at the centre is `h⁻²`.
* A part `K` of `M` is kept, with its metric. In what is thrown away the scalar curvature is more
  than `r⁻²`; closed with balls, it consists of spherical space forms, products of the two-sphere
  and the circle, and connected sums of two real projective spaces.
* Balls `c i` are glued to `K` along the middle spheres. Up to `δ'` their metric is that of the
  standard cap `k`, scaled by `h`.
* The scalar curvature of `N` is at most `Θ / 2`.

See more: Bessières, Besson, Maillot, Ricci flow on open 3-manifolds and positive scalar curvature,
arXiv:1001.1458, Section 5.1, (r, δ)-surgery; Cao, Zhu, Hamilton-Perelman's Proof of the Poincaré
Conjecture and the Geometrization Conjecture, arXiv:math/0612069; Morgan, Tian, Ricci Flow and the
Poincaré Conjecture, arXiv:math/0607607
See more: Bessières, Besson, Maillot (2011), Ricci flow on open 3-manifolds and positive scalar curvature, (r, δ)-surgery
See more: Perelman (2003), Ricci flow with surgery on three-manifolds, 4.4
Convention: the cutoff parameters h and Θ, which the sources choose for each r and δ by a theorem on Ricci flows, are arguments, and so is the quality δ' of the caps; of each neck one side is thrown away; nothing is asked here of the flow before the surgery, so the necks need not be strong. -/
structure IsSurgery {M N ι : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N]
    (r δ δ' h Θ : ℝ) (k : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3)))
    (g : RiemannianMetric 3 M) (g' : RiemannianMetric 3 N)
    (e : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    {K : TopologicalSpace.Opens M} (φ : K → N)
    (c : ι → OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))) : Prop where
  /-- The parameters are positive. -/
  pos : 0 < r ∧ 0 < δ' ∧ 0 < h ∧ 0 < Θ
  /-- The scale `h` is less than `δ r`, and the threshold is `2 D h⁻²` with `D > 10`. -/
  cutoff : h < δ * r ∧ 20 * (h ^ 2)⁻¹ < Θ
  /-- The threshold is the maximum of the scalar curvature before the surgery. -/
  isGreatest : IsGreatest (range (scalarCurvature g)) Θ
  /-- The manifold is cut in finitely many … -/
  finite : Finite ι
  /-- … `δ`-necks of scale `h`, … -/
  isNeck (i : ι) : ∃ x, IsNeck δ g x (e i) ∧ scalarCurvature g x = (h ^ 2)⁻¹
  /-- … and balls are glued to the part that is kept. -/
  isCapped : IsCapped (neckRadius δ) e φ c
  /-- All points that are thrown away have high curvature, … -/
  lt_scalarCurvature : ∀ x ∉ closure (K : Set M), (r ^ 2)⁻¹ < scalarCurvature g x
  /-- … and they form standard pieces. -/
  isRemovable : IsRemovable (TopologicalSpace.Opens.interior (K : Set M)ᶜ)
  /-- The metric does not change on the part that is kept. -/
  inner_eq (p : K) (v w : TangentSpace (𝓡 3) p) :
    g'.inner (φ p) (mfderiv (𝓡 3) (𝓡 3) φ p v) (mfderiv (𝓡 3) (𝓡 3) φ p w) =
      g.inner p (mfderiv (𝓡 3) (𝓡 3) Subtype.val p v) (mfderiv (𝓡 3) (𝓡 3) Subtype.val p w)
  /-- The metric `k` is a standard cap. -/
  isStandardCap : IsStandardCap k
  /-- The balls are standard caps of scale `h`, up to `δ'`. -/
  isCloseOn (i : ι) :
    IsCloseOn δ' k.inner (fun y => (h ^ 2)⁻¹ • chartMetric g'.inner (c i) y) (c i).target
  /-- The new scalar curvature is at most half the threshold. -/
  scalarCurvature_le (q : N) : scalarCurvature g' q ≤ Θ / 2

end Published5.RicciSurgery
