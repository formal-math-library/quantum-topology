/-
The Ricci flow of an Einstein metric.
-/
import Canon.Lemmas.Riemannian.ConstantCurvatureTensors
import Canon.Riemannian.Ricci

/-!
# The Ricci flow of an Einstein metric

Under the Ricci flow an Einstein metric changes only by a factor that depends on the time: it
shrinks or expands at a constant rate.

## Main definitions

* `Published3.RicciFlow.einsteinSolution g hg`: the family `(1 - 2 c t) g`, the Ricci flow of a
  metric `g` with `Ric = c g`.
-/

open Bundle
open scoped Manifold ContDiff

namespace Published3.RicciFlow

/-- The **Einstein solution** of the Ricci flow that begins with the Einstein metric `g` on the
`n`-manifold `M`, a metric with `Ric = c g` for a number `c`: at the time `t` it is the metric
`(1 - 2 c t) g`. For a metric of constant sectional curvature `κ` the constant is `c = (n - 1) κ`.

Original citation: Chow, Knopf, The Ricci Flow.
See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, arXiv:math/0607607, Chapter
3, Section 2.1; Cao and Zhu, Hamilton-Perelman's Proof of the Poincaré Conjecture,
arXiv:math/0612069)
Convention: the solution exists for the times with `1 - 2 c t > 0`; at the other times the value is `g`. -/
noncomputable def einsteinSolution {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) {c : ℝ}
    (_hg : ∀ (x : M) (v w : TangentSpace (𝓡 n) x),
      _root_.Riemannian.ricciTensor g x v w = c * g.inner x v w) (t : ℝ) :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x) :=
  _root_.Riemannian.scaleMetric g (1 - 2 * c * t)

end Published3.RicciFlow
