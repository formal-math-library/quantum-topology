/-
Ricci flows.
-/
import Canon.Riemannian.Ricci

/-!
# Ricci flow

A Ricci flow on a manifold `M` over an interval `I` of times is a family `g t`, `t ∈ I`, of
Riemannian metrics, smooth in the time and the point together, with `∂g/∂t = -2 Ric(g)`.

* `Riemannian.IsRicciFlowOn g I`: the family `g` is a Ricci flow on the interval `I`.
* `Riemannian.IsMaximalRicciFlow g T`: it is a Ricci flow on `[0, T)` that no Ricci flow on a
  longer interval `[0, T')` continues.

The family is indexed by all real numbers; only its values at times in `I` matter.
-/

open scoped Manifold ContDiff
open Bundle Set

namespace Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The family `g` of Riemannian metrics on `M` is a Ricci flow on the interval `I` of times:
`I` has more than one point, in every chart of the atlas the coefficients of `g t` are smooth in
`(t, y)` jointly, up to the ends of `I` that belong to it, and for every `t` in `I` and all
tangent vectors `v`, `w` at a point the derivative in time of `g_t(v, w)` is `-2 Ric_{g_t}(v, w)`.

See more: standard textbooks
Convention: times form an interval with more than one point, such as 0 ≤ t < T or t ≥ 0; at an end that belongs to it derivatives are one-sided; values of the family outside the interval are ignored. -/
structure IsRicciFlowOn
    (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (I : Set ℝ) : Prop where
  /-- The times form an interval. -/
  ordConnected : I.OrdConnected
  /-- The interval has more than one point. -/
  nontrivial : I.Nontrivial
  /-- The coefficients in every chart are smooth in time and space together. -/
  contDiffOn_chartMetric : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M,
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
        AdmitsCompleteMetricWithCurvatureIn.chartMetric (g p.1).inner e p.2)
      (I ×ˢ e.target)
  /-- The evolution equation `∂g/∂t = -2 Ric(g)`; the time derivative exists because the
  family is smooth. -/
  derivWithin_inner : ∀ t ∈ I, ∀ (x : M) (v w : TangentSpace (𝓡 n) x),
    derivWithin (fun s => (g s).inner x v w) I t = -2 * ricciTensor (g t) x v w

/-- The Ricci flow `g` on `[0, T)`, with `T` finite, is maximal: no Ricci flow on `[0, T')` with
`T' > T` has the same metric as `g` at every time in `[0, T)`.

See more: standard textbooks
Convention: maximality is forward in time from the initial time 0, and concerns a finite T; a flow that exists for all t ≥ 0 is maximal with T infinite and is no case of it. -/
def IsMaximalRicciFlow
    (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (T : ℝ) : Prop :=
  IsRicciFlowOn g (Ico 0 T) ∧
    ∀ T' > T, ∀ g', IsRicciFlowOn g' (Ico 0 T') → ∃ t ∈ Ico 0 T, g' t ≠ g t

end Riemannian
