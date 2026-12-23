import Canon.TangleGeneral.Generation.Proofs.OpenCurve
import Canon.TangleGeneral.Higher.Proofs.Charts.Basic

/-!
# The centres of families with one horizontal point in each member

If each member of a family has exactly one point which is horizontal for a coordinate and near each
of these the horizontal points are smooth sections over the parameter, as at points with a
nondegenerate Hessian, then the points form one smooth map of the extended simplex.

## Main results

* `TangleGeneral.Higher.isSmooth_centre`: the centres move smoothly.
-/

open Set Filter Metric HigherBord
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {r d l : ℕ} {M : Set (Total r d l)} {i : Fin d}

/-- **The centres move smoothly**: the only horizontal points of the members are a smooth map of
the parameter as soon as near each parameter some smooth section consists of horizontal points. -/
theorem isSmooth_centre (c : ExtSimplex l → (Fin r → ℝ) × (Fin d → ℝ))
    (hc : ∀ x ∈ M, (∀ v ∈ verticalSpace M x, v.2 i = 0) → (x.1, x.2.1) = c x.2.2)
    (hloc : ∀ s : ExtSimplex l, ∃ (η : ℝ) (p : (Fin (l + 1) → ℝ) → (Fin r → ℝ) × (Fin d → ℝ)),
      0 < η ∧ ContDiffOn ℝ ∞ p (ball s.1 η) ∧ ∀ t : ExtSimplex l, t.1 ∈ ball s.1 η →
        ((p t.1).1, (p t.1).2, t) ∈ M ∧
          ∀ v ∈ verticalSpace M ((p t.1).1, (p t.1).2, t), v.2 i = 0) :
    ExtSimplex.IsSmooth c := by
  let π : (Fin (l + 1) → ℝ) → ExtSimplex l := Generation.OpenCurve.simplexPoint
  have hπ : ContDiff ℝ ∞ fun w ↦ (π w).1 :=
    contDiff_pi.2 fun j ↦ by
      refine Fin.cases ?_ (fun m ↦ ?_) j
      · exact contDiff_const.sub (ContDiff.sum fun m _ ↦ contDiff_apply ℝ ℝ m.succ)
      · exact contDiff_apply ℝ ℝ m.succ
  refine ⟨fun w ↦ c (π w), contDiff_iff_contDiffAt.2 fun w ↦ ?_, fun s ↦ by
    simp only [π, Generation.OpenCurve.simplexPoint_val]⟩
  obtain ⟨η, p, hη, hp, h⟩ := hloc (π w)
  refine ((hp.contDiffAt (ball_mem_nhds _ hη)).comp w hπ.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hπ.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hη)] with t ht
  exact ((hc _ (h (π t) ht).1 (h (π t) ht).2)).symm

end TangleGeneral.Higher
