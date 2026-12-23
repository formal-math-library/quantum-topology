/-
Short arcs of a simple closed curve about one of its points.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.MinimalPosition

/-!
# Parameters near a point of a curve

Every point of a simple closed curve near a given one has a parameter near the given parameter:
the rest of the curve is a compact set missing the point.

## Main results

* `NormalSurfaces.Conjugacy.exists_nhds_exists_param`: the neighbourhood.
-/

noncomputable section

open Set Function Filter Topology Canon
open scoped Manifold ContDiff Topology

namespace NormalSurfaces.Conjugacy

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- Near a point of a simple closed curve the curve is the image of a short interval. -/
theorem exists_nhds_exists_param (g : SimpleClosedCurve (𝓡 2) F) (u : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ W ∈ 𝓝 (g u), ∀ x ∈ W, x ∈ g.range → ∃ v, dist v u < r ∧ g v = x := by
  set ρ := min (r / 2) (1 / 4)
  have hρ : 0 < ρ := lt_min (half_pos hr) (by norm_num)
  set L := g.toFun '' Icc (u + ρ) (u + 1 - ρ)
  have hL : IsClosed L := (isCompact_Icc.image g.contMDiff_toFun.continuous).isClosed
  have huL : g u ∉ L := by
    rintro ⟨v, hv, hvu⟩
    linarith [hv.1, g.injOn_Ico u ⟨by linarith [hv.1], by linarith [hv.2]⟩
      ⟨le_rfl, by linarith⟩ hvu]
  refine ⟨Lᶜ, hL.isOpen_compl.mem_nhds huL, ?_⟩
  rintro x hx ⟨w, rfl⟩
  obtain ⟨v, hv, hwv⟩ := g.periodic.exists_mem_Ico one_pos w (u - ρ)
  refine ⟨v, ?_, hwv.symm⟩
  rw [Real.dist_eq, abs_lt]
  refine ⟨by linarith [hv.1, min_le_left (r / 2) (1 / 4 : ℝ)], ?_⟩
  by_contra! h
  exact hx ⟨v, ⟨by linarith [min_le_left (r / 2) (1 / 4 : ℝ)], by linarith [hv.2]⟩, hwv.symm⟩

end NormalSurfaces.Conjugacy

end
