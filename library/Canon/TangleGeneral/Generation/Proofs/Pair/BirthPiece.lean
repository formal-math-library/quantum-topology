import Canon.Lemmas.TangleGeneral.PairProfile
import Canon.TangleGeneral.Generation.Proofs.Pair.FormSlot

/-!
# Pair profiles through a birth

A pair profile with degenerate least slope increases.  A number between the outer ends of finitely
many intervals and outside all of them is in a gap.

## Main results

* `TangleGeneral.IsPairProfile.strictMonoOn_of_deriv_eq_zero`: a birth increases.
* `TangleGeneral.Generation.exists_gap`: the gap of a number.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral

/-- A pair profile with degenerate least slope increases. -/
theorem IsPairProfile.strictMonoOn_of_deriv_eq_zero {D : Set ℝ} {bot lo hi top : ℝ} {h : ℝ → ℝ}
    (hh : IsPairProfile D bot lo hi top h) (hD : IsOpen D) (hc : D.OrdConnected)
    (h0 : (0 : ℝ) ∈ D) (hz : deriv h 0 = 0) : StrictMonoOn h D := by
  have hl : StrictMonoOn h (D ∩ Iic 0) := by
    refine strictMonoOn_of_deriv_pos (hc.inter ordConnected_Iic).convex
      (hh.smooth.continuousOn.mono inter_subset_left) fun v hv ↦ ?_
    rw [interior_inter, hD.interior_eq, interior_Iic] at hv
    exact hz ▸ hh.deriv_zero_lt hD hc h0 hv.1 (ne_of_lt hv.2)
  have hr : StrictMonoOn h (D ∩ Ici 0) := by
    refine strictMonoOn_of_deriv_pos (hc.inter ordConnected_Ici).convex
      (hh.smooth.continuousOn.mono inter_subset_left) fun v hv ↦ ?_
    rw [interior_inter, hD.interior_eq, interior_Ici] at hv
    exact hz ▸ hh.deriv_zero_lt hD hc h0 hv.1 (ne_of_gt hv.2)
  intro u hu v hv huv
  rcases le_total v 0 with hv0 | hv0
  · exact hl ⟨hu, huv.le.trans hv0⟩ ⟨hv, hv0⟩ huv
  rcases le_total 0 u with hu0 | hu0
  · exact hr ⟨hu, hu0⟩ ⟨hv, hv0⟩ huv
  rcases eq_or_lt_of_le hv0 with rfl | hv1
  · exact hl ⟨hu, hu0⟩ ⟨hv, mem_Iic.2 le_rfl⟩ huv
  calc h u ≤ h 0 := hl.monotoneOn ⟨hu, hu0⟩ ⟨h0, mem_Iic.2 le_rfl⟩ hu0
    _ < h v := hr ⟨h0, mem_Ici.2 le_rfl⟩ ⟨hv, hv0⟩ hv1

namespace Generation

/-- A number inside the outer ends of intervals and outside all of them is in a gap. -/
theorem exists_gap {n : ℕ} {lo hi : Fin (n + 1) → ℝ} {x : ℝ}
    (hx : x ∈ Ioo (lo 0) (hi (Fin.last n))) (hout : ∀ j, x ∉ Icc (lo j) (hi j)) :
    ∃ c : Fin n, x ∈ Ioo (hi c.castSucc) (lo c.succ) := by
  obtain ⟨c, h₁, h₂⟩ := exists_castSucc_succ (P := fun j ↦ hi j < x)
    (not_le.1 fun h ↦ hout 0 ⟨hx.1.le, h⟩) (not_lt.2 hx.2.le)
  exact ⟨c, h₁, not_le.1 fun h ↦ hout c.succ ⟨h, not_lt.1 h₂⟩⟩

end Generation

end TangleGeneral
