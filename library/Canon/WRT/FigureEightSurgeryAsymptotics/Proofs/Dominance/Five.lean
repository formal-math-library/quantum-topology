/-
The dominance of the saddle for the slope five.
-/
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Dominance.FiveMain
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Dominance.FiveSaddle
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Dominance.Large

/-!
# The dominance of the saddle for the slope five

For `p = 5` the set where the real rate reaches the threshold crosses the edges of the square, so
the collar and the threshold are explicit numbers.

## Main results

* `WRT.FigureEightAsymptotics.exists_dominance_five`.
-/

noncomputable section

open Set
open scoped Real

namespace WRT.FigureEightAsymptotics

/-- **Dominance for the slope five**, with the collar `1/25` and the threshold `193/200`. -/
theorem exists_dominance_five {α β : ℂ} (h : IsSaddle 5 α β) :
    ∃ ρ θ, Dominance 5 α β ρ θ := by
  have hb : Five.HasBounds α β := h.five_bounds
  have hV := hb.2.2
  have hlt : (193 / 200 : ℝ) < (potential 5 α β).re := by linarith
  have hsaddle := hlt.trans_le h.re_potential_le_realRate
  refine ⟨1 / 25, 193 / 200, ⟨⟨by norm_num, by linarith [Real.pi_gt_three]⟩, hlt,
    Five.edge, Five.outside, Five.corner, hsaddle, Five.isShiftable_main h hb hsaddle,
    fun ε hε => ?_⟩⟩
  exact exists_isShiftable_translated (by decide) le_rfl le_rfl hlt
    (fun x hx hθ => Five.abs_sub_le hx hθ) hε

end WRT.FigureEightAsymptotics

end
