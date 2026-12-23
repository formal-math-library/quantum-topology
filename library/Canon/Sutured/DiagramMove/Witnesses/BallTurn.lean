/-
An isotopy of the ball that turns every sphere about the centre inside it.
-/
import Canon.Lemmas.Sutured.DiagramPushforward
import Canon.Sutured.Models.BallTilt
import Canon.Sutured.Models.Stabilised.Diagram

/-!
# Turning the ball up to its boundary

The turn by `τ` turns the sphere of radius `r` about the first axis by `τ π / 2` times a profile
which is positive for `r < 1` and vanishes to infinite order at `r = 1`.  It carries the diagram of
the ball without circles to one whose surface leaves the equatorial plane on every sphere about the
centre.

## Main definitions

* `Sutured.BallTurn.ballTurn`: the isotopy.
* `Sutured.BallTurn.turnedDiagram`: the carried diagram.

## Main results

* `Sutured.BallTurn.exists_notMem_range`: its surface misses points of the equatorial disc
  arbitrarily close to the boundary.
* `Sutured.BallTurn.nonempty_homeomorph_inter`: it meets the small ball in a disc.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace Sutured.BallTurn

open Sutured.BallTilt (turn norm_turn turn_neg_turn)
open Sutured.Test (ballDiagram equatorDisc range_equatorDisc)

/-- The angle of the turn by `τ` at the point `x`. -/
def angle (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  τ * (Real.pi / 2) * Real.smoothTransition (1 - ‖x‖ ^ 2)

/-- The turn of space. -/
def spaceTurn (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  turn (angle τ x) x

/-- The turn does not change norms. -/
theorem norm_spaceTurn (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ‖spaceTurn τ x‖ = ‖x‖ :=
  norm_turn _ _

/-- The opposite turn undoes a turn. -/
theorem spaceTurn_neg_spaceTurn (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    spaceTurn (-τ) (spaceTurn τ x) = x := by
  have h : angle (-τ) (spaceTurn τ x) = -angle τ x := by
    simp [angle, norm_spaceTurn]
  rw [spaceTurn, h]
  exact turn_neg_turn _ _

/-- The turn is smooth in the parameter and the point together. -/
theorem contDiff_spaceTurn :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => spaceTurn p.1 p.2 := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have ha : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => angle p.1 p.2 :=
    (contDiff_fst.mul contDiff_const).mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_snd)))
  have hc := Real.contDiff_cos.comp ha
  have hs := Real.contDiff_sin.comp ha
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [spaceTurn, turn] using h 0
  · simpa [spaceTurn, turn] using (hc.mul (h 1)).sub (hs.mul (h 2))
  · simpa [spaceTurn, turn] using (hs.mul (h 1)).add (hc.mul (h 2))

/-- The turn of the ball by `τ`. -/
def ballTurn (τ : ℝ) : ClosedBall 3 ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedBall 3 where
  toFun x := ClosedBall.mk (spaceTurn τ x.val) (by rw [norm_spaceTurn]; exact x.norm_val_le)
  invFun x := ClosedBall.mk (spaceTurn (-τ) x.val) (by rw [norm_spaceTurn]; exact x.norm_val_le)
  left_inv x := ClosedBall.ext (by simp [spaceTurn_neg_spaceTurn])
  right_inv x := ClosedBall.ext (by
    simpa using spaceTurn_neg_spaceTurn (-τ) x.val)
  contMDiff_toFun := ClosedBall.contMDiff_mk (m := ⊤)
    ((contDiff_spaceTurn.comp (contDiff_const.prodMk contDiff_id)).comp_contMDiff
      ClosedBall.contMDiff_val) fun x => (norm_spaceTurn τ x.val).trans_le x.norm_val_le
  contMDiff_invFun := ClosedBall.contMDiff_mk (m := ⊤)
    ((contDiff_spaceTurn.comp (contDiff_const.prodMk contDiff_id)).comp_contMDiff
      ClosedBall.contMDiff_val) fun x => (norm_spaceTurn (-τ) x.val).trans_le x.norm_val_le

/-- The underlying point of a turned point. -/
theorem val_ballTurn (τ : ℝ) (x : ClosedBall 3) : (ballTurn τ x).val = spaceTurn τ x.val := rfl

/-- The turns are smooth in the parameter and the point together. -/
theorem contMDiff_ballTurn_joint :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ fun p : ℝ × ClosedBall 3 => ballTurn p.1 p.2 :=
  ClosedBall.contMDiff_mk (m := ⊤)
    (contDiff_spaceTurn.comp_contMDiff
      (contMDiff_fst.prodMk_space (ClosedBall.contMDiff_val.comp contMDiff_snd)))
    fun p => (norm_spaceTurn p.1 p.2.val).trans_le p.2.norm_val_le

/-- A turn fixes the points at which its angle is zero. -/
theorem ballTurn_of_angle_eq_zero {τ : ℝ} {x : ClosedBall 3} (h : angle τ x.val = 0) :
    ballTurn τ x = x :=
  ClosedBall.ext (by
    rw [val_ballTurn, spaceTurn, h]
    ext i
    fin_cases i <;> simp [turn])

/-- The turn by zero is the identity. -/
theorem ballTurn_zero (x : ClosedBall 3) : ballTurn 0 x = x :=
  ballTurn_of_angle_eq_zero (by simp [angle])

/-- Turns fix the boundary. -/
theorem ballTurn_boundary (τ : ℝ) {x : ClosedBall 3} (hx : x ∈ (𝓡∂ 3).boundary (ClosedBall 3)) :
    ballTurn τ x = x := by
  rw [ClosedBall.boundary_eq] at hx
  refine ballTurn_of_angle_eq_zero ?_
  rw [angle, show ‖x.val‖ = 1 from hx, Real.smoothTransition.zero_of_nonpos (by norm_num), mul_zero]

/-- The diagram of the ball without circles, carried along the turn by one. -/
def turnedDiagram : BalancedDiagram Sutured.Test.ballSutured :=
  ballDiagram.pushforward (ballTurn 1) (fun _ => ballTurn_boundary 1)
    (BalancedDiagram.preserves_of_isotopy ballTurn contMDiff_ballTurn_joint ballTurn_zero)

/-- The surface of the turned diagram is the turned equatorial disc. -/
theorem range_turnedDiagram : range turnedDiagram.inclusion = ballTurn 1 '' range equatorDisc :=
  range_comp (ballTurn 1) equatorDisc

/-- The diagram without circles is diffeomorphic to the turned one. -/
theorem areDiffeomorphic_turnedDiagram :
    BalancedDiagram.AreDiffeomorphic ballDiagram turnedDiagram :=
  ballDiagram.areDiffeomorphic_pushforward ballTurn contMDiff_ballTurn_joint ballTurn_zero
    fun τ _ => ballTurn_boundary τ

/-- On every sphere about the centre the turned surface misses a point of the equatorial disc. -/
theorem exists_notMem_range {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ∃ q ∈ range equatorDisc, ‖q.val‖ = r ∧ q ∉ range turnedDiagram.inclusion := by
  have hn : ‖(!₂[0, r, 0] : EuclideanSpace ℝ (Fin 3))‖ = r := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three, Real.sqrt_sq h0.le]
  let q : ClosedBall 3 := ClosedBall.mk !₂[0, r, 0] (hn.trans_le h1.le)
  refine ⟨q, ?_, hn, fun hq => ?_⟩
  · rw [range_equatorDisc]
    exact ⟨hn.trans_lt h1, by simp [q]⟩
  rw [range_turnedDiagram, range_equatorDisc] at hq
  obtain ⟨p, ⟨-, hp⟩, hpq⟩ := hq
  have hp' : p.val = spaceTurn (-1) q.val := by
    rw [← hpq, val_ballTurn, spaceTurn_neg_spaceTurn]
  have ht : 0 < Real.smoothTransition (1 - r ^ 2) :=
    Real.smoothTransition.pos_of_pos (by nlinarith)
  have hs : 0 < Real.sin (Real.pi / 2 * Real.smoothTransition (1 - r ^ 2)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
      nlinarith [Real.pi_pos, Real.smoothTransition.le_one (1 - r ^ 2)])
  rw [hp'] at hp
  have ha : angle (-1) q.val = -(Real.pi / 2 * Real.smoothTransition (1 - r ^ 2)) := by
    rw [angle, show ‖q.val‖ = r from hn]
    ring
  rw [spaceTurn, ha] at hp
  simp only [turn, q, ClosedBall.val_mk, Real.sin_neg] at hp
  simp at hp
  rcases hp with hp | hp
  · exact hs.ne' hp
  · exact h0.ne' hp

/-- The turned surface meets the small ball in a disc. -/
theorem nonempty_homeomorph_inter :
    Nonempty (↥(range turnedDiagram.inclusion ∩ Stabilised.innerBall) ≃ₜ
      Metric.closedBall (0 : ℂ) 1) := by
  obtain ⟨e⟩ := Stabilised.nonempty_homeomorph_inter
  have h : range turnedDiagram.inclusion ∩ Stabilised.innerBall =
      ballTurn 1 '' (range equatorDisc ∩ Stabilised.innerBall) := by
    rw [range_turnedDiagram]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨p, hp, rfl⟩, hB⟩
      exact ⟨p, ⟨hp, (norm_spaceTurn 1 p.val).symm.trans_le hB⟩, rfl⟩
    · rintro _ ⟨p, ⟨hp, hB⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, (norm_spaceTurn 1 p.val).trans_le hB⟩
  rw [h]
  exact ⟨((ballTurn 1).toHomeomorph.image _).symm.trans e⟩

end Sutured.BallTurn
