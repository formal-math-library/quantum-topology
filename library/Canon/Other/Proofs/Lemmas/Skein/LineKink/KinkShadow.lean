import Canon.Other.Proofs.Lemmas.Skein.LineKink.Families
import Canon.Other.Proofs.Skein.Stated.LocalModel

/-!
# The shadow of the kink

Seen from above, the kink is an immersed curve of the window with one double point, at the
parameters `±π / 32`, where its two branches cross transversally.
-/

noncomputable section

open Real Set Filter
open scoped ContDiff Topology

namespace Canon.Skein.LineKink

/-- The shadow of the kink on the plane of the window. -/
def kinkShadow (σ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(kinkU (-32 * σ) - 3) / 32, kinkW (-32 * σ) / 32]

/-- The kink lies over its shadow. -/
lemma planePoint_kinkRaise (s σ : ℝ) : planePoint (kinkRaise (s, σ)).1 = kinkShadow σ := rfl

lemma contDiff_kinkShadow : ContDiff ℝ ∞ kinkShadow :=
  contDiff_euclidean.2 fun i => by
    have hU : ContDiff ℝ ∞ fun σ : ℝ => kinkU (-32 * σ) :=
      contDiff_kinkU.comp (contDiff_const.mul contDiff_id)
    have hW : ContDiff ℝ ∞ fun σ : ℝ => kinkW (-32 * σ) :=
      contDiff_kinkW.comp (contDiff_const.mul contDiff_id)
    fin_cases i
    exacts [(hU.sub contDiff_const).div_const _, hW.div_const _]

lemma hasDerivAt_kinkShadow (σ : ℝ) :
    HasDerivAt kinkShadow (!₂[-deriv kinkU (-32 * σ), -deriv kinkW (-32 * σ)]) σ := by
  refine (((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt.comp_hasDerivAt σ
    (hasDerivAtFilter_pi.2 fun j => ?_)) :)
  fin_cases j
  · exact (((hasDerivAt_scale contDiff_kinkU (-32) σ).sub_const 3).div_const 32).congr_deriv
      (by simp; ring)
  · exact ((hasDerivAt_scale contDiff_kinkW (-32) σ).div_const 32).congr_deriv (by simp; ring)

/-- The shadow of the kink has no double point but the one at `±π / 32`. -/
lemma eq_of_kinkShadow_eq {a b : ℝ} (h : kinkShadow a = kinkShadow b) (hne : a ≠ b) :
    (a = π / 32 ∨ a = -(π / 32)) ∧ b = -a := by
  have hu : kinkU (-32 * a) = kinkU (-32 * b) := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simp [kinkShadow] at this
    simpa using this
  have hw : kinkW (-32 * a) = kinkW (-32 * b) := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp [kinkShadow] at this
    simpa using this
  have hne' : -32 * a ≠ -32 * b := fun e => hne (by linarith)
  by_cases hlt : kinkU (-32 * a) < 3
  · rcases eq_or_eq_neg_of_kinkU_eq hu hlt with e | e
    · exact absurd e.symm hne'
    · have h0 : kinkW (-32 * a) = 0 := by rw [e, kinkW_neg] at hw; linarith
      rcases eq_zero_or_pi_of_kinkW h0 with e' | e' | e'
      · exact absurd (by rw [e, e', neg_zero]) hne'
      · exact ⟨.inr (by linarith), by linarith⟩
      · exact ⟨.inl (by linarith), by linarith⟩
  · exact absurd (eq_of_stopped kinkW_neg (strictAntiOn_kinkW.mono
      (Ici_subset_Ici.2 (by linarith [pi_pos])))
      kinkW_pi.le (pi_lt_abs_of_three_le (three_le_kinkP_of_kinkU hlt))
      (pi_lt_abs_of_three_le (three_le_kinkP_of_kinkU (hu ▸ hlt))) hw) hne'

/-- The two parameters of the double point lie over one point. -/
lemma kinkShadow_neg_pi : kinkShadow (-(π / 32)) = kinkShadow (π / 32) := by
  have e : ∀ x : ℝ, -32 * -(x / 32) = x ∧ -32 * (x / 32) = -x := fun x => ⟨by ring, by ring⟩
  simp only [kinkShadow, (e π).1, (e π).2, kinkU_neg, kinkW_neg, kinkW_pi, neg_zero]

/-- At their crossing the two branches of the shadow are transversal. -/
lemma linearIndependent_deriv_kinkShadow :
    LinearIndependent ℝ ![deriv kinkShadow (π / 32), deriv kinkShadow (-(π / 32))] := by
  have e : ∀ x : ℝ, -32 * -(x / 32) = x ∧ -32 * (x / 32) = -x := fun x => ⟨by ring, by ring⟩
  rw [(hasDerivAt_kinkShadow _).deriv, (hasDerivAt_kinkShadow _).deriv, (e π).1, (e π).2,
    deriv_even kinkU_neg, deriv_odd kinkW_neg, neg_neg]
  have hU : 0 < deriv kinkU π := deriv_kinkU_pos pi_pos (by rw [kinkP_pi]; norm_num)
  have hW : deriv kinkW π < 0 := deriv_kinkW_neg (by linarith [pi_pos])
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hxy
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hxy
  simp at h0 h1
  have hd : x = y := mul_right_cancel₀ hU.ne' (by linarith)
  subst hd
  have : x * deriv kinkW π = 0 := by linarith
  have hx := (mul_eq_zero.1 this).resolve_right hW.ne
  exact ⟨hx, hx⟩

end Canon.Skein.LineKink

end
