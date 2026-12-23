import Canon.Other.Proofs.Lemmas.Skein.LineKink.Families
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.KinkWindow

/-!
# Periodic functions made in a window

A function of the coordinate of a window that vanishes beyond its border gives a periodic smooth
function of the parameter, and one turn repeated at every period gives a smooth staircase.
-/

noncomputable section

open Real Set Filter Function
open scoped ContDiff Topology

namespace Canon.Skein.RibbonTangle

open LineKink (windowCoord oneTurn)

variable {t₀ h : ℝ}

/-- Two parameters less than one half from an integer round to it. -/
lemma round_eq_of_abs_lt {y : ℝ} {k : ℤ} (hy : |y - k| < 1 / 2) : round y = k := by
  have h1 := (round_le y k).trans_lt hy
  have h2 : |((round y - k : ℤ) : ℝ)| < 1 := by
    push_cast
    calc |(round y : ℝ) - k| ≤ |(round y : ℝ) - y| + |y - k| := abs_sub_le _ _ _
      _ < 1 := by rw [abs_sub_comm]; linarith
  rw [← sub_eq_zero, ← Int.abs_lt_one_iff]
  exact_mod_cast h2

/-- Near a parameter the integer of the window is constant, or the window is far. -/
lemma windowCoord_cases (hp : 0 < h) (hl : h < 1 / 2) (t : ℝ) :
    (∀ᶠ u in 𝓝 t, round (u - t₀) = round (t - t₀)) ∨
      ∀ᶠ u in 𝓝 t, 1 ≤ |windowCoord t₀ h u| ∧
        |u - t₀ - round (t - t₀)| < 1 / 2 + (1 / 2 - h) := by
  rcases lt_or_ge |t - t₀ - round (t - t₀)| (1 / 2) with hlt | hge
  · refine .inl ?_
    have ho : IsOpen {u : ℝ | |u - t₀ - round (t - t₀)| < 1 / 2} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [ho.mem_nhds hlt] with u hu
    exact round_eq_of_abs_lt hu
  · refine .inr ?_
    have he := le_antisymm (abs_sub_round (t - t₀)) hge
    filter_upwards [Metric.ball_mem_nhds t (show 0 < 1 / 2 - h by linarith)] with u hu
    rw [Metric.mem_ball, Real.dist_eq] at hu
    have h1 := round_le (t - t₀) (round (u - t₀))
    have h2 := abs_sub_le (t - t₀ - round (u - t₀)) (u - t₀ - round (u - t₀)) 0
    rw [sub_zero, sub_zero, show t - t₀ - round (u - t₀) - (u - t₀ - round (u - t₀)) = -(u - t) by
      ring, abs_neg] at h2
    refine ⟨?_, ?_⟩
    · rw [windowCoord, abs_div, abs_of_pos hp, le_div_iff₀ hp]
      linarith
    · have h3 := abs_add_le (u - t) (t - t₀ - round (t - t₀))
      rw [show u - t + (t - t₀ - round (t - t₀)) = u - t₀ - round (t - t₀) by ring] at h3
      linarith

/-- A function of the window coordinate that vanishes beyond the border is smooth and periodic. -/
lemma contDiff_comp_windowCoord {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : ℝ → X}
    (hg : ContDiff ℝ ∞ g) (h0 : ∀ x, 1 ≤ |x| → g x = 0) (hp : 0 < h) (hl : h < 1 / 2) :
    ContDiff ℝ ∞ (fun t => g (windowCoord t₀ h t)) ∧
      Periodic (fun t => g (windowCoord t₀ h t)) 1 := by
  refine ⟨contDiff_iff_contDiffAt.2 fun t => ?_, fun t => by
    simp [LineKink.IsLineWindow.windowCoord_add_one]⟩
  rcases windowCoord_cases (t₀ := t₀) hp hl t with hev | hev
  · have hc : ContDiff ℝ ∞ fun u : ℝ => (u - t₀ - round (t - t₀)) / h := by fun_prop
    refine ((hg.comp hc).contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hev] with u hu
    simp [windowCoord, hu]
  · refine (contDiffAt_const (c := (0 : X))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with u hu
    exact h0 _ hu.1

/-- One turn in every window, one after the other. -/
def turnStair (t₀ h t : ℝ) : ℝ := oneTurn (windowCoord t₀ h t) + round (t - t₀) * (2 * π)

/-- The staircase rises by one turn in each period. -/
lemma turnStair_add_one (t : ℝ) : turnStair t₀ h (t + 1) = turnStair t₀ h t + 2 * π := by
  rw [turnStair, turnStair, LineKink.IsLineWindow.windowCoord_add_one,
    show t + 1 - t₀ = t - t₀ + 1 by ring, round_add_one]
  push_cast
  ring

/-- The staircase is smooth. -/
lemma contDiff_turnStair (hp : 0 < h) (hl : h < 1 / 2) : ContDiff ℝ ∞ (turnStair t₀ h) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  rcases windowCoord_cases (t₀ := t₀) hp hl t with hev | hev
  · have hc : ContDiff ℝ ∞ fun u : ℝ => (u - t₀ - round (t - t₀)) / h := by fun_prop
    refine (((LineKink.contDiff_oneTurn.comp hc).add
      (contDiff_const (c := (round (t - t₀) : ℝ) * (2 * π)))).contDiffAt
        ).congr_of_eventuallyEq ?_
    filter_upwards [hev] with u hu
    simp [turnStair, windowCoord, hu]
  · refine (contDiffAt_const (c := turnStair t₀ h t)).congr_of_eventuallyEq ?_
    set m : ℝ := (round (t - t₀) : ℝ) with hm
    have key : ∀ u, 1 ≤ |windowCoord t₀ h u| → |u - t₀ - m| < 1 / 2 + (1 / 2 - h) →
        turnStair t₀ h u = m * (2 * π) + if u - t₀ - m < 0 then 0 else 2 * π := by
      intro u hu hum
      rw [windowCoord, abs_div, abs_of_pos hp, le_div_iff₀ hp, one_mul] at hu
      have hr := abs_le.1 (abs_sub_round (u - t₀))
      rw [abs_lt] at hum
      have hd : (round (u - t₀) : ℝ) = m - 1 ∨ (round (u - t₀) : ℝ) = m ∨
          (round (u - t₀) : ℝ) = m + 1 := by
        have h1 : ((round (u - t₀) - round (t - t₀) : ℤ) : ℝ) < 2 := by push_cast; linarith
        have h2 : (-2 : ℝ) < ((round (u - t₀) - round (t - t₀) : ℤ) : ℝ) := by
          push_cast; linarith
        have h1' : round (u - t₀) - round (t - t₀) < 2 := by exact_mod_cast h1
        have h2' : -2 < round (u - t₀) - round (t - t₀) := by exact_mod_cast h2
        rcases (show round (u - t₀) = round (t - t₀) - 1 ∨ round (u - t₀) = round (t - t₀) ∨
          round (u - t₀) = round (t - t₀) + 1 by omega) with e | e | e <;> simp [e, m]
      have hy : h ≤ u - t₀ - round (u - t₀) ∨ u - t₀ - round (u - t₀) ≤ -h := by
        rcases le_abs.1 hu with h' | h'
        exacts [.inl h', .inr (by linarith)]
      have hturn : oneTurn (windowCoord t₀ h u) =
          if u - t₀ - round (u - t₀) < 0 then 0 else 2 * π := by
        rcases hy with hy | hy
        · rw [if_neg (by linarith), LineKink.oneTurn_of_ge]
          rw [windowCoord, le_div_iff₀ hp]
          linarith
        · rw [if_pos (by linarith), LineKink.oneTurn_of_le]
          rw [windowCoord, div_le_iff₀ hp]
          linarith
      rw [turnStair, hturn]
      rcases hd with e | e | e <;> rw [e]
      · rw [if_neg (by linarith), if_pos (by linarith)]; ring
      · split_ifs <;> ring
      · rw [if_pos (by linarith), if_neg (by linarith)]; ring
    have ht := hev.self_of_nhds
    have hsame : ∀ᶠ u in 𝓝 t, (u - t₀ - m < 0 ↔ t - t₀ - m < 0) := by
      have h2 : 1 / 2 ≤ |t - t₀ - m| ∨ |t - t₀ - m| < 1 / 2 := le_or_gt _ _
      rcases lt_trichotomy (t - t₀ - m) 0 with hs | hs | hs
      · filter_upwards [((by fun_prop : Continuous fun u : ℝ => u - t₀ - m).tendsto t).eventually
          (eventually_lt_nhds hs)] with u hu
        exact iff_of_true hu hs
      · exfalso
        have h1 := ht.1
        have h3 : windowCoord t₀ h t = 0 := by
          rw [windowCoord]
          simp only [m] at hs
          rw [hs, zero_div]
        rw [h3, abs_zero] at h1
        linarith
      · filter_upwards [((by fun_prop : Continuous fun u : ℝ => u - t₀ - m).tendsto t).eventually
          (eventually_gt_nhds hs)] with u hu
        exact iff_of_false hu.not_gt hs.not_gt
    filter_upwards [hev, hsame] with u hu hs
    rw [key u hu.1 hu.2, key t ht.1 ht.2]
    simp only [hs]

/-- Away from the middle of each window the staircase is a whole number of turns. -/
lemma exists_int_turnStair {t : ℝ} (ht : 1 / 2 ≤ |windowCoord t₀ h t|) :
    ∃ n : ℤ, turnStair t₀ h t = n * (2 * π) := by
  rcases le_abs.1 ht with h' | h'
  · exact ⟨round (t - t₀) + 1, by rw [turnStair, LineKink.oneTurn_of_ge h']; push_cast; ring⟩
  · exact ⟨round (t - t₀), by rw [turnStair, LineKink.oneTurn_of_le (by linarith), zero_add]⟩

end Canon.Skein.RibbonTangle
