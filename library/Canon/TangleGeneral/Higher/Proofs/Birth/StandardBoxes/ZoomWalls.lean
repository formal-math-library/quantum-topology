import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.Margins

/-!
# Walls zoomed coordinate by coordinate

A zoom by positive sizes and shifts in each coordinate takes walls at a number and its square to
wide walls at a smaller number.  When the number is beyond a multiple of one far enough for the
members after the zoom, by the square of a bound of shifts and sizes, these are between the zoomed
walls.

## Main definitions

* `TangleGeneral.Higher.zoomBound`: a bound of shifts, sizes and their inverses.
* `TangleGeneral.Higher.zoomFarBound`: the number for the walls before the zoom.

## Main results

* `TangleGeneral.Higher.IsFar.exists_isWalled_zoom`: **between zoomed walls.**
-/

open Set Function HigherBord

noncomputable section

namespace TangleGeneral.Higher

variable {d : ℕ}

/-- A bound of shifts, sizes and their inverses. -/
def zoomBound (b a : Fin d → ℝ) : ℝ :=
  1 + ∑ i, (|b i| + |a i| + |(a i)⁻¹|)

/-- It bounds them. -/
theorem zoomBound_spec (b a : Fin d → ℝ) (i : Fin d) :
    1 ≤ zoomBound b a ∧ |b i| ≤ zoomBound b a ∧ a i ≤ zoomBound b a ∧
      (a i)⁻¹ ≤ zoomBound b a := by
  have h := Finset.single_le_sum (f := fun i ↦ |b i| + |a i| + |(a i)⁻¹|)
    (fun i _ ↦ by positivity) (Finset.mem_univ i)
  have := Finset.sum_nonneg (s := Finset.univ) (f := fun i ↦ |b i| + |a i| + |(a i)⁻¹|)
    fun i _ ↦ by positivity
  simp only [zoomBound]
  refine ⟨by linarith, ?_, ?_, ?_⟩ <;>
    linarith [abs_nonneg (b i), le_abs_self (a i), le_abs_self (a i)⁻¹, abs_nonneg (a i),
      abs_nonneg (a i)⁻¹]

/-- The number for the walls before a zoom with bound `Λ` from one far enough after it. -/
def zoomFarBound (Λ N₀ : ℝ) : ℝ :=
  3 * Λ ^ 2 * (N₀ + 1)

/-- It depends continuously on both. -/
theorem continuous_zoomFarBound : Continuous (uncurry zoomFarBound) := by
  unfold zoomFarBound uncurry
  fun_prop

variable {k n : ℕ} {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {p : Fin (n + 1)} {σ : ℝ}
  {Q : SaddlePath k n S T} {W : AxisWindow S}

/-- **Between zoomed walls the members are walled**, when the walls are beyond the bound. -/
theorem IsFar.exists_isWalled_zoom (hQ : Q.IsSaddle p σ) {s : S} {N₀ N : ℝ}
    (h : IsFar p σ Q W s N₀) (τ : T) {K : Fin (k + (n + 1)) → ℕ}
    {side : ∀ i, Fin (K i + 1) → Bool} {b a : Fin (k + (n + 1)) → ℝ} (ha : ∀ i, 0 < a i)
    (lo hi lo' hi' : ∀ i, Fin (K i + 1) → ℝ)
    (hN : zoomFarBound (zoomBound b a) N₀ ≤ N)
    (hlo : ∀ i j, lo' i j = (lo i j - b i) / a i) (hhi : ∀ i j, hi' i j = (hi i j - b i) / a i)
    (haxis : ∀ r : Fin (k + n), (r : ℕ) + 1 = k + n →
      W.left s ≤ lo' r.castSucc 0 ∧ hi' r.castSucc (Fin.last _) ≤ W.right s)
    (hlast : W.low s ≤ lo' (Fin.last (k + n)) 0 ∧ hi' (Fin.last (k + n)) (Fin.last _) ≤ W.high s)
    (hrow : ∀ r, IsLowerRow p r → (-(N + 1) ≤ lo r.castSucc 0 ∧
      hi r.castSucc (Fin.last _) ≤ N + 1) ∧ ∀ j, (side r.castSucc j = true → N ≤ lo r.castSucc j) ∧
        (side r.castSucc j = false → hi r.castSucc j ≤ -N))
    (hunread : ∀ r, IsUnread p r → ∀ j, (side r.castSucc j = true → N ^ 2 ≤ lo r.castSucc j) ∧
      (side r.castSucc j = false → hi r.castSucc j ≤ -N ^ 2)) :
    ∃ B, IsWalled p side B (Q.member (s, τ) lo' hi') ∧ B.left = W.left s ∧ B.right = W.right s := by
  set Λ := zoomBound b a with hΛ
  obtain ⟨hΛ₁, -⟩ := zoomBound_spec b a (Fin.last _)
  have hN₁ : 1 < N₀ := by
    obtain ⟨ε, α, C, D, β, H, h⟩ := h
    linarith [h.far, h.room_nonneg, h.base_nonneg]
  rw [zoomFarBound] at hN
  have hΛ₂ : Λ ≤ Λ ^ 2 := le_self_pow₀ hΛ₁ two_ne_zero
  have h₀ : 0 ≤ N₀ + 1 := by linarith
  have h₃ : 3 * (N₀ + 1) ≤ N := by nlinarith [one_le_pow₀ (n := 2) hΛ₁]
  have h₄ : Λ * (N₀ + 1) + Λ ≤ N := by nlinarith [mul_le_mul_of_nonneg_right hΛ₂ h₀]
  -- the multiple
  set c := Λ * (N + 1 + Λ) / (N₀ + 1) with hc
  have hcN : c * (N₀ + 1) = Λ * (N + 1 + Λ) := div_mul_cancel₀ _ (by linarith)
  have hc₁ : 1 ≤ c := by
    rw [hc, one_le_div₀ (by linarith)]
    nlinarith
  have hsq : Λ * (c * N₀ ^ 2) ≤ N ^ 2 - Λ := by
    refine (mul_le_mul_of_nonneg_left (show c * N₀ ^ 2 ≤ c * (N₀ + 1) * N₀ by nlinarith)
      (zero_le_one.trans hΛ₁)).trans ?_
    rw [hcN]
    have : 3 * (Λ ^ 2 * N₀) ≤ N := by nlinarith
    nlinarith
  -- the bounds at one coordinate
  have key : ∀ i (u : ℝ), (N + 1 + Λ) / a i ≤ c * (N₀ + 1) ∧ (N ≤ u → N₀ ≤ (u - b i) / a i) ∧
      (u ≤ -N → (u - b i) / a i ≤ -N₀) ∧ (N ^ 2 ≤ u → c * N₀ ^ 2 ≤ (u - b i) / a i) ∧
      (u ≤ -N ^ 2 → (u - b i) / a i ≤ -(c * N₀ ^ 2)) := fun i u ↦ by
    obtain ⟨-, hb, ha₁, ha₂⟩ := zoomBound_spec b a i
    rw [← hΛ] at hb ha₁ ha₂
    obtain ⟨hb₁, hb₂⟩ := abs_le.1 hb
    have e₁ : a i * N₀ ≤ Λ * (N₀ + 1) := by nlinarith [ha i]
    have e₂ : a i * (c * N₀ ^ 2) ≤ N ^ 2 - Λ :=
      (mul_le_mul_of_nonneg_right ha₁ (by positivity)).trans hsq
    refine ⟨?_, fun hu ↦ ?_, fun hu ↦ ?_, fun hu ↦ ?_, fun hu ↦ ?_⟩
    · rw [hcN, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right ha₂ (by linarith)
    all_goals first | rw [le_div_iff₀ (ha i)] | rw [div_le_iff₀ (ha i)]
    all_goals linarith
  refine h.exists_isWalled_wide hQ τ hc₁ lo' hi' haxis hlast (fun r hr ↦ ⟨?_, fun j ↦ ?_⟩)
    fun r hr j ↦ ?_
  · obtain ⟨⟨l₁, l₂⟩, -⟩ := hrow r hr
    obtain ⟨-, hb, -⟩ := zoomBound_spec b a r.castSucc
    rw [← hΛ] at hb
    obtain ⟨hb₁, hb₂⟩ := abs_le.1 hb
    have e := (key r.castSucc 0).1
    rw [hlo, hhi]
    constructor
    · refine le_trans ?_ (div_le_div_of_nonneg_right (c := a r.castSucc)
        (show -(N + 1 + Λ) ≤ lo r.castSucc 0 - b r.castSucc by linarith) (ha _).le)
      rw [neg_div]
      exact neg_le_neg e
    · exact le_trans (div_le_div_of_nonneg_right (c := a r.castSucc)
        (show hi r.castSucc (Fin.last _) - b r.castSucc ≤ N + 1 + Λ by linarith) (ha _).le) e
  · obtain ⟨-, hs⟩ := hrow r hr
    rw [hlo, hhi]
    exact ⟨fun e ↦ (key _ _).2.1 ((hs j).1 e), fun e ↦ (key _ _).2.2.1 ((hs j).2 e)⟩
  · obtain ⟨hs₁, hs₂⟩ := hunread r hr j
    rw [hlo, hhi]
    exact ⟨fun e ↦ (key _ _).2.2.2.1 (hs₁ e), fun e ↦ (key _ _).2.2.2.2 (hs₂ e)⟩

end TangleGeneral.Higher
