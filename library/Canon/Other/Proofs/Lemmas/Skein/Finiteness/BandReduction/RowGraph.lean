import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.ZigzagStates

/-!
# Rounded order statistics of a row and one further point

The `k`-th of the positions of a row and of one further point, with its corners rounded as in a
smoothing: the graphs into which the zigzag and the row are smoothed.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon.Skein.Encircling

variable {m : ℕ} {δ : ℝ} {x : Fin m → ℝ}

/-- The positive part, rounded over the width `δ`. -/
def softPlus (δ t : ℝ) : ℝ := t / 2 + 2 * δ * smoothingWidth (t / (4 * δ))

lemma max_le_softPlus (hδ : 0 < δ) (t : ℝ) : max t 0 ≤ softPlus δ t := by
  have h := abs_le_smoothingWidth (t / (4 * δ))
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 4 * δ), div_le_iff₀ (by linarith)] at h
  rw [softPlus, max_le_iff]
  constructor <;> linarith [le_abs_self t, neg_abs_le t]

lemma softPlus_le (hδ : 0 < δ) (t : ℝ) : softPlus δ t ≤ max t 0 + δ := by
  have h := smoothingWidth_le_abs_add (t / (4 * δ))
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 4 * δ), div_add' _ _ _ (by linarith),
    le_div_iff₀ (by linarith)] at h
  rw [softPlus]
  rcases le_total t 0 with ht | ht
  · rw [abs_of_nonpos ht] at h; rw [max_eq_right ht]; linarith
  · rw [abs_of_nonneg ht] at h; rw [max_eq_left ht]; linarith

lemma softPlus_eq_max (hδ : 0 < δ) {t : ℝ} (ht : 2 * δ ≤ |t|) : softPlus δ t = max t 0 := by
  rw [softPlus, smoothingWidth_of_half_le_abs (by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 4 * δ), le_div_iff₀ (by linarith)]
    linarith), abs_div, abs_of_pos (by linarith : (0 : ℝ) < 4 * δ)]
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, abs_of_nonpos h]; field_simp; ring
  · rw [max_eq_left h, abs_of_nonneg h]; field_simp; ring

lemma softPlus_add_neg (δ t : ℝ) :
    softPlus δ t + softPlus δ (-t) = 4 * δ * smoothingWidth (t / (4 * δ)) := by
  simp [softPlus, neg_div, smoothingWidth]; ring

lemma softPlus_lt_of_gap (hδ : 0 < δ) {a b : ℝ} (h : 16 * δ < a - b) :
    softPlus δ b < softPlus δ a + softPlus δ (-a) := by
  rcases le_or_gt b (-(2 * δ)) with hb | hb
  · rw [softPlus_eq_max hδ (le_abs.2 (.inr (by linarith))), max_eq_right (by linarith),
      softPlus_add_neg]
    have := smoothingWidth_pos (a / (4 * δ))
    positivity
  · have : max b 0 ≤ a - 14 * δ := max_le (by linarith) (by linarith)
    linarith [softPlus_le hδ b, (le_max_left a 0).trans (max_le_softPlus hδ a),
      (le_max_right (-a) 0).trans (max_le_softPlus hδ (-a))]

/-- The `k`-th of the row and the further point `g`, rounded. -/
def rowGraph (δ : ℝ) (x : Fin m → ℝ) (k : Fin (m + 1)) (g : ℝ) : ℝ :=
  g + (if h : 0 < (k : ℕ) then softPlus δ (x ⟨k - 1, by omega⟩ - g) else 0) -
    (if h : (k : ℕ) < m then softPlus δ (g - x ⟨k, h⟩) else 0)

lemma contDiff_rowGraph (δ : ℝ) (x : Fin m → ℝ) (k : Fin (m + 1)) :
    ContDiff ℝ ∞ (rowGraph δ x k) := by
  have hs : ContDiff ℝ ∞ (softPlus δ) :=
    (contDiff_id.div_const 2).add
      (contDiff_const.mul (contDiff_smoothingWidth.comp (contDiff_id.div_const _)))
  unfold rowGraph
  refine (contDiff_id.add ?_).sub ?_ <;> split_ifs
  exacts [hs.comp (contDiff_const.sub contDiff_id), contDiff_const,
    hs.comp (contDiff_id.sub contDiff_const), contDiff_const]

namespace IsRow

variable (hx : IsRow δ x)
include hx

lemma strictMono_rowGraph (g : ℝ) : StrictMono fun k => rowGraph δ x k g := by
  refine Fin.strictMono_iff_lt_succ.2 fun k => ?_
  have hδ := hx.pos
  simp only [rowGraph, Fin.val_castSucc, Fin.val_succ, Nat.succ_pos', Nat.add_sub_cancel,
    Fin.eta, k.2, dif_pos]
  rcases le_or_gt g (x k) with hg | hg
  · -- to the left of the strand
    have h2 : (if h : (k : ℕ) + 1 < m then softPlus δ (g - x ⟨k + 1, h⟩) else 0) = 0 := by
      split_ifs with h
      · have := hx.gap k ⟨k + 1, h⟩ (Fin.lt_def.2 (Nat.lt_succ_self _))
        rw [softPlus_eq_max hδ (le_abs.2 (.inr (by linarith))), max_eq_right (by linarith)]
      · rfl
    rw [h2]
    split_ifs with h
    · have hgap := hx.gap ⟨k - 1, by omega⟩ k (Fin.lt_def.2 (show (k : ℕ) - 1 < k by omega))
      have := softPlus_lt_of_gap hδ (a := x k - g) (b := x ⟨k - 1, by omega⟩ - g) (by linarith)
      rw [neg_sub] at this
      linarith
    · linarith [softPlus_add_neg δ (x k - g), neg_sub (x k) g,
        mul_pos (mul_pos four_pos hδ) (smoothingWidth_pos ((x k - g) / (4 * δ))),
        show softPlus δ (-(x k - g)) = softPlus δ (g - x k) by rw [neg_sub]]
  · have h1 : (if h : 0 < (k : ℕ) then softPlus δ (x ⟨k - 1, by omega⟩ - g) else 0) = 0 := by
      split_ifs with h
      · have := hx.gap ⟨k - 1, by omega⟩ k (Fin.lt_def.2 (show (k : ℕ) - 1 < k by omega))
        rw [softPlus_eq_max hδ (le_abs.2 (.inr (by linarith))), max_eq_right (by linarith)]
      · rfl
    rw [h1]
    split_ifs with h
    · have hgap := hx.gap k ⟨k + 1, h⟩ (Fin.lt_def.2 (Nat.lt_succ_self _))
      have := softPlus_lt_of_gap hδ (a := g - x k) (b := g - x ⟨k + 1, h⟩) (by linarith)
      rw [neg_sub] at this
      linarith
    · linarith [softPlus_add_neg δ (g - x k),
        mul_pos (mul_pos four_pos hδ) (smoothingWidth_pos ((g - x k) / (4 * δ))),
        show softPlus δ (-(g - x k)) = softPlus δ (x k - g) by rw [neg_sub]]

/-- Away from the row the rounded order statistics are the values themselves. -/
lemma rowGraph_far {g : ℝ} (hg : ∀ i, 2 * δ ≤ |g - x i|) (k : Fin (m + 1)) :
    rowGraph δ x k g = g ∨ ∃ i, rowGraph δ x k g = x i := by
  have hδ := hx.pos
  unfold rowGraph
  split_ifs with h₀ h₁ h₁
  · have hgap := hx.gap ⟨k - 1, by omega⟩ ⟨k, h₁⟩ (Fin.lt_def.2 (show (k : ℕ) - 1 < k by omega))
    rw [softPlus_eq_max hδ (by rw [abs_sub_comm]; exact hg _), softPlus_eq_max hδ (hg _)]
    rcases le_total g (x ⟨k - 1, by omega⟩) with h | h
    · refine .inr ⟨⟨k - 1, by omega⟩, ?_⟩
      rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    rcases le_total g (x ⟨k, h₁⟩) with h' | h'
    · refine .inl ?_
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · refine .inr ⟨⟨k, h₁⟩, ?_⟩
      rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [softPlus_eq_max hδ (by rw [abs_sub_comm]; exact hg _)]
    rcases le_total g (x ⟨k - 1, by omega⟩) with h | h
    · refine .inr ⟨⟨k - 1, by omega⟩, ?_⟩
      rw [max_eq_left (by linarith)]; ring
    · refine .inl ?_
      rw [max_eq_right (by linarith)]; ring
  · rw [softPlus_eq_max hδ (hg _)]
    rcases le_total g (x ⟨k, h₁⟩) with h' | h'
    · refine .inl ?_
      rw [max_eq_right (by linarith)]; ring
    · refine .inr ⟨⟨k, h₁⟩, ?_⟩
      rw [max_eq_left (by linarith)]; ring
  · exact .inl (by ring)

/-- Near one strand only the two values beside it are rounded. -/
lemma rowGraph_near {j : Fin m} {s : ℝ} (hs : |4 * δ * s| ≤ 4 * δ) (k : Fin (m + 1)) :
    rowGraph δ x k (x j + 4 * δ * s) =
      if h : (k : ℕ) < j then x ⟨k, by omega⟩
      else if (k : ℕ) = j then x j + 2 * δ * (s - smoothingWidth s)
      else if (k : ℕ) = j + 1 then x j + 2 * δ * (s + smoothingWidth s)
      else x ⟨k - 1, by omega⟩ := by
  have hδ := hx.pos
  obtain ⟨hl, hr⟩ := abs_le.1 hs
  set g := x j + 4 * δ * s with hg
  have hlo : ∀ i : Fin m, i < j → softPlus δ (x i - g) = 0 ∧ softPlus δ (g - x i) = g - x i :=
    fun i hi => by
      have := hx.gap i j hi
      rw [softPlus_eq_max hδ (le_abs.2 (.inr (by linarith))),
        softPlus_eq_max hδ (le_abs.2 (.inl (by linarith))), max_eq_right (by linarith),
        max_eq_left (by linarith)]
      exact ⟨rfl, rfl⟩
  have hhi : ∀ i : Fin m, j < i → softPlus δ (x i - g) = x i - g ∧ softPlus δ (g - x i) = 0 :=
    fun i hi => by
      have := hx.gap j i hi
      rw [softPlus_eq_max hδ (le_abs.2 (.inl (by linarith))),
        softPlus_eq_max hδ (le_abs.2 (.inr (by linarith))), max_eq_left (by linarith),
        max_eq_right (by linarith)]
      exact ⟨rfl, rfl⟩
  have hp : softPlus δ (g - x j) = 2 * δ * s + 2 * δ * smoothingWidth s := by
    rw [softPlus, hg, add_sub_cancel_left, mul_div_cancel_left₀ _ (by positivity)]; ring
  have hn : softPlus δ (x j - g) = -(2 * δ * s) + 2 * δ * smoothingWidth s := by
    have h := softPlus_add_neg δ (g - x j)
    rw [neg_sub, hp, hg, add_sub_cancel_left, mul_div_cancel_left₀ _ (by positivity)] at h
    linarith
  unfold rowGraph
  rcases lt_trichotomy (k : ℕ) j with hk | hk | hk
  · rw [dif_pos hk, dif_pos (show (k : ℕ) < m by omega), (hlo ⟨k, by omega⟩ hk).2]
    split_ifs with h₀
    · rw [(hlo ⟨k - 1, by omega⟩ (Fin.lt_def.2 (show (k : ℕ) - 1 < j by omega))).1]; ring
    · ring
  · have hkj : (⟨k, by omega⟩ : Fin m) = j := Fin.ext hk
    rw [dif_neg (show ¬(k : ℕ) < j
        by omega), if_pos hk, dif_pos (show (k : ℕ) < m by omega), hkj, hp]
    split_ifs with h₀
    · rw [(hlo ⟨k - 1, by omega⟩ (Fin.lt_def.2 (show (k : ℕ) - 1 < j by omega))).1, hg]; ring
    · rw [hg]; ring
  · rw [dif_neg (show ¬(k : ℕ) < j
        by omega), if_neg (show ¬(k : ℕ) = j by omega), dif_pos (show 0 < (k : ℕ) by omega)]
    by_cases hk1 : (k : ℕ) = j + 1
    · have hkj : (⟨k - 1, by omega⟩ : Fin m) = j := Fin.ext (show (k : ℕ) - 1 = j by omega)
      rw [if_pos hk1, hkj, hn]
      split_ifs with h₁
      · rw [(hhi ⟨k, h₁⟩ (Fin.lt_def.2 hk)).2, hg]; ring
      · rw [hg]; ring
    · rw [if_neg hk1, (hhi ⟨k - 1, by omega⟩ (Fin.lt_def.2 (show (j : ℕ) < k - 1 by omega))).1]
      split_ifs with h₁
      · rw [(hhi ⟨k, h₁⟩ (Fin.lt_def.2 hk)).2]; ring
      · ring

end IsRow

end Canon.Skein.Encircling

end
