import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarTurn

/-!
# The times left in place by a planar turn

On a grid for a planar turn, the derivative of the change of times and the turn of vectors differ
only in directions in which a normal member is flat at the new times, and over each interval the
later times can be completed to a vector that the derivative takes into these directions. These
directions are those above the first planar one and those from an earlier new time outside the
middle third on.

## Main results

* `TangleGeneral.Free.turnEquiv_sub_fibreDeriv_apply`: the turn against the derivative.
* `TangleGeneral.Free.exists_fibreDeriv_timeMap`: completing later times over an interval.
-/

open Set Canon.Bordism

noncomputable section

namespace TangleGeneral.Free

variable {j r l : ℕ} {K : Fin (r + 2 + j) → ℕ} {T : PlanarTurn j r l} {J : IntervalGrid K l}
  {x : (Fin (r + 2 + j) → ℝ) × Canon.TopologicalSimplex l}

/-- A lower time outside the middle third stays outside. -/
theorem timeMap_outside_of_notMem {m : Fin (r + 2 + j)} (hm : (m : ℕ) < j)
    (h : x.1 m ∉ Ioo (1 / 3 : ℝ) (2 / 3)) : T.timeMap x m ≤ 1 / 3 ∨ 2 / 3 ≤ T.timeMap x m := by
  rw [PlanarTurn.timeMap_of_lt hm]
  simp only [mem_Ioo, not_and_or, not_lt] at h
  exact h.imp bandClamp_le le_bandClamp

/-- Off the middle some new time up to the first planar direction is outside the middle third. -/
theorem exists_timeMap_outside (hM : ¬T.IsMiddle x) :
    ∃ i ≤ planarFst j r, T.timeMap x i ≤ 1 / 3 ∨ 2 / 3 ≤ T.timeMap x i := by
  by_cases h : ∀ i : Fin (r + 2 + j), (i : ℕ) < j → x.1 i ∈ Ioo (1 / 3 : ℝ) (2 / 3)
  · have ht : T.time (planarPair x) ∉ Ioo (1 / 3 : ℝ) (2 / 3) := fun ht ↦ hM ⟨h, ht⟩
    simp only [mem_Ioo, not_and_or, not_lt] at ht
    exact ⟨planarFst j r, le_rfl, PlanarTurn.timeMap_planarFst (T := T) (x := x) ▸ ht⟩
  · push Not at h
    obtain ⟨i, hi, hi'⟩ := h
    exact ⟨i, Fin.le_def.2 hi.le, timeMap_outside_of_notMem hi hi'⟩

variable (hT : T.IsTurnOn J) (hx : x ∈ J.box)
include hT hx

/-- Over an interval of a direction up to the first planar one some earlier new time is outside
the middle third. -/
theorem exists_timeMap_outside_of_mem_Icc {i : Fin (r + 2 + j)} (hi : (i : ℕ) ≤ j)
    {p : Fin (K i + 1)} (hp : x.1 i ∈ Icc ((J i).lo p x.2) ((J i).hi p x.2)) :
    ∃ m ≤ i, T.timeMap x m ≤ 1 / 3 ∨ 2 / 3 ≤ T.timeMap x m := by
  rcases hi.lt_or_eq with hi | hi
  · obtain ⟨m, hm, hout⟩ := hT.lower _ hx i hi p hp
    exact ⟨m, hm, timeMap_outside_of_notMem ((Fin.le_def.1 hm).trans_lt hi)
      fun h ↦ hout.elim h.1.not_ge h.2.not_ge⟩
  · obtain rfl : i = planarFst j r := Fin.ext hi
    exact exists_timeMap_outside (hT.fst _ hx p hp)

/-- The turn of a vector of times differs from the derivative of the change of times only in
directions in which a normal member is flat at the new times. -/
theorem turnEquiv_sub_fibreDeriv_apply (v : Fin (r + 2 + j) → ℝ) (m : Fin (r + 2 + j)) :
    ((T.turnEquiv x (hT.det_pos _ hx).ne' (0, v)).2 - fibreDeriv T.timeMap x v) m = 0 ∨
      j + 1 ≤ (m : ℕ) ∨ ∃ i ≤ m, (i : ℕ) < j + 1 ∧
        (T.timeMap x i ≤ 1 / 3 ∨ 2 / 3 ≤ T.timeMap x i) := by
  rcases lt_trichotomy (m : ℕ) j with hm | hm | hm
  · by_cases h : x.1 m ∈ Ioo (1 / 3 : ℝ) (2 / 3)
    · left
      have h₁ : m ≠ planarFst j r := fun e ↦ by simp [e, planarFst] at hm
      have h₂ : m ≠ planarSnd j r := fun e ↦ by simp [e, planarSnd] at hm
      rw [Pi.sub_apply, PlanarTurn.fibreDeriv_timeMap_apply, if_pos hm,
        deriv_bandClamp_of_mem (by linarith [h.1]) (by linarith [h.2])]
      simp [PlanarTurn.turnEquiv, h₁, h₂]
    · exact Or.inr (Or.inr ⟨m, le_rfl, by omega, timeMap_outside_of_notMem hm h⟩)
  · obtain rfl : m = planarFst j r := Fin.ext hm
    by_cases hM : T.IsMiddle x
    · left
      simp [PlanarTurn.fibreDeriv_timeMap_apply, PlanarTurn.turnEquiv, PlanarTurn.entryFst,
        PlanarTurn.entrySnd, hT.weight_eq_one _ hx hM, planarFst]
    · obtain ⟨i, hi, hout⟩ := exists_timeMap_outside hM
      exact Or.inr (Or.inr ⟨i, hi, Nat.lt_succ_of_le (Fin.le_def.1 hi), hout⟩)
  · exact Or.inr (Or.inl hm)

/-- Over an interval, later times are those of a vector which the derivative of the change of
times takes to one supported where a normal member is flat at the new times. -/
theorem exists_fibreDeriv_timeMap {i : Fin (r + 2 + j)} {p : Fin (K i + 1)}
    (hp : x.1 i ∈ Icc ((J i).lo p x.2) ((J i).hi p x.2)) (w : Fin (r + 2 + j) → ℝ) :
    ∃ u : Fin (r + 2 + j) → ℝ, (∀ m, i ≤ m → u m = w m) ∧
      ∀ m, fibreDeriv T.timeMap x u m = 0 ∨ j + 1 ≤ (m : ℕ) ∨
        ∃ i' ≤ m, (i' : ℕ) < j + 1 ∧ (T.timeMap x i' ≤ 1 / 3 ∨ 2 / 3 ≤ T.timeMap x i') := by
  -- below `i` all times are zero except the first planar one, which cancels the slope
  set c : ℝ := if i = planarSnd j r then
    -(T.slopeSnd x * w (planarSnd j r)) / T.slopeFst x else 0
  refine ⟨fun m ↦ if i ≤ m then w m else if m = planarFst j r then c else 0,
    fun m hm ↦ if_pos hm, fun m ↦ ?_⟩
  by_cases hm : i ≤ m
  · rcases le_or_gt (m : ℕ) j with hmj | hmj
    · have hij : (i : ℕ) ≤ j := (Fin.le_def.1 hm).trans hmj
      obtain ⟨i', hi', hout⟩ := exists_timeMap_outside_of_mem_Icc hT hx hij hp
      exact Or.inr (Or.inr ⟨i', hi'.trans hm,
        Nat.lt_succ_of_le ((Fin.le_def.1 hi').trans hij), hout⟩)
    · exact Or.inr (Or.inl hmj)
  rcases lt_trichotomy (m : ℕ) j with hmj | hmj | hmj
  · left
    have hne : m ≠ planarFst j r := fun e ↦ by simp [e, planarFst] at hmj
    rw [PlanarTurn.fibreDeriv_timeMap_apply, if_pos hmj]
    simp [hm, hne]
  · obtain rfl : m = planarFst j r := Fin.ext hmj
    by_cases hM : T.IsMiddle x
    · left
      have hij : (planarSnd j r : ℕ) ≤ i := by
        simpa [Fin.le_def, planarFst, planarSnd] using hm
      rw [PlanarTurn.fibreDeriv_timeMap_apply, if_neg (by simp [planarFst]), if_pos hmj]
      by_cases hi : i = planarSnd j r
      · subst hi
        have hne := hT.snd _ hx p hp hM
        simp [hm, c]
        field_simp
        ring
      · have hlt : ¬ i ≤ planarSnd j r := fun h ↦ hi (le_antisymm h hij)
        have hne : planarSnd j r ≠ planarFst j r := by simp [planarFst, planarSnd, Fin.ext_iff]
        simp [hm, c, hi, hlt, hne]
    · obtain ⟨i', hi', hout⟩ := exists_timeMap_outside hM
      exact Or.inr (Or.inr ⟨i', hi', Nat.lt_succ_of_le (Fin.le_def.1 hi'), hout⟩)
  · exact Or.inr (Or.inl hmj)

end TangleGeneral.Free
