import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.Outwards

/-!
# Walls of flat members

A flat member has the axes of the rows across its axis, and there its form is the squares of the
coordinates which are not read with one factor less those of the rows.  So it is steep in the rows
by one, and walls hold it as soon as the square of the gap is at least the height and the factor
times the square of the room at least the height with the squares of the rows.  The standard
intervals are such walls, so over them the member moves to walls further out between walls.

## Main results

* `TangleGeneral.Higher.isWalled_of_flat`: **flat members between walls.**
* `TangleGeneral.Higher.isWalled_standard`: **over the standard intervals.**
-/

open Set Function

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {K : Fin (k + (n + 1)) → ℕ}

/-- The form of a flat member: the products of the coordinates which are not read with a factor
less those of the rows. -/
def flatProduct (p : Fin (n + 1)) (d : ℝ) (z z' : Fin (k + n) → ℝ) : ℝ :=
  d * ∑ r, (if IsUnread p r then z r * z' r else 0) -
    ∑ r, if IsLowerRow p r then z r * z' r else 0

variable {p : Fin (n + 1)}

/-- There are at most as many rows as times before the last. -/
theorem sum_lowerRow_le {f : Fin (k + n) → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ r, IsLowerRow p r → f r ≤ w) :
    ∑ r, (if IsLowerRow p r then f r else 0) ≤ n * w := by
  rw [Fin.sum_univ_add, Finset.sum_eq_zero fun r _ ↦ if_neg fun e ↦ ?_, zero_add]
  · refine (Finset.sum_le_card_nsmul _ _ w fun r _ ↦ ?_).trans (by simp)
    split_ifs with e
    exacts [h _ e, hw]
  · have := e.1
    simp at this
    omega

variable {side : ∀ i, Fin (K i + 1) → Bool} {M : BoxMember k n K}

/-- **Flat members between walls.** -/
theorem isWalled_of_flat {d left right w H D room : ℝ} (hn : 0 < n) (hd : d ≠ 0) (hD : 0 ≤ D)
    (hroom₀ : 0 ≤ room) (hrise : H ≤ D ^ 2) (hroom : H + n * w ^ 2 ≤ |d| * room ^ 2)
    (hc : ∀ r : Fin (k + n), (r : ℕ) + 1 = k + n → M.centre r = 0)
    (hv : ∀ r : Fin (k + n), (r : ℕ) + 1 = k + n → M.speed r = 1)
    (hacross : ∀ z ∈ M.across, ∀ r : Fin (k + n), (r : ℕ) + 1 = k + n → z r = 0)
    (haxes : ∀ r, IsLowerRow p r → (Pi.single r 1 : Fin (k + n) → ℝ) ∈ M.across)
    (hsymm : ∀ z z', M.form z z' = M.form z' z)
    (hform : ∀ z ∈ M.across, ∀ z' ∈ M.across, M.form z z' = flatProduct p d z z')
    (haxis : ∀ r : Fin (k + n), (r : ℕ) + 1 = k + n →
      left ≤ M.lo r.castSucc 0 ∧ M.hi r.castSucc (Fin.last _) ≤ right)
    (hwindow : ∀ X ∈ Icc left right, M.hi (Fin.last (k + n)) (Fin.last _) - M.profile X ≤ H ∧
      M.profile X - M.lo (Fin.last (k + n)) 0 ≤ H)
    (hnarrow : ∀ r, IsLowerRow p r → ∀ X ∈ Icc left right,
      -w ≤ M.lo r.castSucc 0 - M.base X r ∧ M.hi r.castSucc (Fin.last _) - M.base X r ≤ w)
    (hrow : ∀ r, IsLowerRow p r → ∀ j, ∀ X ∈ Icc left right,
      (side r.castSucc j = true → D ≤ M.lo r.castSucc j - M.base X r) ∧
        (side r.castSucc j = false → M.hi r.castSucc j - M.base X r ≤ -D))
    (havoid : ∀ r, IsUnread p r → ∀ j, ∀ X ∈ Icc left right,
      (side r.castSucc j = true → room < M.lo r.castSucc j - M.base X r) ∧
        (side r.castSucc j = false → M.hi r.castSucc j - M.base X r < -room)) :
    IsWalled p side ⟨left, right, w, H, 1, D, room⟩ M := by
  classical
  -- the part of a vector at the rows is across
  let rows : (Fin (k + n) → ℝ) → Fin (k + n) → ℝ := fun v ↦
    ∑ r, if IsLowerRow p r then v r • Pi.single r 1 else 0
  have hrows_mem : ∀ v, rows v ∈ M.across := fun v ↦ Submodule.sum_mem _ fun r _ ↦ by
    split_ifs with h
    exacts [Submodule.smul_mem _ _ (haxes r h), Submodule.zero_mem _]
  have hrows_apply : ∀ v r, rows v r = if IsLowerRow p r then v r else 0 := fun v r ↦ by
    simp only [rows, Finset.sum_apply]
    rw [Finset.sum_eq_single r (fun b _ hb ↦ ?_) (by simp)]
    · split_ifs <;> simp
    · split_ifs <;> simp [hb.symm]
  exact
  { pos := hn
    centre_axis := hc
    speed_axis := hv
    across_axis := hacross
    onto := fun v ↦ ⟨rows v, hrows_mem v, fun r hr ↦ by rw [hrows_apply, if_pos hr]⟩
    symm := hsymm
    steep_pos := one_pos
    gap_nonneg := hD
    axis_span := haxis
    row_span := hnarrow
    high := hwindow
    rise := fun X hX ↦ by simpa using (hwindow X hX).2.trans hrise
    row := hrow
    avoid := havoid
    neg := fun z hz hst r hr ↦ by
      have hz' : z - rows z ∈ M.across := Submodule.sub_mem _ hz (hrows_mem z)
      have h0 := hst _ hz' fun a ha ↦ by
        rw [Pi.sub_apply, hrows_apply, if_pos ha, sub_self]
      rw [hform z hz _ hz', flatProduct] at h0
      have hunread : ∀ a, IsUnread p a → rows z a = 0 := fun a ha ↦ by
        rw [hrows_apply, if_neg fun e ↦ ?_]
        rcases ha with ha | ha <;> have := e.1 <;> have := e.2.1 <;> omega
      rw [Finset.sum_eq_zero (f := fun a ↦ if IsLowerRow p a then z a * (z - rows z) a else 0)
        fun a _ ↦ ?_, sub_zero] at h0
      swap
      · split_ifs with e
        · rw [Pi.sub_apply, hrows_apply, if_pos e, sub_self, mul_zero]
        · rfl
      have hsum : ∑ a, (if IsUnread p a then z a * z a else 0) = 0 := by
        refine Eq.trans (Finset.sum_congr rfl fun a _ ↦ ?_) ((mul_eq_zero.1 h0).resolve_left hd)
        split_ifs with e
        · rw [Pi.sub_apply, hunread a e, sub_zero]
        · rfl
      show M.form z z ≤ -(1 * z r ^ 2)
      rw [hform z hz z hz, flatProduct, hsum, mul_zero, zero_sub, one_mul, neg_le_neg_iff, sq]
      exact le_of_eq_of_le (if_pos hr).symm (Finset.single_le_sum
        (f := fun a ↦ if IsLowerRow p a then z a * z a else 0)
        (fun a _ ↦ by split_ifs <;> simp [mul_self_nonneg]) (Finset.mem_univ r))
    confined := fun z hz hw hH r hr ↦ by
      rw [hform z hz z hz, flatProduct] at hH
      set U := ∑ a, if IsUnread p a then z a * z a else 0
      have hU : 0 ≤ U :=
        Finset.sum_nonneg fun a _ ↦ by split_ifs <;> simp [mul_self_nonneg]
      have hR := sum_lowerRow_le (p := p) (f := fun a ↦ z a * z a) (sq_nonneg w) fun a ha ↦ by
        rw [← sq]
        exact sq_le_sq' (abs_le.1 (hw a ha)).1 (abs_le.1 (hw a ha)).2
      have hR₀ : 0 ≤ ∑ a, if IsLowerRow p a then z a * z a else 0 :=
        Finset.sum_nonneg fun a _ ↦ by split_ifs <;> simp [mul_self_nonneg]
      have hdU : |d| * U ≤ |d| * room ^ 2 := by
        rw [← abs_of_nonneg hU, ← abs_mul]
        exact (abs_le.2 ⟨by linarith [(abs_le.1 hH).1], by linarith [(abs_le.1 hH).2]⟩).trans hroom
      refine abs_le_of_sq_le_sq ?_ hroom₀
      rw [sq]
      exact (le_of_eq_of_le (if_pos hr).symm (Finset.single_le_sum
        (f := fun a ↦ if IsUnread p a then z a * z a else 0)
        (fun a _ ↦ by split_ifs <;> simp [mul_self_nonneg]) (Finset.mem_univ r))).trans
          (le_of_mul_le_mul_left hdU (abs_pos.2 hd)) }

/-- **Over the standard intervals**: the axis within four, the last time within three, the
others between eight and nine on their sides, and the profile within sixty-one. -/
theorem isWalled_standard {d : ℝ} (hn : 0 < n) (hd : 3 * ((n : ℝ) + 1) ≤ |d|)
    (hacross : ∀ z ∈ M.across, ∀ r : Fin (k + n), (r : ℕ) + 1 = k + n → z r = 0)
    (haxes : ∀ r, IsLowerRow p r → (Pi.single r 1 : Fin (k + n) → ℝ) ∈ M.across)
    (hsymm : ∀ z z', M.form z z' = M.form z' z)
    (hform : ∀ z ∈ M.across, ∀ z' ∈ M.across, M.form z z' = flatProduct p d z z')
    (hc : ∀ r, M.centre r = 0)
    (hv : ∀ r : Fin (k + n), M.speed r = if (r : ℕ) + 1 = k + n then 1 else 0)
    (hprofile : ∀ X ∈ Icc (-4 : ℝ) 4, |M.profile X| ≤ 61)
    (haxis : ∀ r : Fin (k + n), (r : ℕ) + 1 = k + n →
      -4 ≤ M.lo r.castSucc 0 ∧ M.hi r.castSucc (Fin.last _) ≤ 4)
    (hlast : -3 ≤ M.lo (Fin.last (k + n)) 0 ∧ M.hi (Fin.last (k + n)) (Fin.last _) ≤ 3)
    (hother : ∀ r : Fin (k + n), (r : ℕ) + 1 < k + n →
      -9 ≤ M.lo r.castSucc 0 ∧ M.hi r.castSucc (Fin.last _) ≤ 9 ∧ ∀ j,
        (side r.castSucc j = true → 8 ≤ M.lo r.castSucc j) ∧
          (side r.castSucc j = false → M.hi r.castSucc j ≤ -8)) :
    IsWalled p side ⟨-4, 4, 9, 64, 1, 8, 6⟩ M := by
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd₀ : d ≠ 0 := fun e ↦ by
    rw [e, abs_zero] at hd
    linarith
  have hbase : ∀ r : Fin (k + n), (r : ℕ) + 1 < k + n → ∀ X, M.base X r = 0 := fun r hr X ↦ by
    simp [BoxMember.base, hc, hv, hr.ne]
  refine isWalled_of_flat hn hd₀ (by norm_num) (by norm_num) (by norm_num) (by nlinarith)
    (fun r _ ↦ hc r) (fun r hr ↦ by rw [hv, if_pos hr]) hacross haxes hsymm hform haxis
    (fun X hX ↦ ?_) (fun r hr X _ ↦ ?_) (fun r hr j X _ ↦ ?_) fun r hr j X _ ↦ ?_
  · obtain ⟨l₁, l₂⟩ := abs_le.1 (hprofile X hX)
    constructor <;> linarith [hlast.1, hlast.2]
  · rw [hbase r hr.2.2, sub_zero, sub_zero]
    exact ⟨(hother r hr.2.2).1, (hother r hr.2.2).2.1⟩
  · rw [hbase r hr.2.2, sub_zero, sub_zero]
    exact (hother r hr.2.2).2.2 j
  · have hr' : (r : ℕ) + 1 < k + n := by rcases hr with e | e <;> omega
    rw [hbase r hr', sub_zero, sub_zero]
    exact ⟨fun e ↦ by linarith [((hother r hr').2.2 j).1 e],
      fun e ↦ by linarith [((hother r hr').2.2 j).2 e]⟩

end TangleGeneral.Higher
