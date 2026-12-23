import Canon.TangleGeneral.Higher.Proofs.Members.Sheet
import Canon.TangleGeneral.Higher.Proofs.Morse.BirthHeight

/-!
# Birth members over aligned planes

A birth member is a member whose height is that of a birth and whose plane is aligned: the last
horizontal directions read the coordinates up to the axis, the axis in the last of them.  It is
placed when the plane misses the intervals of the other directions, the profile less the square of
a row is below the box over the intervals of that row, the axis misses the intervals of the last
horizontal direction while the profile is in the box, and the critical values there miss those of
the last time.

## Main definitions

* `TangleGeneral.Higher.Member.IsAligned p`: the alignment.
* `TangleGeneral.Higher.IsBirthPlaced`: the conditions on intervals and profile.

## Main results

* `TangleGeneral.Higher.Member.isPlaced_sheet_of_moving`: members placed by moving vectors.
* `TangleGeneral.Higher.IsBirthPlaced.isPlaced_sheet`: birth members are placed.
-/

open Set HigherBord Function
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ}

namespace Member

variable (M : Member k n l) {kk : Fin (k + (n + 1)) → ℕ} {I : ∀ i, IntSimplex (kk i) l}

/-- The differential of the sheets of a member along the plane. -/
theorem fderiv_sheet_path (τ v : Fin (n + 1) → ℝ) (σ : Fin (l + 1) → ℝ) :
    fderiv ℝ M.sheet.path (τ, σ) (v, 0) =
      horizontalIncl k n (M.dir σ v) + M.slope (τ, σ) v • lastUnit k n := by
  have h := DFunLike.congr_fun (M.fderiv_point_inl (τ, σ)) v
  simpa [sheet] using h

/-- **Members are placed by moving vectors**: where a point lies over an interval of a horizontal
direction, the plane reaches every value of the horizontal coordinates from that direction on,
and some vector without such coordinates moves the height; critical values avoid the intervals of
the last time. -/
theorem isPlaced_sheet_of_moving
    (hmove : ∀ (τ : Fin (n + 1) → ℝ) (s : ExtSimplex l),
      (M.sheet.path (τ, s.1), s) ∈ boxFamily I → ∀ i : Fin (k + n), ∀ j,
        (I i.castSucc).a j s ≤ M.dir s.1 τ i → M.dir s.1 τ i ≤ (I i.castSucc).b j s →
          (∀ w : Fin (k + n) → ℝ, ∃ v, ∀ r, i ≤ r → M.dir s.1 v r = w r) ∧
            ∃ e, (∀ r, i ≤ r → M.dir s.1 e r = 0) ∧ M.slope (τ, s.1) e ≠ 0)
    (hcrit : ∀ (τ : Fin (n + 1) → ℝ) (s : ExtSimplex l),
      (M.sheet.path (τ, s.1), s) ∈ boxFamily I → M.slope (τ, s.1) = 0 → ∀ j,
        M.height (τ, s.1) < (I (Fin.last (k + n))).a j s ∨
          (I (Fin.last (k + n))).b j s < M.height (τ, s.1)) :
    M.sheet.IsPlaced I := by
  intro τ s hbox i j h h' w
  induction i using Fin.lastCases with
  | cast i =>
    rw [sheet_path_castSucc] at h h'
    obtain ⟨hv, e, he, hne⟩ := hmove τ s hbox i j h h'
    obtain ⟨v, hv⟩ := hv fun r ↦ if hr : i.castSucc ≤ r.castSucc then w ⟨_, hr⟩ else 0
    let c := (w ⟨Fin.last (k + n), Fin.le_last _⟩ - M.slope (τ, s.1) v) / M.slope (τ, s.1) e
    refine ⟨v + c • e, funext fun ⟨r, hr⟩ ↦ ?_⟩
    show fderiv ℝ M.sheet.path (τ, s.1) (v + c • e, 0) r = w ⟨r, hr⟩
    rw [fderiv_sheet_path]
    induction r using Fin.lastCases with
    | cast r =>
      have hle : i ≤ r := Fin.castSucc_le_castSucc_iff.1 hr
      simp [horizontalIncl, lastUnit, Fin.castSucc_ne_last, hv r hle, he r hle, hle]
    | last => simp [horizontalIncl, lastUnit, c, div_mul_cancel₀ _ hne]
  | last =>
    replace h : (I (Fin.last (k + n))).a j s ≤ M.height (τ, s.1) := M.sheet_path_last _ ▸ h
    replace h' : M.height (τ, s.1) ≤ (I (Fin.last (k + n))).b j s := M.sheet_path_last _ ▸ h'
    obtain ⟨e, hne⟩ : ∃ e, M.slope (τ, s.1) e ≠ 0 := by
      by_contra hc
      push Not at hc
      rcases hcrit τ s hbox (ContinuousLinearMap.ext hc) j with e | e <;> linarith
    refine ⟨(w ⟨_, le_rfl⟩ / M.slope (τ, s.1) e) • e, funext fun ⟨r, hr⟩ ↦ ?_⟩
    obtain rfl : r = Fin.last (k + n) := Fin.last_le_iff.1 hr
    show fderiv ℝ M.sheet.path (τ, s.1) (_, 0) _ = _
    rw [fderiv_sheet_path]
    simp [horizontalIncl, lastUnit, div_mul_cancel₀ _ hne]

/-- The plane is aligned up to `p`: the horizontal times from the last backwards read the
coordinates from `p` backwards. -/
def IsAligned (p : Fin (n + 1)) : Prop :=
  ∀ (s : ExtSimplex l) (τ : Fin (n + 1) → ℝ) (a : Fin (n + 1)), a ≤ p → ∀ r : Fin (k + n),
    k ≤ (r : ℕ) → (r : ℕ) + (p : ℕ) + 1 = k + n + a → M.dir s.1 τ r = τ a

end Member

/-- The conditions on intervals and profile of a birth member: the plane misses the intervals of
the directions of space and of those without a coordinate, and the three conditions on the
profile over the intervals of a row, of the axis and of the last time. -/
structure IsBirthPlaced (M : Member k n l) (p : Fin (n + 1)) (μ : ℝ × (Fin (l + 1) → ℝ) → ℝ)
    {kk : Fin (k + (n + 1)) → ℕ} (I : ∀ i, IntSimplex (kk i) l) : Prop where
  /-- The other horizontal coordinates avoid their intervals. -/
  avoid : ∀ (τ : Fin (n + 1) → ℝ) (s : ExtSimplex l),
    (M.sheet.path (τ, s.1), s) ∈ boxFamily I → ∀ r : Fin (k + n),
      ((r : ℕ) < k ∨ (r : ℕ) + p + 1 < k + n) → ∀ j,
        M.dir s.1 τ r < (I r.castSucc).a j s ∨ (I r.castSucc).b j s < M.dir s.1 τ r
  /-- Over the intervals of a row the profile less the square of the row is below the box. -/
  row : ∀ (s : ExtSimplex l) (r ax : Fin (k + n)), k ≤ (r : ℕ) → r < ax →
    k + n ≤ (r : ℕ) + p + 1 → (ax : ℕ) + 1 = k + n → ∀ j t X,
      (I r.castSucc).a j s ≤ t → t ≤ (I r.castSucc).b j s → (I ax.castSucc).a 0 s < X →
        X < (I ax.castSucc).b (Fin.last _) s → μ (X, s.1) - t ^ 2 ≤ (I (Fin.last (k + n))).a 0 s
  /-- The axis avoids the intervals while the profile is in the box. -/
  first : ∀ (s : ExtSimplex l) (ax : Fin (k + n)), k ≤ (ax : ℕ) → (ax : ℕ) + 1 = k + n →
    ∀ X, (I ax.castSucc).a 0 s < X → X < (I ax.castSucc).b (Fin.last _) s →
      (I (Fin.last (k + n))).a 0 s < μ (X, s.1) →
      μ (X, s.1) < (I (Fin.last (k + n))).b (Fin.last _) s → ∀ j,
        X < (I ax.castSucc).a j s ∨ (I ax.castSucc).b j s < X
  /-- The critical values avoid the intervals of the last time. -/
  last : ∀ (s : ExtSimplex l) X, deriv (fun x ↦ μ (x, s.1)) X = 0 →
    (M.sheet.path (Pi.single p X, s.1), s) ∈ boxFamily I → ∀ j,
      μ (X, s.1) < (I (Fin.last (k + n))).a j s ∨ (I (Fin.last (k + n))).b j s < μ (X, s.1)

variable {M : Member k n l} {p : Fin (n + 1)} {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ}
  {kk : Fin (k + (n + 1)) → ℕ} {I : ∀ i, IntSimplex (kk i) l}

namespace Member

/-- The rows of an aligned member read their coordinates. -/
theorem IsAligned.dir_row (hp : M.IsAligned p) (s : ExtSimplex l) (τ : Fin (n + 1) → ℝ)
    {r : Fin (k + n)} (hr : k ≤ (r : ℕ)) (hr' : k + n ≤ (r : ℕ) + p + 1) :
    M.dir s.1 τ r = τ ⟨(r : ℕ) + p + 1 - (k + n), by omega⟩ :=
  hp s τ _ (Fin.le_def.2 (by simp; omega)) r hr (by simp; omega)

/-- The rows from one on take all values. -/
theorem IsAligned.exists_dir_eq (hp : M.IsAligned p) (s : ExtSimplex l) {i : Fin (k + n)}
    (hi : k ≤ (i : ℕ)) (hi' : k + n ≤ (i : ℕ) + p + 1) (w : Fin (k + n) → ℝ) :
    ∃ v, ∀ r, i ≤ r → M.dir s.1 v r = w r := by
  refine ⟨fun b ↦ if hb : k + n ≤ (i : ℕ) + p + 1 ∧ b ≤ p then
    w ⟨k + n + b - (p + 1), by omega⟩ else 0, fun r hr ↦ ?_⟩
  have hr' := Fin.le_def.1 hr
  rw [hp.dir_row s _ (hi.trans hr') (by omega),
    dif_pos ⟨hi', Fin.le_def.2 (by simp; omega)⟩]
  congr 1
  exact Fin.ext (by simp; omega)

/-- Where no vector without the rows from one on moves the height, the coordinates outside these
rows vanish. -/
theorem IsAligned.eq_zero_of_slope (hp : M.IsAligned p) (hμ : ContDiff ℝ ∞ μ)
    (hheight : M.height = birthHeight p μ) (s : ExtSimplex l) {i : Fin (k + n)}
    (hi : k ≤ (i : ℕ)) (hi' : k + n ≤ (i : ℕ) + p + 1) {τ : Fin (n + 1) → ℝ}
    (h : ∀ e, (∀ r, i ≤ r → M.dir s.1 e r = 0) → M.slope (τ, s.1) e = 0) {b : Fin (n + 1)}
    (hb : (b : ℕ) + (k + n) < i + p + 1 ∨ p < b) : τ b = 0 := by
  have hne : b ≠ p := by
    rintro rfl
    rcases hb with hb | hb
    · omega
    · exact lt_irrefl _ hb
  have e := h (Pi.single b 1) fun r hr ↦ by
    have hr' := Fin.le_def.1 hr
    rw [hp.dir_row s _ (hi.trans hr') (by omega), Pi.single_eq_of_ne]
    intro e
    rw [← e, Fin.lt_def] at hb
    simp at hb
    omega
  rw [Member.slope, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, hheight,
    fderiv_birthHeight_inl hμ, Pi.single_eq_of_ne hne.symm, zero_mul, zero_add,
    Finset.sum_eq_single b (fun c _ hcb ↦ by simp [hcb]) (by simp), Pi.single_eq_same] at e
  simpa [axisSign_ne_zero hne] using e

end Member

/-- Where the coordinates past the axis vanish, a negative square bounds the height. -/
theorem birthHeight_le_sub_sq {τ : Fin (n + 1) → ℝ} {σ : Fin (l + 1) → ℝ}
    (h : ∀ b, p < b → τ b = 0) {a : Fin (n + 1)} (ha : a < p) :
    birthHeight p μ (τ, σ) ≤ μ (τ p, σ) - τ a ^ 2 := by
  have hsum : ∀ b, axisSign p b * τ b ^ 2 ≤ if b = a then -(τ a ^ 2) else 0 := fun b ↦ by
    split_ifs with hb
    · subst hb
      simp [axisSign, ha]
    · rcases lt_trichotomy b p with hbp | rfl | hbp
      · simp [axisSign, hbp, sq_nonneg]
      · simp [axisSign_self]
      · simp [h b hbp]
  rw [birthHeight, sub_eq_add_neg]
  exact add_le_add le_rfl ((Finset.sum_le_sum fun b _ ↦ hsum b).trans_eq (by simp))

/-- **Birth members are placed.** -/
theorem IsBirthPlaced.isPlaced_sheet (h : IsBirthPlaced M p μ I) (hμ : ContDiff ℝ ∞ μ)
    (hp : M.IsAligned p) (hheight : M.height = birthHeight p μ) : M.sheet.IsPlaced I := by
  refine M.isPlaced_sheet_of_moving (fun τ s hbox i j h₁ h₂ ↦ ?_) fun τ s hbox hs j ↦ ?_
  · have hik : k ≤ (i : ℕ) := not_lt.1 fun hi ↦ by
      rcases h.avoid τ s hbox i (Or.inl hi) j with e | e <;> linarith
    have hip : k + n ≤ (i : ℕ) + p + 1 := not_lt.1 fun hi ↦ by
      rcases h.avoid τ s hbox i (Or.inr hi) j with e | e <;> linarith
    refine ⟨hp.exists_dir_eq s hik hip, ?_⟩
    by_contra hc
    push Not at hc
    -- all coordinates outside the rows from this one on vanish
    have hzero := fun b ↦ hp.eq_zero_of_slope hμ hheight s hik hip hc (b := b)
    have hlast := hbox (Fin.last (k + n))
    simp only [Member.sheet_path_last, hheight] at hlast
    let ax : Fin (k + n) := ⟨k + n - 1, by omega⟩
    have hiax : i ≤ ax := Fin.le_def.2 (by simp [ax]; omega)
    have hX := hbox ax.castSucc
    simp only [Member.sheet_path_castSucc,
      hp.dir_row s τ (hik.trans hiax) (by simp [ax]; omega)] at hX
    have hax : (⟨(ax : ℕ) + p + 1 - (k + n), by omega⟩ : Fin (n + 1)) = p :=
      Fin.ext (by simp [ax]; omega)
    rw [hax] at hX
    rw [hp.dir_row s τ hik hip] at h₁ h₂
    set a : Fin (n + 1) := ⟨(i : ℕ) + p + 1 - (k + n), by omega⟩ with ha
    rcases eq_or_lt_of_le hiax with he | hlt
    · rw [show a = p from Fin.ext (by simp [a, he, ax]; omega)] at h₁ h₂
      rw [← he] at hX
      have hτ : τ = Pi.single p (τ p) := funext fun b ↦ by
        rcases eq_or_ne b p with rfl | hb
        · simp
        rw [Pi.single_eq_of_ne hb]
        exact hzero b (by
          rcases lt_or_gt_of_ne hb with hb | hb
          · exact Or.inl (by have := Fin.lt_def.1 hb; simp [he, ax]; omega)
          · exact Or.inr hb)
      rw [hτ, birthHeight_single] at hlast
      rcases h.first s i hik (by rw [he]; simp [ax]; omega) (τ p) hX.1 hX.2 hlast.1
        hlast.2 j with e | e <;> linarith
    · have hap : a < p := by
        have := Fin.lt_def.1 hlt
        refine Fin.lt_def.2 ?_
        simp [a, ax] at this ⊢
        omega
      have hle := birthHeight_le_sub_sq (μ := μ) (σ := s.1) (fun b hb ↦ hzero b (Or.inr hb)) hap
      have := h.row s i ax hik hlt hip (by simp [ax]; omega) j (τ a) (τ p) h₁ h₂ hX.1 hX.2
      linarith [hlast.1]
  · have hcr := (fderiv_birthHeight_eq_zero_iff hμ τ s.1).1 fun v ↦ by
      rw [← hheight]
      exact DFunLike.congr_fun hs v
    obtain ⟨hτ, hd⟩ := hcr
    have hval : M.height (τ, s.1) = μ (τ p, s.1) := by
      rw [hheight]
      conv_lhs => rw [hτ]
      exact birthHeight_single _ _
    rw [hval]
    exact h.last s _ hd (hτ ▸ hbox) j

end TangleGeneral.Higher
