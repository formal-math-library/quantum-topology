import Canon.TangleGeneral.DimensionOne.Proofs.Halves.ShapeBoundary
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.Member

/-!
# Where the stages are placed

Before the straightening the stages stay within one of the vertical axis and their critical
values within three of the height two, so they are placed in selected standard intervals of the
long cell when the middle time is not selected or the time is zero.  In the cell whose intervals
move with the straightening from these to those of the paths of births they are always placed.

## Main definitions

* `TangleGeneral.DimensionOne.longIntervals`: the standard intervals of the long cell.
* `TangleGeneral.DimensionOne.StageData.intervals`: the moving intervals of the cell.

## Main results

* `TangleGeneral.DimensionOne.StageData.isPlaced_long`, `StageData.isPlaced_intervals`.
-/

open Real Set TangleGeneral.Generation HigherBord HigherTangle
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k l : ℕ}

/-- The horizontal coordinate of a stage is at most that of the zigzag and its line. -/
theorem ZigStage.abs_across_le (Z : ZigStage) (τ : ℝ) :
    |Z.across τ| ≤ (1 - Z.mix) / 2 + Z.mix * (Z.fade / 2 + Z.tilt * |τ|) := by
  obtain ⟨h₀, h₁⟩ := Z.isParams.mem
  have hz : |zigAcross τ| ≤ 1 / 2 := by
    have h₅ := abs_le.1 (abs_bend_le (τ + 3 / 4))
    have h₆ := abs_le.1 (abs_bend_le (τ - 3 / 4))
    rw [zigAcross, abs_le]
    constructor <;> linarith
  have hb : |birthAcross τ| ≤ 1 / 2 := by
    rw [birthAcross, abs_le]
    constructor <;> linarith [smoothTransition.nonneg ((τ + 2) / 4),
      smoothTransition.le_one ((τ + 2) / 4)]
  have hc : |Z.cross τ| ≤ Z.fade / 2 + Z.tilt * |τ| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
    · rw [abs_mul, abs_of_nonneg Z.fade_mem.1]
      linarith [mul_le_mul_of_nonneg_left hb Z.fade_mem.1]
    · rw [abs_mul, abs_of_nonneg Z.tilt_nonneg]
  rw [ZigStage.across, abs_mul, abs_of_nonneg Z.span_mem.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) Z.span_mem.2).trans ((abs_add_le _ _).trans ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 h₁), abs_of_nonneg h₀]
  linarith [mul_le_mul_of_nonneg_left hz (sub_nonneg.2 h₁), mul_le_mul_of_nonneg_left hc h₀]

/-- The standard intervals of the long cell. -/
def longIntervals (k l : ℕ) (i : Fin (k + 1)) : IntSimplex (longCell k i).len l :=
  standardIntervals _ l

/-- A value of a cubic with critical points within one bounds its argument. -/
theorem abs_lt_of_abs_cubic_lt {τ c b r : ℝ} (hc : c ≤ 1) (h : |τ ^ 3 - 3 * c * τ| < b)
    (hr : 3 ≤ r) (hr' : b ≤ r ^ 3 - 3 * r) : |τ| < r := by
  by_contra hn
  have h1 := not_lt.1 hn
  have e1 : |τ| ^ 3 - 3 * |τ| ≤ |τ ^ 3 - 3 * c * τ| := by
    rcases abs_cases τ with ⟨e2, -⟩ | ⟨e2, -⟩ <;> rw [e2] at h1 ⊢
    · exact le_trans (by nlinarith) (le_abs_self _)
    · exact le_trans (by nlinarith) (neg_le_abs _)
  nlinarith [mul_nonneg (sub_nonneg.2 h1)
    (show 0 ≤ |τ| ^ 2 + |τ| * r + r ^ 2 - 3 by nlinarith)]

namespace StageData

variable (D : StageData k l)

/-- The part of the straightening after its middle. -/
def blend (σ : Fin (l + 1) → ℝ) : ℝ :=
  smoothTransition (2 * D.straight σ - 1)

/-- The height about which the stages turn over, in the part after the middle. -/
theorem offset_eq (σ : Fin (l + 1) → ℝ) : D.offset σ = 2 * (1 - D.blend σ) :=
  rfl

/-- The horizontal coordinates of the points. -/
theorem path_castSucc (τ : ℝ) (σ : Fin (l + 1) → ℝ) (i : Fin k) :
    D.path (τ, σ) i.castSucc = D.acrossAt (τ, σ) * D.dir σ i := by
  simp [path]

/-- The heights of the points. -/
theorem path_last (τ : ℝ) (σ : Fin (l + 1) → ℝ) :
    D.path (τ, σ) (Fin.last k) = D.sign * D.heightAt (τ, σ) + D.offset σ := by
  simp [path]

/-- A horizontal coordinate is at most that of the stage. -/
theorem abs_path_castSucc_le (τ : ℝ) (s : ExtSimplex l) (i : Fin k) :
    |D.path (τ, s.1) i.castSucc| ≤ |(D.stage s.1).across τ| := by
  rw [path_castSucc, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (D.abs_dir_le s i)

/-- A height about the turning height has the absolute value of that of the stage. -/
theorem abs_path_last_sub (τ : ℝ) (σ : Fin (l + 1) → ℝ) :
    |D.path (τ, σ) (Fin.last k) - D.offset σ| = |(D.stage σ).height τ| := by
  rw [path_last, add_sub_cancel_right, abs_mul, D.abs_sign, one_mul]
  rfl

/-- The last velocity vanishes where the slope of the stage does. -/
theorem velocity_last_eq_zero_iff {kk : Fin (k + 1) → ℕ} (I : ∀ i, IntSimplex (kk i) l) (τ : ℝ)
    (s : ExtSimplex l) : (D.curve I).velocity (τ, s.1) (Fin.last k) = 0 ↔
      zigSlope (D.stage s.1).mix (D.stage s.1).centre (D.stage s.1).factor τ = 0 := by
  rw [velocity_curve, Fin.snoc_last, climb, mul_eq_zero, or_iff_right D.sign_ne_zero]

/-- **The critical values lie within three.** -/
theorem abs_height_lt_three {τ : ℝ} {s : ExtSimplex l}
    (h : zigSlope (D.stage s.1).mix (D.stage s.1).centre (D.stage s.1).factor τ = 0) :
    |(D.stage s.1).height τ| < 3 - D.blend s.1 := by
  obtain ⟨h₀, h₁⟩ := (D.stage s.1).isParams.mem
  rcases (smoothTransition.nonneg (2 * D.straight s.1 - 1)).eq_or_lt with hw | hw
  · have hτ := (near_of_zigSlope_le (D.stage s.1).isParams (τ := τ) (by
      rw [h, abs_zero]; linarith)).1
    have hf : (D.stage s.1).factor = 1 / 4 ∧ (D.stage s.1).centre ∈ Icc (-(1 / 16) : ℝ) 1 := by
      have c₀ := smoothTransition.nonneg (3 * D.time s.1 - 1)
      have c₁ := smoothTransition.le_one (3 * D.time s.1 - 1)
      simp only [stage, stageAt, stageFactor, stageCentre, ← hw]
      refine ⟨by norm_num, ?_, ?_⟩ <;> linarith
    rw [blend, ← hw, sub_zero, ZigStage.height, hf.1]
    exact abs_zigMix_lt (D.stage s.1).isParams.mem hf.2 (hτ.le.trans (by norm_num))
  · have hm : (D.stage s.1).mix = 1 := by
      simp only [stage, stageAt, stageMix]
      rw [smoothTransition.one_of_one_le (x := 2 * D.straight s.1)
        (by linarith [not_le.1 fun hn : 2 * D.straight s.1 - 1 ≤ 0 ↦
          hw.ne' (smoothTransition.zero_of_nonpos hn)])]
      ring
    rw [hm, zigSlope, sub_self, zero_mul, zero_add, one_mul, mul_eq_zero] at h
    obtain ⟨ha, ha'⟩ := (D.stage s.1).isParams.factor
    have hc := h.resolve_left (by positivity)
    have hτ : τ ^ 2 ≤ 1 := by linarith [(D.stage s.1).isParams.centre.2]
    have he : (D.stage s.1).height τ = -2 * (D.stage s.1).factor * (τ ^ 2 * τ) := by
      rw [ZigStage.height, hm, zigMix]
      linear_combination 3 * (D.stage s.1).factor * τ * hc
    have h1 : |τ ^ 2 * τ| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg τ)]
      exact mul_le_one₀ hτ (abs_nonneg _) (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))
    rw [he, abs_mul, abs_of_nonpos (show -2 * (D.stage s.1).factor ≤ 0 by linarith)]
    nlinarith [smoothTransition.le_one (2 * D.straight s.1 - 1), abs_nonneg (τ ^ 2 * τ),
      show D.blend s.1 = smoothTransition (2 * D.straight s.1 - 1) from rfl]

variable {K : Fin (k + 1) → ℕ} (g : ∀ i, Fin (K i + 1) →o Fin ((longCell k i).len + 1))

/-- At the time zero without straightening the critical heights are two and minus two. -/
theorem abs_height_critical {τ : ℝ} {s : ExtSimplex l} (ht : D.time s.1 = 0)
    (hW : D.straight s.1 ≤ 0)
    (e : zigSlope (D.stage s.1).mix (D.stage s.1).centre (D.stage s.1).factor τ = 0) :
    |(D.stage s.1).height τ| = 2 := by
  have hm : (D.stage s.1).mix = 0 := by
    simp [stage, stageAt, stageMix, ht,
      smoothTransition.zero_of_nonpos (show 2 * D.straight s.1 ≤ 0 by linarith)]
  have hτ : |τ| = 3 / 4 := (D.stage s.1).abs_eq_of_slope_eq_zero (by rw [hm]; norm_num) e
  rw [ZigStage.height, zigMix, hm]
  rcases eq_or_eq_neg_of_abs_eq hτ with rfl | rfl
  · rw [zigHeight_of_ge (by norm_num)]
    norm_num
  · rw [zigHeight_of_le (by norm_num)]
    norm_num

/-- **Before the straightening the stages are placed in the long cell** where the middle time is
not selected or the time is zero. -/
theorem isPlaced_long (hW : ∀ s : ExtSimplex l, D.straight s.1 ≤ 0)
    (h : (∀ s : ExtSimplex l, D.time s.1 = 0) ∨ ∀ x, (g (Fin.last k) x : ℕ) ≠ 1) :
    (D.curve fun i ↦ (longIntervals k l i).reindex (g i)).IsPlaced where
  avoid τ s _ _ i j hj := by
    have hX : |D.path (τ, s.1) i.castSucc| < 1 := by
      refine ((D.abs_path_castSucc_le τ s i).trans
        ((D.stage s.1).abs_across_le τ)).trans_lt ?_
      have hV : smoothTransition (2 * D.straight s.1) = 0 :=
        smoothTransition.zero_of_nonpos (by linarith [hW s])
      obtain ⟨h₀, h₁⟩ := (D.stage s.1).isParams.mem
      rw [show (D.stage s.1).tilt = 0 by simp [stage, stageAt, stageTilt, hV],
        show (D.stage s.1).fade = 1 by simp [stage, stageAt, stageFade, hV]]
      linarith
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hX
    have hy : (g i.castSucc j : ℕ) ≤ 1 := by
      have h₃ := (g i.castSucc j).isLt
      have h₄ := len_longCell_castSucc k i
      omega
    show 4 * ((g i.castSucc j : ℕ) : ℝ) - 1 < D.path (τ, s.1) i.castSucc
    change 4 * ((g i.castSucc j : ℕ) : ℝ) - 3 ≤ D.path (τ, s.1) i.castSucc at hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hy with e | e <;> rw [e] at hj ⊢ <;>
      norm_num at hj ⊢ <;> linarith
  transverse τ s _ _ j hj hj' e := by
    rw [velocity_last_eq_zero_iff] at e
    have hw : D.blend s.1 = 0 := smoothTransition.zero_of_nonpos (by linarith [hW s])
    have hh := D.abs_height_lt_three e
    have ho : D.offset s.1 = 2 := by rw [offset_eq, hw]; norm_num
    rw [hw, sub_zero, ← D.abs_path_last_sub, ho] at hh
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hh
    change 4 * ((g (Fin.last k) j : ℕ) : ℝ) - 3 ≤ D.path (τ, s.1) (Fin.last k) at hj
    change D.path (τ, s.1) (Fin.last k) ≤ 4 * ((g (Fin.last k) j : ℕ) : ℝ) - 1 at hj'
    have hy : (g (Fin.last k) j : ℕ) ≤ 2 := by
      have h₃ := (g (Fin.last k) j).isLt
      have h₄ := len_longCell_last k
      omega
    rcases (show (g (Fin.last k) j : ℕ) = 0 ∨ (g (Fin.last k) j : ℕ) = 1 ∨
      (g (Fin.last k) j : ℕ) = 2 by omega) with e' | e' | e' <;> rw [e'] at hj hj' <;>
        norm_num at hj hj'
    · linarith
    · refine h.elim (fun ht ↦ ?_) fun hg ↦ hg j e'
      have hval := D.abs_height_critical (ht s) (hW s) e
      rw [← D.abs_path_last_sub, ho] at hval
      have := abs_sub_le_iff.2 (⟨by linarith, by linarith⟩ :
        D.path (τ, s.1) (Fin.last k) - 2 ≤ 1 ∧ 2 - D.path (τ, s.1) (Fin.last k) ≤ 1)
      linarith
    · linarith

/-- The end points of the moving intervals of the cell. -/
def intervals (i : Fin (k + 1)) : IntSimplex (cellLengths k i) l where
  a j s := (1 - D.blend s.1) *
      ((longIntervals k l i).reindex (doubleTime k i).toOrderHom).a j s +
    D.blend s.1 * (BirthPath.intervals k l i).a j s
  b j s := (1 - D.blend s.1) *
      ((longIntervals k l i).reindex (doubleTime k i).toOrderHom).b j s +
    D.blend s.1 * (BirthPath.intervals k l i).b j s
  smooth_a j := (((ExtSimplex.isSmooth_const 1).sub ⟨_, smoothTransition.contDiff.comp
      ((contDiff_const.mul D.smooth_straight).sub contDiff_const), fun _ ↦ rfl⟩).mul
      (((longIntervals k l i).reindex (doubleTime k i).toOrderHom).smooth_a j)).add
    (ExtSimplex.IsSmooth.mul ⟨_, smoothTransition.contDiff.comp
      ((contDiff_const.mul D.smooth_straight).sub contDiff_const), fun _ ↦ rfl⟩
        ((BirthPath.intervals k l i).smooth_a j))
  smooth_b j := (((ExtSimplex.isSmooth_const 1).sub ⟨_, smoothTransition.contDiff.comp
      ((contDiff_const.mul D.smooth_straight).sub contDiff_const), fun _ ↦ rfl⟩).mul
      (((longIntervals k l i).reindex (doubleTime k i).toOrderHom).smooth_b j)).add
    (ExtSimplex.IsSmooth.mul ⟨_, smoothTransition.contDiff.comp
      ((contDiff_const.mul D.smooth_straight).sub contDiff_const), fun _ ↦ rfl⟩
        ((BirthPath.intervals k l i).smooth_b j))
  lt j s := by
    have h₀ := smoothTransition.nonneg (2 * D.straight s.1 - 1)
    have h₁ := ((longIntervals k l i).reindex (doubleTime k i).toOrderHom).lt j s
    have h₂ := (BirthPath.intervals k l i).lt j s
    rcases (smoothTransition.le_one (2 * D.straight s.1 - 1)).eq_or_lt with h | h
    · simp only [blend, h, sub_self, zero_mul, zero_add, one_mul]
      exact h₂
    · have e₁ := mul_lt_mul_of_pos_left h₁ (sub_pos.2 h)
      have e₂ := mul_le_mul_of_nonneg_left h₂.le h₀
      simp only [blend]
      linarith
  a_mono a b h s := add_le_add
    (mul_le_mul_of_nonneg_left
      (((longIntervals k l i).reindex (doubleTime k i).toOrderHom).a_mono a b h s)
      (sub_nonneg.2 (smoothTransition.le_one _)))
    (mul_le_mul_of_nonneg_left ((BirthPath.intervals k l i).a_mono a b h s)
      (smoothTransition.nonneg _))
  b_mono a b h s := add_le_add
    (mul_le_mul_of_nonneg_left
      (((longIntervals k l i).reindex (doubleTime k i).toOrderHom).b_mono a b h s)
      (sub_nonneg.2 (smoothTransition.le_one _)))
    (mul_le_mul_of_nonneg_left ((BirthPath.intervals k l i).b_mono a b h s)
      (smoothTransition.nonneg _))

/-- The end points in the cell. -/
theorem intervals_ends (i : Fin (k + 1)) (j : Fin (cellLengths k i + 1)) (s : ExtSimplex l) :
    (D.intervals i).a j s = (1 - D.blend s.1) * (4 * (((j : ℕ) * timeFactor k i : ℕ) : ℝ) - 3) +
        D.blend s.1 * ((2 * BirthPath.wall i + 1) * ((j : ℕ) : ℝ) - BirthPath.wall i - 1) ∧
      (D.intervals i).b j s =
        (1 - D.blend s.1) * (4 * (((j : ℕ) * timeFactor k i : ℕ) : ℝ) - 1) +
          D.blend s.1 * ((2 * BirthPath.wall i + 1) * ((j : ℕ) : ℝ) - BirthPath.wall i) :=
  ⟨rfl, rfl⟩

/-- In the box the parameter is small. -/
theorem abs_lt_six {τ : ℝ} {s : ExtSimplex l}
    (h : (D.path (τ, s.1), s) ∈ boxFamily D.intervals) :
    |(D.stage s.1).height τ| < 5 - 2 * D.blend s.1 := by
  obtain ⟨h₁, h₂⟩ := h (Fin.last k)
  rw [← D.abs_path_last_sub, abs_lt, offset_eq]
  rw [(D.intervals_ends _ _ s).1] at h₁
  rw [(D.intervals_ends _ _ s).2] at h₂
  simp only [timeFactor, if_pos, BirthPath.wall_last, Fin.val_zero, zero_mul, Nat.cast_zero,
    mul_zero, cellLengths_eq, Fin.val_last, one_mul, Nat.cast_ofNat, Nat.cast_one, mul_one] at h₁ h₂
  constructor <;> linarith

/-- In the moving intervals the coordinates of the space stay within their inner walls. -/
theorem abs_path_castSucc_lt {τ : ℝ} {s : ExtSimplex l}
    (hbox : (D.path (τ, s.1), s) ∈ boxFamily D.intervals) (i : Fin k) :
    |D.path (τ, s.1) i.castSucc| < 1 + 2 * D.blend s.1 := by
  have hv₀ := smoothTransition.nonneg (2 * D.straight s.1 - 1)
  have hv₁ := smoothTransition.le_one (2 * D.straight s.1 - 1)
  have hh := D.abs_lt_six hbox
  obtain ⟨hm₀, hm₁⟩ := (D.stage s.1).isParams.mem
  have hV₁ := smoothTransition.le_one (2 * D.straight s.1)
  refine ((D.abs_path_castSucc_le τ s i).trans
    ((D.stage s.1).abs_across_le τ)).trans_lt ?_
  have hV₀ := smoothTransition.nonneg (2 * D.straight s.1)
  rw [show (D.stage s.1).fade = 1 - smoothTransition (2 * D.straight s.1) from rfl,
    show (D.stage s.1).tilt = smoothTransition (2 * D.straight s.1) *
      ((1 - D.blend s.1) / 8 + D.blend s.1) from rfl]
  rcases hv₀.eq_or_lt with hw | hw
  · have hτ : |τ| < 6 := by
      by_contra hn
      linarith [(D.stage s.1).abs_le_abs_height (τ := τ) (by linarith [not_lt.1 hn]),
        not_lt.1 hn, show D.blend s.1 = 0 from hw.symm]
    rw [show D.blend s.1 = 0 from hw.symm]
    nlinarith [mul_le_mul_of_nonneg_left hτ.le hV₀, mul_nonneg hm₀ hV₀,
      mul_le_mul_of_nonneg_left hV₁ hm₀]
  · have hpos : 0 < 2 * D.straight s.1 - 1 :=
      not_le.1 fun hn ↦ hw.ne' (smoothTransition.zero_of_nonpos hn)
    have hV : smoothTransition (2 * D.straight s.1) = 1 :=
      smoothTransition.one_of_one_le (by linarith)
    have hm : (D.stage s.1).mix = 1 := by simp [stage, stageAt, stageMix, hV]
    rw [ZigStage.height, hm, zigMix, sub_self, zero_mul, zero_add, one_mul,
      show (D.stage s.1).factor = (1 + D.blend s.1) / 4 from rfl] at hh
    rw [hm, hV]
    set v := D.blend s.1 with hvdef
    have hv : 0 ≤ v ∧ v ≤ 1 := ⟨hv₀, hv₁⟩
    have hc := (D.stage s.1).isParams.centre.2
    set c := (D.stage s.1).centre
    have hu : |τ ^ 3 - 3 * c * τ| < (4 * (5 - 2 * v)) / (1 + v) := by
      rw [abs_mul, abs_of_pos (show 0 < (1 + v) / 4 by linarith)] at hh
      rw [lt_div_iff₀ (by linarith)]
      linarith
    have hu' : |τ ^ 3 - 3 * c * τ| < 20 / (1 + v) :=
      hu.trans_le (div_le_div_of_nonneg_right (by linarith) (by linarith))
    rcases le_total v (1 / 2) with hv' | hv'
    · have hτ := abs_lt_of_abs_cubic_lt hc hu' (by norm_num)
        (r := 7 / 2)
        (le_trans (div_le_self (by norm_num) (by linarith)) (by norm_num))
      nlinarith
    · have hτ := abs_lt_of_abs_cubic_lt hc hu' le_rfl (by
        rw [div_le_iff₀ (by linarith)]; nlinarith)
      nlinarith

/-- **In the moving intervals the stages are always placed.** -/
theorem isPlaced_intervals : (D.curve D.intervals).IsPlaced where
  avoid τ s _ hbox i j hj := by
    have hX := D.abs_path_castSucc_lt hbox i
    have hv₀ := smoothTransition.nonneg (2 * D.straight s.1 - 1)
    have hv₁ := smoothTransition.le_one (2 * D.straight s.1 - 1)
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hX
    have hw := BirthPath.three_le_wall i
    have hj' : (j : ℕ) ≤ 1 := by
      have h₃ := j.isLt
      have h₄ := cellLengths_eq i.castSucc
      omega
    change _ ≤ D.path (τ, s.1) i.castSucc at hj
    change _ < D.path (τ, s.1) i.castSucc
    rw [(D.intervals_ends _ _ s).2]
    rw [(D.intervals_ends _ _ s).1] at hj
    have hv : D.blend s.1 = smoothTransition (2 * D.straight s.1 - 1) := rfl
    simp only [timeFactor, if_neg (Fin.castSucc_lt_last i).ne, mul_one] at hj ⊢
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj' with e | e <;> rw [e] at hj ⊢ <;>
      norm_num at hj ⊢ <;> nlinarith
  transverse τ s _ _ j hj hj' e := by
    rw [velocity_last_eq_zero_iff] at e
    have hh := D.abs_height_lt_three e
    rw [← D.abs_path_last_sub, offset_eq] at hh
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hh
    change _ ≤ D.path (τ, s.1) (Fin.last k) at hj
    change D.path (τ, s.1) (Fin.last k) ≤ _ at hj'
    rw [(D.intervals_ends _ _ s).1] at hj
    rw [(D.intervals_ends _ _ s).2] at hj'
    simp only [timeFactor, if_pos, BirthPath.wall_last] at hj hj'
    have hy : (j : ℕ) ≤ 1 := by
      have h₃ := j.isLt
      have h₄ := cellLengths_eq (Fin.last k)
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hy with e' | e' <;> rw [e'] at hj hj' <;>
      norm_num at hj hj' <;> linarith

end StageData

end TangleGeneral.DimensionOne
