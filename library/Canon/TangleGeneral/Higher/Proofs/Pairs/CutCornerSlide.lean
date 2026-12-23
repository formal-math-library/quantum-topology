import Canon.TangleGeneral.Higher.Proofs.Pairs.CutBowl
import Canon.TangleGeneral.Higher.Proofs.Pairs.FlatCorner

/-!
# From the corner of a birth to the cap with a middle cut

On the corner the standard cubic has one critical point, a minimum.  First it is joined to a
parabola over fixed intervals, then the intervals move to those of the cell with the middle cut.
All the while the member is placed on the faces of the corner and its only critical point over
them is a minimum.

## Main definitions

* `TangleGeneral.Higher.cupProfile`: the profiles of the minimum.
* `TangleGeneral.Higher.cutMotion j`: the moving intervals.
* `TangleGeneral.Higher.Member.cutDeformation`: the moving member over a plane.

## Main results

* `TangleGeneral.Higher.cutMotion_start`, `cutMotion_finish`: the intervals at the two ends.
* `TangleGeneral.Higher.Member.isPlaced_cutDeformation`: **the member is placed on the corner.**
* `TangleGeneral.Higher.Member.cutDeformation_mem`: **it is in the step of index zero.**
-/

open CategoryTheory Simplicial Opposite Set Function Canon.Bordism HigherBord HigherTangle
open HigherCat hiding cellIndex
open CobordismGeneral (CriticalData criticalData)
open CobordismGeneral.Generation (cubePairIndex cubeFaces prefixGrid)
open CobordismGeneral.Values (prefixGrid_of_eq prefixGrid_of_lt)
open CobordismLow.Local (pairCorner)
open CobordismLow.Sites (pairGrid pairProfile)
open TangleGeneral.Continuous
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Values (labelledFace)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

/-! ### The profiles -/

/-- The profile between the standard cubic and the parabola. -/
def cupProfile (u x : ℝ) : ℝ := (1 - u) * pairProfile 0 x + u * (4 * x ^ 2)

/-- Its derivative. -/
def cupSlope (u x : ℝ) : ℝ := (1 - u) * (3 / 2 * (x ^ 2 - 1)) + 8 * u * x

/-- Its second derivative. -/
def cupBend (u x : ℝ) : ℝ := (1 - u) * (3 * x) + 8 * u

/-- The derivative of the profile. -/
theorem hasDerivAt_cupProfile (u x : ℝ) : HasDerivAt (cupProfile u) (cupSlope u x) x :=
  (((CobordismLow.Sites.hasDerivAt_pairProfile 0 x).const_mul (1 - u)).add
    ((((hasDerivAt_pow 2 x).const_mul 4)).const_mul u)).congr_deriv (by
      norm_num [cupSlope]; ring_nf)

/-- The second derivative of the profile. -/
theorem hasDerivAt_cupSlope (u x : ℝ) : HasDerivAt (cupSlope u) (cupBend u x) x :=
  (((((hasDerivAt_pow 2 x).sub_const 1).const_mul (3 / 2 : ℝ)).const_mul (1 - u)).add
    ((hasDerivAt_id x).const_mul (8 * u))).congr_deriv (by norm_num [cupBend]; ring_nf; simp)

variable {u w x : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) (h : w = 0 ∨ u = 1)

include hu in
/-- Right of minus two it is at least minus one. -/
theorem neg_one_le_cupProfile (hx : -2 ≤ x) : -1 ≤ cupProfile u x := by
  have h₁ : -1 ≤ pairProfile 0 x := by
    rw [pairProfile]
    nlinarith [mul_nonneg (sq_nonneg (x - 1)) (by linarith : (0 : ℝ) ≤ x + 2)]
  rw [cupProfile]
  nlinarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 hu.2), mul_nonneg hu.1 (sq_nonneg x), hu.1]

include hu in
/-- **Right of minus one a critical point is a minimum with value in `[-1, 0]`.** -/
theorem cupProfile_of_critical (hx : u = 1 ∨ -1 < x) (hd : cupSlope u x = 0) :
    (-1 ≤ cupProfile u x ∧ cupProfile u x ≤ 0) ∧ 0 < cupBend u x := by
  rcases hu.2.eq_or_lt with rfl | hu₁
  · obtain rfl : x = 0 := by simpa [cupSlope] using hd
    norm_num [cupProfile, cupBend, pairProfile]
  replace hx := hx.resolve_left hu₁.ne
  rw [cupSlope] at hd
  have hv : 0 < 1 - u := sub_pos.2 hu₁
  have h₀ : 0 < x := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hu.1 hc,
      mul_pos hv (show (0 : ℝ) < 1 - x ^ 2 by nlinarith)]
  have h₁ : x ≤ 1 := by
    by_contra hc
    rw [not_le] at hc
    nlinarith [mul_nonneg hu.1 h₀.le, mul_pos hv (show (0 : ℝ) < x ^ 2 - 1 by nlinarith)]
  have e : cupProfile u x = (1 - u) * (-(x ^ 3 + 3 * x) / 4) := by
    rw [cupProfile, pairProfile]
    linear_combination (x / 2) * hd
  have h₃ : x ^ 3 ≤ 1 := pow_le_one₀ h₀.le h₁
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [e]
    nlinarith [mul_le_mul_of_nonneg_left (show -1 ≤ -(x ^ 3 + 3 * x) / 4 by linarith) hv.le, hu.1]
  · rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos hv.le (by nlinarith [pow_pos h₀ 3])
  · rw [cupBend]
    nlinarith [mul_pos hv h₀, hu.1]

include hu hw h in
/-- Over the moving left cut it is above the window of the time. -/
theorem lt_cupProfile_left (h₁ : (1 - w) * (-5 / 8) + w * (-3) ≤ x)
    (h₂ : x ≤ (1 - w) * (-3 / 8) + w * (-1)) :
    (1 - w) * (1 / 8) + w * 3 < cupProfile u x := by
  rcases h with rfl | rfl
  · norm_num at h₁ h₂ ⊢
    have := (CobordismLow.Sites.pairProfile_cut_left (by linarith) (by linarith) :
      1 / 8 < pairProfile 0 x ∧ _).1
    rw [cupProfile]
    rcases hu.1.eq_or_lt with e | e
    · subst e; norm_num; linarith
    · nlinarith [mul_le_mul_of_nonneg_left this.le (sub_nonneg.2 hu.2),
        mul_lt_mul_of_pos_left (show (1 / 8 : ℝ) < 4 * x ^ 2 by nlinarith) e]
  · simp only [cupProfile, sub_self, zero_mul, zero_add, one_mul]
    nlinarith [mul_self_le_mul_self (show (0 : ℝ) ≤ 3 / 8 + 5 / 8 * w by linarith [hw.1])
      (show 3 / 8 + 5 / 8 * w ≤ -x by linarith), sq_nonneg (w - 8 / 25), hw.1, hw.2]

include hu hw h in
/-- Over the moving right cut it is above the window of the time. -/
theorem lt_cupProfile_right (h₁ : (1 - w) * 3 + w * 1 ≤ x) :
    (1 - w) * (1 / 8) + w * 3 < cupProfile u x := by
  rcases h with rfl | rfl
  · norm_num at h₁ ⊢
    have := CobordismLow.Sites.pairProfile_right le_rfl (show 3 ≤ x by linarith)
    rw [cupProfile]
    nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 hu.2),
      mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ 4 * x ^ 2 by nlinarith) hu.1]
  · simp only [cupProfile, sub_self, zero_mul, zero_add, one_mul]
    nlinarith [hw.1, hw.2]

include hu hw h in
/-- Over the middle cut it is below the upper interval of the time. -/
theorem cupProfile_middle_lt (h₁ : -(1 / 32) ≤ x) (h₂ : x ≤ -(1 / 64)) :
    cupProfile u x < (1 - w) * (1 / 16) + w * 1 := by
  have hp := (CobordismLow.Sites.pairProfile_cut_right (by linarith) (by linarith) :
    _ ∧ pairProfile 0 x < 1 / 16).2
  have hq : 4 * x ^ 2 < 1 / 16 := by nlinarith
  have hlt : cupProfile u x < 1 / 16 := by
    rw [cupProfile]
    rcases hu.1.eq_or_lt with e | e
    · subst e; norm_num; linarith
    · nlinarith [mul_le_mul_of_nonneg_left hp.le (sub_nonneg.2 hu.2),
        mul_lt_mul_of_pos_left hq e]
  linarith [hw.1]

/-! ### The moving intervals -/

/-- The cuts of space of the configuration of a pair. -/
def pairLo (y : ℕ) : ℝ :=
  match y with
  | 0 => -4
  | 1 => -5 / 8
  | 2 => -1 / 32
  | _ + 3 => 3

/-- Their upper ends. -/
def pairHi (y : ℕ) : ℝ :=
  match y with
  | 0 => -3
  | 1 => -3 / 8
  | 2 => -1 / 64
  | _ + 3 => 4

variable {j : ℕ}

/-- The weight of the second stage. -/
def motionWeight (s : ExtSimplex 1) : ℝ :=
  Real.smoothTransition (ExtSimplex.affine ![-1, 1] s)

/-- The weight of the first stage. -/
def bendWeight (σ : Fin 2 → ℝ) : ℝ :=
  Real.smoothTransition (2 * σ 1)

/-- The first stage is over before the second begins. -/
theorem motionWeight_eq_zero_or_bendWeight_eq_one (s : ExtSimplex 1) :
    motionWeight s = 0 ∨ bendWeight s.1 = 1 := by
  have hs : s.1 0 + s.1 1 = 1 := (Fin.sum_univ_two _).symm.trans s.2
  rcases le_total (s.1 1) (1 / 2) with h | h
  · refine Or.inl (Real.smoothTransition.zero_of_nonpos ?_)
    simp [ExtSimplex.affine, Fin.sum_univ_two]
    linarith
  · exact Or.inr (Real.smoothTransition.one_of_one_le (by linarith))

/-- The weights are between zero and one. -/
theorem weights_mem (s : ExtSimplex 1) :
    bendWeight s.1 ∈ Icc (0 : ℝ) 1 ∧ motionWeight s ∈ Icc (0 : ℝ) 1 :=
  ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩

/-- **The intervals move from those of the configuration to those with the middle cut.** -/
def cutMotion (j : ℕ) (i : Fin (j + 2)) : IntSimplex (cubePairIndex j i).len 1 :=
  IntSimplex.conv ![-1, 1]
    (Generation.gridIntervals (prefixGrid (pairGrid PUnit.{1}) j) 1 i) (cutIntervals j 1 i)

/-- The moving intervals along the axis. -/
theorem cutMotion_axis {i : Fin (j + 2)} (hi : (i : ℕ) = j)
    (x : Fin ((cubePairIndex j i).len + 1)) (hx : (x : ℕ) ≤ 3) (s : ExtSimplex 1) :
    (cutMotion j i).a x s = (1 - motionWeight s) * pairLo x + motionWeight s * cutLo x ∧
      (cutMotion j i).b x s = (1 - motionWeight s) * pairHi x + motionWeight s * cutHi x := by
  have e := prefixGrid_of_eq (pairGrid PUnit.{1}) j i 0 (by simpa using hi) x PUnit.unit
    ⟨x, Nat.lt_succ_of_le hx⟩ rfl
  have h₀ : ∀ y : Fin 4, (pairGrid PUnit.{1}).lo 0 y PUnit.unit = pairLo y ∧
      (pairGrid PUnit.{1}).hi 0 y PUnit.unit = pairHi y := fun y ↦ by
    change (![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ) y = _ ∧
      (![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ) y = _
    fin_cases y <;> simp [pairLo, pairHi]
  refine ⟨?_, ?_⟩
  · show (1 - motionWeight s) * (prefixGrid (pairGrid PUnit.{1}) j).lo i x PUnit.unit +
      motionWeight s * (if (i : ℕ) = j then cutLo x else _) = _
    rw [e.1, if_pos hi]
    exact congrArg (fun t ↦ (1 - motionWeight s) * t + motionWeight s * cutLo x) (h₀ _).1
  · show (1 - motionWeight s) * (prefixGrid (pairGrid PUnit.{1}) j).hi i x PUnit.unit +
      motionWeight s * (if (i : ℕ) = j then cutHi x else _) = _
    rw [e.2, if_pos hi]
    exact congrArg (fun t ↦ (1 - motionWeight s) * t + motionWeight s * cutHi x) (h₀ _).2

/-- The moving intervals of the time, below its top. -/
theorem cutMotion_time {i : Fin (j + 2)} (hi : (i : ℕ) = j + 1)
    (x : Fin ((cubePairIndex j i).len + 1)) (s : ExtSimplex 1) :
    ((x : ℕ) = 0 → (cutMotion j i).a x s = -3 ∧
        (cutMotion j i).b x s = (1 - motionWeight s) * -2 + motionWeight s * -1) ∧
      ((x : ℕ) = 1 → (cutMotion j i).a x s = (1 - motionWeight s) * (1 / 16) + motionWeight s * 1 ∧
        (cutMotion j i).b x s = (1 - motionWeight s) * (1 / 8) + motionWeight s * 3) := by
  have hne : ¬ (i : ℕ) = j := by omega
  have e : ∀ y : Fin 3, (y : ℕ) = x →
      (cutMotion j i).a x s = (1 - motionWeight s) * (![-3, 1 / 16, 2] : Fin 3 → ℝ) y +
          motionWeight s * (4 * (x : ℕ) - 3) ∧
        (cutMotion j i).b x s = (1 - motionWeight s) * (![-2, 1 / 8, 3] : Fin 3 → ℝ) y +
          motionWeight s * (4 * (x : ℕ) - 1) := fun y hy ↦ by
    have e := prefixGrid_of_eq (pairGrid PUnit.{1}) j i 1 (by simpa using hi) x PUnit.unit y hy
    constructor
    · show (1 - motionWeight s) * (prefixGrid (pairGrid PUnit.{1}) j).lo i x PUnit.unit +
        motionWeight s * (if (i : ℕ) = j then _ else 4 * ((x : ℕ) : ℝ) - 3) = _
      rw [e.1, if_neg hne]
      rfl
    · show (1 - motionWeight s) * (prefixGrid (pairGrid PUnit.{1}) j).hi i x PUnit.unit +
        motionWeight s * (if (i : ℕ) = j then _ else 4 * ((x : ℕ) : ℝ) - 1) = _
      rw [e.2, if_neg hne]
      rfl
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [(e 0 hx.symm).1, (e 0 hx.symm).2, hx]
    norm_num
    ring
  · rw [(e 1 hx.symm).1, (e 1 hx.symm).2, hx]
    norm_num

/-- The moving intervals of the cube. -/
theorem cutMotion_side {i : Fin (j + 2)} (hi : (i : ℕ) < j)
    (x : Fin ((cubePairIndex j i).len + 1)) (hx : (x : ℕ) ≤ 1) (s : ExtSimplex 1) :
    (cutMotion j i).b x s ≤ -(8 - 7 * motionWeight s) ∨
      8 - 7 * motionWeight s ≤ (cutMotion j i).a x s := by
  have e := prefixGrid_of_lt (pairGrid PUnit.{1}) j i hi x PUnit.unit
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hx with h₀ | h₁
  · refine Or.inl (le_of_eq ?_)
    show (1 - motionWeight s) * (prefixGrid (pairGrid PUnit.{1}) j).hi i x PUnit.unit +
      motionWeight s * (if (i : ℕ) = j then _ else 4 * ((x : ℕ) : ℝ) - 1) = _
    rw [e.2, if_neg hi.ne, h₀]
    norm_num
    ring
  · refine Or.inr (le_of_eq ?_)
    show _ = (1 - motionWeight s) * (prefixGrid (pairGrid PUnit.{1}) j).lo i x PUnit.unit +
      motionWeight s * (if (i : ℕ) = j then _ else 4 * ((x : ℕ) : ℝ) - 3)
    rw [e.1, if_neg hi.ne, h₁]
    norm_num
    ring

/-- At the start are the intervals of the configuration of a pair. -/
theorem cutMotion_start {K : Fin (j + 2) → SimplexCategory} (g : K ⟶ cubePairIndex j)
    (i : Fin (j + 2)) :
    (((cutMotion j i).reindex (g i).toOrderHom).spatial fun _ : Fin 1 ↦ (0 : Fin 2)) =
      Generation.pairIntervals g 0 i := by
  refine IntSimplex.ext (funext fun y ↦ funext fun s ↦ ?_) (funext fun y ↦ funext fun s ↦ ?_)
  · refine (congrArg ((cutMotion j i).a ((g i).toOrderHom y))
      (Values.map_const_eq_vertex (0 : Fin 2) s)).trans ?_
    simp [cutMotion, IntSimplex.conv, ExtSimplex.affine, ExtSimplex.vertex,
      Real.smoothTransition.zero_of_nonpos]
    rfl
  · refine (congrArg ((cutMotion j i).b ((g i).toOrderHom y))
      (Values.map_const_eq_vertex (0 : Fin 2) s)).trans ?_
    simp [cutMotion, IntSimplex.conv, ExtSimplex.affine, ExtSimplex.vertex,
      Real.smoothTransition.zero_of_nonpos]
    rfl

/-- At the end are those with the middle cut. -/
theorem cutMotion_finish {K : Fin (j + 2) → SimplexCategory} (g : K ⟶ cubePairIndex j)
    (i : Fin (j + 2)) :
    (((cutMotion j i).reindex (g i).toOrderHom).spatial fun _ : Fin 1 ↦ (1 : Fin 2)) =
      (cutIntervals j 0 i).reindex (g i).toOrderHom := by
  refine IntSimplex.ext (funext fun y ↦ funext fun s ↦ ?_) (funext fun y ↦ funext fun s ↦ ?_)
  · refine (congrArg ((cutMotion j i).a ((g i).toOrderHom y))
      (Values.map_const_eq_vertex (1 : Fin 2) s)).trans ?_
    simp [cutMotion, IntSimplex.conv, ExtSimplex.affine, ExtSimplex.vertex,
      Real.smoothTransition.one_of_one_le, cutIntervals, IntSimplex.reindex]
  · refine (congrArg ((cutMotion j i).b ((g i).toOrderHom y))
      (Values.map_const_eq_vertex (1 : Fin 2) s)).trans ?_
    simp [cutMotion, IntSimplex.conv, ExtSimplex.affine, ExtSimplex.vertex,
      Real.smoothTransition.one_of_one_le, cutIntervals, IntSimplex.reindex]

/-! ### The moving member -/

variable {k n : ℕ}

/-- The factor of the squares off the axis. -/
def offWeight (n : ℕ) (u : ℝ) {k : ℕ} (r : Fin (k + (n + 1))) : ℝ :=
  if r = Fin.last (k + n) then 0 else (1 - u) * (3 * ((n : ℝ) + 2)) + u * 4

/-- The height over a plane at a stage, at horizontal coordinates. -/
def cupHeight (q : (Fin (k + (n + 1)) → ℝ) × ℝ) : ℝ :=
  cupProfile q.2 (q.1 (Fin.last (k + n))) + ∑ r, offWeight n q.2 r * q.1 r ^ 2

/-- It is smooth. -/
theorem contDiff_cupHeight : ContDiff ℝ ∞ (cupHeight (k := k) (n := n)) := by
  have h : ∀ r : Fin (k + (n + 1)),
      ContDiff ℝ ∞ fun q : (Fin (k + (n + 1)) → ℝ) × ℝ ↦ q.1 r :=
    fun r ↦ (contDiff_apply ℝ ℝ r).comp contDiff_fst
  refine ContDiff.add ?_ (ContDiff.sum fun r _ ↦ ContDiff.mul ?_ ((h r).pow 2))
  · unfold cupProfile pairProfile
    have := h (Fin.last (k + n))
    fun_prop
  · unfold offWeight
    split_ifs <;> fun_prop

/-- In the beginning it is the height of the birth of index zero. -/
theorem cupHeight_zero {l : ℕ} (X : Fin (k + (n + 1)) → ℝ) (σ : Fin (l + 1) → ℝ) :
    cupHeight (X, (0 : ℝ)) =
      flatHeight (0 : Fin (n + 2)) (pairAxisProfile true fun _ ↦ 0) (X, σ) := by
  rw [cupHeight, flatHeight]
  refine congrArg₂ (· + ·)
    (by simp [cupProfile, pairAxisProfile, TangleGeneral.Generation.chirality])
    (Finset.sum_congr rfl fun r _ ↦ congrArg (· * _) ?_)
  unfold offWeight flatWeight restSign
  have hne : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := fun e ↦ by simp [Fin.ext_iff] at e
  by_cases hr : r = Fin.last (k + n)
  · rw [if_pos hr, if_pos (hr ▸ isRow_last (0 : Fin (n + 2))), if_pos hr]
  · rw [if_neg hr, if_neg, if_neg hne]
    · ring
    · rintro ⟨-, h₂⟩
      have := r.isLt
      exact hr (Fin.ext (by simp at h₂ ⊢; omega))

/-- In the end it is the height of the bowl. -/
theorem cupHeight_one (X : Fin (k + (n + 1)) → ℝ) :
    cupHeight (X, (1 : ℝ)) = 4 * ∑ r, X r ^ 2 := by
  rw [cupHeight, Finset.mul_sum]
  have e : ∀ r : Fin (k + (n + 1)), 4 * X r ^ 2 =
      (if r = Fin.last (k + n) then 4 * X r ^ 2 else 0) + offWeight n 1 r * X r ^ 2 := fun r ↦ by
    unfold offWeight
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun r _ ↦ e r, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [cupProfile]

namespace Member

variable (M : Member k (n + 1) 0)

/-- **The moving member over the plane and the turn of a member at one parameter.** -/
def cutDeformation : Member k (n + 1) 1 where
  dir _ := M.dir (Pi.single 0 1)
  along _ := M.along (Pi.single 0 1)
  height q := cupHeight (M.dir (Pi.single 0 1) q.1, bendWeight q.2)
  turn q := M.turn (⟨Pi.single 0 1, by simp⟩, q.2)
  smooth_dir := contDiff_const
  continuous_along := continuous_const
  along_dir _ v := M.along_dir ⟨Pi.single 0 1, by simp⟩ v
  smooth_height := contDiff_cupHeight.comp
    (((M.dir (Pi.single 0 1)).contDiff.comp contDiff_fst).prodMk
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.mul ((contDiff_apply ℝ ℝ 1).comp contDiff_snd))))
  continuous_turn := M.continuous_turn.comp (continuous_const.prodMk continuous_snd)
  injective_turn _ := M.injective_turn _
  turn_zero _ := M.turn_zero _
  turn_one _ := M.turn_one _

variable {M}

/-- The slope of the moving member. -/
theorem slope_cutDeformation (τ : Fin (n + 2) → ℝ) (σ : Fin 2 → ℝ) :
    (M.cutDeformation).slope (τ, σ) =
      cupSlope (bendWeight σ) (M.dir (Pi.single 0 1) τ (Fin.last (k + n))) •
          (ContinuousLinearMap.proj (Fin.last (k + n))).comp (M.dir (Pi.single 0 1)) +
        ∑ r, (offWeight n (bendWeight σ) r * (2 * M.dir (Pi.single 0 1) τ r)) •
          (ContinuousLinearMap.proj r).comp (M.dir (Pi.single 0 1)) := by
  let P : Fin (k + (n + 1)) → (Fin (n + 2) → ℝ) →L[ℝ] ℝ := fun r ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) r).comp
      (M.dir (Pi.single 0 1))
  have h₁ : HasFDerivAt (fun τ ↦ M.cutDeformation.height (τ, σ))
      (M.cutDeformation.slope (τ, σ)) τ :=
    HasFDerivAt.comp (g := M.cutDeformation.height) τ
      (M.cutDeformation.smooth_height.differentiable (by simp) (τ, σ)).hasFDerivAt
      ((hasFDerivAt_id τ).prodMk (hasFDerivAt_const σ τ))
  refine h₁.unique ?_
  exact ((hasDerivAt_cupProfile (bendWeight σ) _).comp_hasFDerivAt τ
      (P (Fin.last (k + n))).hasFDerivAt).add
    (HasFDerivAt.fun_sum (u := Finset.univ) fun r _ ↦
      ((((P r).hasFDerivAt (x := τ)).pow 2).const_mul (offWeight n (bendWeight σ) r)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [P]; ring))

/-- Off the axis the factor is at least four. -/
theorem four_le_offWeight {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {r : Fin (k + (n + 1))}
    (hr : r ≠ Fin.last (k + n)) : 4 ≤ offWeight n u r := by
  rw [offWeight, if_neg hr]
  nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (show (0 : ℝ) ≤ 3 * ((n : ℝ) + 2) - 4 by
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])]

/-- The squares off the axis are added. -/
theorem offWeight_mul_sq_nonneg {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (r : Fin (k + (n + 1)))
    (y : ℝ) : 0 ≤ offWeight n u r * y ^ 2 := by
  rcases eq_or_ne r (Fin.last (k + n)) with rfl | hr
  · simp [offWeight]
  · exact mul_nonneg (by linarith [four_le_offWeight hu hr]) (sq_nonneg _)

/-- The slope in a direction. -/
theorem slope_cutDeformation_apply (τ v : Fin (n + 2) → ℝ) (σ : Fin 2 → ℝ) :
    (M.cutDeformation).slope (τ, σ) v =
      cupSlope (bendWeight σ) (M.dir (Pi.single 0 1) τ (Fin.last (k + n))) *
          M.dir (Pi.single 0 1) v (Fin.last (k + n)) +
        ∑ r, offWeight n (bendWeight σ) r * (2 * M.dir (Pi.single 0 1) τ r) *
          M.dir (Pi.single 0 1) v r := by
  rw [slope_cutDeformation]
  simp

variable (hax : HasRowAxes (0 : Fin (n + 2)) (M.dir (Pi.single 0 1)))
include hax

/-- **At the axis vector and across it the slopes are those of the profile and the squares.** -/
theorem exists_slopes_cutDeformation (τ : Fin (n + 2) → ℝ) (σ : Fin 2 → ℝ) :
    ∃ e v : Fin (n + 2) → ℝ, M.dir (Pi.single 0 1) e (Fin.last (k + n)) = 1 ∧
      M.dir (Pi.single 0 1) v (Fin.last (k + n)) = 0 ∧
      (M.cutDeformation).slope (τ, σ) e =
        cupSlope (bendWeight σ) (M.dir (Pi.single 0 1) τ (Fin.last (k + n))) ∧
      (M.cutDeformation).slope (τ, σ) v =
        2 * ∑ r, offWeight n (bendWeight σ) r * M.dir (Pi.single 0 1) τ r ^ 2 := by
  obtain ⟨e, he⟩ := hax _ (isRow_last 0)
  have hDe : ∀ r, M.dir (Pi.single 0 1) e r = if r = Fin.last (k + n) then 1 else 0 := fun r ↦ by
    rw [show M.dir (Pi.single 0 1) e = Pi.single (Fin.last (k + n)) 1 from he]
    exact Pi.single_apply _ _ _
  have hDv : ∀ r, M.dir (Pi.single 0 1) (τ - M.dir (Pi.single 0 1) τ (Fin.last (k + n)) • e) r =
      if r = Fin.last (k + n) then 0 else M.dir (Pi.single 0 1) τ r := fun r ↦ by
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, hDe]
    rcases eq_or_ne r (Fin.last (k + n)) with rfl | hr <;> simp [*]
  refine ⟨e, τ - M.dir (Pi.single 0 1) τ (Fin.last (k + n)) • e,
    (hDe _).trans (if_pos rfl), (hDv _).trans (if_pos rfl), ?_, ?_⟩
  · rw [slope_cutDeformation_apply, hDe, if_pos rfl, mul_one, Finset.sum_eq_zero, add_zero]
    intro r _
    rw [hDe]
    rcases eq_or_ne r (Fin.last (k + n)) with rfl | hr <;> simp [offWeight, *]
  · rw [slope_cutDeformation_apply, hDv, if_pos rfl, mul_zero, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hDv]
    rcases eq_or_ne r (Fin.last (k + n)) with rfl | hr
    · simp [offWeight]
    · rw [if_neg hr]
      ring

/-- **A critical point lies on the axis**, at a critical point of the profile. -/
theorem cupSlope_eq_zero_of_critical {τ : Fin (n + 2) → ℝ} {s : ExtSimplex 1}
    (h : (M.cutDeformation).slope (τ, s.1) = 0) :
    cupSlope (bendWeight s.1) (M.dir (Pi.single 0 1) τ (Fin.last (k + n))) = 0 ∧
      ∑ r, offWeight n (bendWeight s.1) r * M.dir (Pi.single 0 1) τ r ^ 2 = 0 := by
  obtain ⟨e, v, -, -, he, hv⟩ := exists_slopes_cutDeformation hax τ s.1
  have he' := DFunLike.congr_fun h e
  have hv' := DFunLike.congr_fun h v
  exact ⟨he.symm.trans he', by
    have : (2 : ℝ) * _ = 0 := hv.symm.trans hv'
    linarith⟩

variable {K : Fin (k + n + 2) → SimplexCategory} {g : K ⟶ cubePairIndex (k + n)}
  (hg : labelledFace g.op ∈ cubeFaces (k + n) pairCorner)
include hg

omit hax in
/-- In the boxes of the corner the axis is right of minus one until the second stage. -/
theorem axis_lt_of_box {s : ExtSimplex 1} {X : Fin (k + n + 2) → ℝ}
    (hbox : (X, s) ∈ boxFamily fun i ↦ (cutMotion (k + n) i).reindex (g i).toOrderHom) :
    (bendWeight s.1 = 1 ∨ -1 < X (Fin.last (k + n)).castSucc) ∧
      X (Fin.last (k + n + 1)) < (1 - motionWeight s) * (1 / 8) + motionWeight s * 3 := by
  obtain ⟨-, hw₀, hw₁⟩ := weights_mem s
  obtain ⟨hv₁, hv₃⟩ := (cut_values hg (Fin.last (k + n)).castSucc 0).2 rfl
  have ha : _ < X (Fin.last (k + n)).castSucc := (hbox (Fin.last (k + n)).castSucc).1
  change (cutMotion (k + n) _).a ((g _).toOrderHom 0) s < _ at ha
  rw [(cutMotion_axis rfl _ hv₃ s).1] at ha
  have ht : _ < _ := (hbox (Fin.last (k + n + 1))).2
  change _ < (cutMotion (k + n) _).b ((g _).toOrderHom (Fin.last _)) s at ht
  refine ⟨?_, ht.trans_le ?_⟩
  · rcases motionWeight_eq_zero_or_bendWeight_eq_one s with e | e
    · right
      rw [e] at ha
      rcases (show ((g (Fin.last (k + n)).castSucc).toOrderHom 0 : ℕ) = 1 ∨
        ((g (Fin.last (k + n)).castSucc).toOrderHom 0 : ℕ) = 2 ∨
        ((g (Fin.last (k + n)).castSucc).toOrderHom 0 : ℕ) = 3 by omega) with e | e | e <;>
        rw [e] at ha <;> norm_num [pairLo] at ha <;> linarith
    · exact Or.inl e
  · have hv := (cut_values hg (Fin.last (k + n + 1)) (Fin.last _)).1 (by simp)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hv with e | e
    · rw [((cutMotion_time rfl _ s).1 e).2]
      linarith
    · rw [((cutMotion_time rfl _ s).2 e).2]

/-- **The moving member is placed on the corner.** -/
theorem isPlaced_cutDeformation :
    (M.cutDeformation).sheet.IsPlaced
      fun i ↦ (cutMotion (k + n) i).reindex (g i).toOrderHom := by
  intro τ s hbox i x h h' z
  change ((M.cutDeformation).sheet.path (τ, s.1), s) ∈ _ at hbox
  change _ ≤ (M.cutDeformation).sheet.path (τ, s.1) i at h
  change (M.cutDeformation).sheet.path (τ, s.1) i ≤ _ at h'
  change (cutMotion (k + n) i).a ((g i).toOrderHom x) s ≤ _ at h
  change _ ≤ (cutMotion (k + n) i).b ((g i).toOrderHom x) s at h'
  obtain ⟨hu, hw₀, hw₁⟩ := weights_mem s
  have hor := motionWeight_eq_zero_or_bendWeight_eq_one s
  obtain ⟨hwin, htop⟩ := axis_lt_of_box hg hbox
  let D := M.dir (Pi.single 0 1)
  let R := ∑ r, offWeight n (bendWeight s.1) r * D τ r ^ 2
  have hax' : (M.cutDeformation).sheet.path (τ, s.1) (Fin.last (k + n)).castSucc =
      D τ (Fin.last (k + n)) := sheet_path_castSucc _ _ _
  have hh : (M.cutDeformation).sheet.path (τ, s.1) (Fin.last (k + n + 1)) =
      cupProfile (bendWeight s.1) (D τ (Fin.last (k + n))) + R := sheet_path_last _ _
  have hR : 0 ≤ R := Finset.sum_nonneg fun r _ ↦ offWeight_mul_sq_nonneg hu r _
  rw [hax'] at hwin
  rw [hh] at htop
  have hlast : ∀ v, fderiv ℝ (M.cutDeformation).sheet.path (τ, s.1) (v, 0)
      (Fin.last (k + (n + 1))) = (M.cutDeformation).slope (τ, s.1) v := fun v ↦
    (congrFun (DFunLike.congr_fun ((M.cutDeformation).fderiv_point_inl (τ, s.1)) v) _).trans
      (by simp [horizontalIncl, lastUnit])
  have hhor : ∀ v (c : Fin (k + (n + 1))),
      fderiv ℝ (M.cutDeformation).sheet.path (τ, s.1) (v, 0) c.castSucc = D v c := fun v c ↦
    (congrFun (DFunLike.congr_fun ((M.cutDeformation).fderiv_point_inl (τ, s.1)) v) _).trans
      (by simp [horizontalIncl, lastUnit, D, cutDeformation, Fin.castSucc_ne_last])
  induction i using Fin.lastCases with
  | last =>
    have hne : (M.cutDeformation).slope (τ, s.1) ≠ 0 := fun e ↦ by
      obtain ⟨h₀, hR₀⟩ := cupSlope_eq_zero_of_critical hax e
      obtain ⟨⟨hlo, hhi⟩, -⟩ := cupProfile_of_critical hu hwin h₀
      change _ ≤ (M.cutDeformation).sheet.path (τ, s.1) (Fin.last (k + n + 1)) at h
      change (M.cutDeformation).sheet.path (τ, s.1) (Fin.last (k + n + 1)) ≤ _ at h'
      rw [hh, show R = 0 from hR₀, add_zero] at h h'
      have hv := (cut_values hg (Fin.last (k + n + 1)) x).1 (by simp)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hv with e₀ | e₁
      · erw [((cutMotion_time rfl _ s).1 e₀).2] at h'
        rcases hor with e | e
        · rw [e] at h'
          linarith
        · have h₁ : cupProfile (bendWeight s.1) (D τ (Fin.last (k + n))) = 0 := by
            rw [e] at h₀ ⊢
            have : D τ (Fin.last (k + n)) = 0 := by simpa [cupSlope] using h₀
            simp [cupProfile, this]
          rw [h₁] at h'
          linarith
      · erw [((cutMotion_time rfl _ s).2 e₁).1] at h
        linarith
    obtain ⟨v, hv⟩ : ∃ v, (M.cutDeformation).slope (τ, s.1) v ≠ 0 := by
      by_contra hc
      exact hne (ContinuousLinearMap.ext fun v => by simpa using not_exists.1 hc v)
    have hc : ∀ c : ℝ, (M.cutDeformation).slope (τ, s.1) (c • v) =
        c * (M.cutDeformation).slope (τ, s.1) v := fun c => by simp
    refine ⟨(z ⟨_, le_rfl⟩ / (M.cutDeformation).slope (τ, s.1) v) • v, funext fun ⟨r, hr⟩ ↦ ?_⟩
    obtain rfl : r = Fin.last (k + (n + 1)) := Fin.last_le_iff.1 hr
    exact (hlast _).trans ((hc _).trans (div_mul_cancel₀ _ hv))
  | cast i =>
    rw [sheet_path_castSucc] at h h'
    change _ ≤ D τ i at h
    change D τ i ≤ _ at h'
    by_cases hi : (i : ℕ) = k + n
    swap
    · exfalso
      have hr : i ≠ Fin.last (k + n) := fun e ↦ hi (congrArg Fin.val e)
      have hlt : (i.castSucc : ℕ) < k + n := by
        have h₁ : (i : ℕ) < k + (n + 1) := i.isLt
        show (i : ℕ) < k + n
        omega
      have hsq : (8 - 7 * motionWeight s) ^ 2 ≤ D τ i ^ 2 := by
        rcases cutMotion_side hlt _ ((cut_values hg i.castSucc x).1 hi) s with e | e
        · have : 8 - 7 * motionWeight s ≤ -D τ i := by linarith [h'.trans e]
          nlinarith
        · have : 8 - 7 * motionWeight s ≤ D τ i := e.trans h
          nlinarith
      have hle : 4 * D τ i ^ 2 ≤ R :=
        (mul_le_mul_of_nonneg_right (four_le_offWeight hu hr) (sq_nonneg _)).trans
          (Finset.single_le_sum (fun r _ ↦ offWeight_mul_sq_nonneg hu r _) (Finset.mem_univ i))
      rcases hwin with e | e
      · have h₁ : 0 ≤ cupProfile (bendWeight s.1) (D τ (Fin.last (k + n))) := by
          rw [e]
          simp [cupProfile]
          positivity
        nlinarith
      · have h₁ := neg_one_le_cupProfile hu (show -2 ≤ D τ (Fin.last (k + n)) by linarith)
        rcases hor with e' | e'
        · rw [e'] at htop hsq
          linarith
        · have h₂ : 0 ≤ cupProfile (bendWeight s.1) (D τ (Fin.last (k + n))) := by
            rw [e']
            simp [cupProfile]
            positivity
          nlinarith
    obtain rfl : i = Fin.last (k + n) := Fin.ext hi
    obtain ⟨hv₁, hv₃⟩ := (cut_values hg (Fin.last (k + n)).castSucc x).2 hi
    erw [(cutMotion_axis rfl _ hv₃ s).1] at h
    erw [(cutMotion_axis rfl _ hv₃ s).2] at h'
    have h2 : ((g (Fin.last (k + n)).castSucc).toOrderHom x : ℕ) = 2 := by
      by_contra hne
      rcases (show ((g (Fin.last (k + n)).castSucc).toOrderHom x : ℕ) = 1 ∨
        ((g (Fin.last (k + n)).castSucc).toOrderHom x : ℕ) = 3 by omega) with e | e
      · erw [e] at h h'
        simp only [pairLo, pairHi, cutLo, cutHi] at h h'
        have := lt_cupProfile_left hu ⟨hw₀, hw₁⟩ hor h h'
        linarith
      · erw [e] at h h'
        norm_num [pairLo, pairHi, cutLo, cutHi] at h h'
        have := lt_cupProfile_right hu ⟨hw₀, hw₁⟩ hor (x := D τ (Fin.last (k + n))) (by linarith)
        linarith
    erw [h2] at h h'
    simp only [pairLo, pairHi, cutLo, cutHi] at h h'
    have hmid := cupProfile_middle_lt hu ⟨hw₀, hw₁⟩ hor
      (x := D τ (Fin.last (k + n))) (by linarith) (by linarith)
    have hb : _ < (M.cutDeformation).sheet.path (τ, s.1) (Fin.last (k + n + 1)) :=
      (hbox (Fin.last (k + n + 1))).1
    change (cutMotion (k + n) _).a ((g _).toOrderHom 0) s < _ at hb
    have h₁ : ((g (Fin.last (k + n + 1))).toOrderHom 0 : ℕ) = 1 :=
      cut_middle hg (i := (Fin.last (k + n)).castSucc) rfl (by simp) h2 0
    rw [((cutMotion_time rfl _ s).2 h₁).1, hh] at hb
    obtain ⟨e, v, hea, hva, he, hv⟩ := exists_slopes_cutDeformation hax τ s.1
    have hne : (M.cutDeformation).slope (τ, s.1) v ≠ 0 := by
      rw [hv]
      exact mul_ne_zero two_ne_zero (ne_of_gt (show (0 : ℝ) < R by linarith))
    let za : ℝ := z ⟨(Fin.last (k + n)).castSucc, le_rfl⟩
    let zt : ℝ := z ⟨Fin.last _, Fin.le_last _⟩
    let b : ℝ := (zt - za * (M.cutDeformation).slope (τ, s.1) e) /
      (M.cutDeformation).slope (τ, s.1) v
    have hc : (M.cutDeformation).slope (τ, s.1) (za • e + b • v) = zt := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      simp only [b, div_mul_cancel₀ _ hne]
      ring
    have hd : D (za • e + b • v) (Fin.last (k + n)) = za := by
      simp [D, hea, hva]
    refine ⟨za • e + b • v, funext fun ⟨r, hr⟩ ↦ ?_⟩
    induction r using Fin.lastCases with
    | last => exact (hlast _).trans hc
    | cast r =>
      obtain rfl : r = Fin.last (k + n) := Fin.ext (by
        have h₁ : k + n ≤ (r : ℕ) := Fin.le_def.1 hr
        have h₂ : (r : ℕ) < k + (n + 1) := r.isLt
        show (r : ℕ) = k + n
        omega)
      exact (hhor _ _).trans hd

/-- **With any mark the moving member is in the step of index zero.** -/
theorem cutDeformation_mem (v : Mark k (n + 1)) :
    (markedSub (filtrationCondition k (n + 1) 1) (baseMap 0 k (n + 2))).Mem
      (((constMark k (n + 2) v).app (op K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ)).app (op ⦋1⦌)
        ((M.cutDeformation).sheet.tangle (isPlaced_cutDeformation hax hg))) := by
  intro s e z hz f hf c hc hcrit
  refine (CriticalData.isInFiltration_succ _).2 (Or.inl ⟨0, le_rfl, ?_⟩)
  obtain ⟨τ₀, L, hx, hslope, -, hH⟩ := exists_criticalData_member (M.cutDeformation) s (by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨-, τ, hτ⟩ := (Sheet.mem_carrier_iff _).1 (mem_union_stableTuple.1 hq).2
    exact ⟨τ, (congrArg Prod.snd ((prependTimesEquiv k (n + 1 + 1)).symm_apply_apply q)).trans hτ⟩)
    hf hc hcrit (readLabels z.1.1.2 f)
  obtain ⟨h₀, -⟩ := cupSlope_eq_zero_of_critical hax hslope
  have hu := (weights_mem s).1
  have hwin : bendWeight s.1 = 1 ∨ -1 < M.dir (Pi.single 0 1) τ₀ (Fin.last (k + n)) := by
    have hU := (mem_union_stableTuple.1 ((isTangFamily_simplexMembers _).mem_union hz)).2
    obtain ⟨hbox, -⟩ := (Sheet.mem_carrier_iff _).1 hU
    obtain ⟨h₁, -⟩ := axis_lt_of_box hg hbox
    rw [coordVector, ContinuousLinearEquiv.symm_apply_apply] at hx
    change bendWeight s.1 = 1 ∨ -1 < e.2 (Fin.last (k + n)).castSucc at h₁
    rw [hx] at h₁
    rwa [show (M.cutDeformation).point (τ₀, s.1) (Fin.last (k + n)).castSucc =
      M.dir (Pi.single 0 1) τ₀ (Fin.last (k + n)) from sheet_path_castSucc _ (τ₀, s.1) _] at h₁
  obtain ⟨-, hbend⟩ := cupProfile_of_critical hu hwin h₀
  let P : Fin (k + (n + 1)) → (Fin (n + 2) → ℝ) →L[ℝ] ℝ := fun r ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) r).comp
      (M.dir (Pi.single 0 1))
  let a : Fin (k + (n + 1)) := Fin.last (k + n)
  let W := fun r ↦ offWeight n (bendWeight s.1) (r : Fin (k + (n + 1))) * 2
  have h₂ : HasFDerivAt (fderiv ℝ fun τ ↦ (M.cutDeformation).height (τ, s.1))
      ((cupBend (bendWeight s.1) (P a τ₀) • P a).smulRight (P a) +
        ∑ r, (W r • P r).smulRight (P r)) τ₀ := by
    have hd : (fderiv ℝ fun τ ↦ (M.cutDeformation).height (τ, s.1)) = fun τ ↦
        cupSlope (bendWeight s.1) (P a τ) • P a + ∑ r, (W r • P r) τ • P r :=
      funext fun τ ↦ (((M.cutDeformation).smooth_height.differentiable (by simp)
        _).hasFDerivAt.comp τ ((hasFDerivAt_id τ).prodMk (hasFDerivAt_const s.1 τ))).fderiv.trans
        ((slope_cutDeformation τ s.1).trans (ContinuousLinearMap.ext fun v ↦ by
          simp [P, W, a, mul_assoc]))
    rw [hd]
    exact (((hasDerivAt_cupSlope (bendWeight s.1) (P a τ₀)).comp_hasFDerivAt τ₀
      (P a).hasFDerivAt).smul_const (P a)).add (HasFDerivAt.fun_sum (u := Finset.univ) fun r _ ↦
        ((W r • P r).hasFDerivAt.smul_const (P r)))
  have hH' : ∀ u' v', (criticalData c (readLabels z.1.1.2 f)).hessian u' v' =
      cupBend (bendWeight s.1) (P a τ₀) * (P a (L u') * P a (L v')) +
        ∑ r, W r * (P r (L u') * P r (L v')) := fun u' v' ↦ by
    rw [hH, h₂.fderiv]
    simp [mul_assoc]
  refine ⟨Nat.zero_le _, 0, ⟨fun _ ↦ rfl, fun u' v' ↦ by simp, by simp,
    fun u' v' ↦ by simp [hH'], fun u' h ↦ absurd (by simp) h⟩, fun u' _ hu₀ ↦ ?_,
      linearIndependent_empty_type⟩
  rw [hH']
  have hne : M.dir (Pi.single 0 1) (L u') ≠ 0 := fun e ↦ hu₀ (L.map_eq_zero_iff.1
    (((M.cutDeformation).along_dir s (L u')).symm.trans
      ((congrArg ((M.cutDeformation).along s.1) e).trans (map_zero _))))
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hne
  have hW : ∀ r', r' ≠ a → 0 < W r' := fun r' hr' ↦
    mul_pos (by linarith [four_le_offWeight hu hr']) two_pos
  have hnn : ∀ r', 0 ≤ W r' * (P r' (L u') * P r' (L u')) := fun r' ↦ by
    rcases eq_or_ne r' a with rfl | hr'
    · simp [W, a, offWeight]
    · exact mul_nonneg (hW r' hr').le (mul_self_nonneg _)
  rcases eq_or_ne r a with rfl | hra
  · exact add_pos_of_pos_of_nonneg (mul_pos hbend (mul_self_pos.2 hr))
      (Finset.sum_nonneg fun r' _ ↦ hnn r')
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hbend.le (mul_self_nonneg _))
      (Finset.sum_pos' (fun r' _ ↦ hnn r')
        ⟨r, Finset.mem_univ r, mul_pos (hW r hra) (mul_self_pos.2 hr)⟩)

end Member

end TangleGeneral.Higher

end
