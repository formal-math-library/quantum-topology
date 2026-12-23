import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.Cut
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.Staged

/-!
# Every stage of straightening a small saddle is thin

In small intervals about the centre of a saddle let, at the stages before the last, the low
points over the narrow rows have their other coordinates in the gaps, and the folds in the window
their rows in the gaps of the rows.  In the last stage the saddle is the model over its plane and
the intervals and the centre move together to standard ones, so the same holds there when the
rows and the window are small against the gaps.  So at every progress the saddle is thin in the
moved intervals, and squeezed intervals are small in this sense.

## Main definitions

* `TangleGeneral.Higher.IsThinBox`: intervals with given sizes and gaps about a point.
* `TangleGeneral.Higher.IsStandardSide`: given intervals on the same sides of the origin.

## Main results

* `TangleGeneral.Higher.SaddleGraph.isThin_staged`: **every stage is thin.**
* `TangleGeneral.Higher.SaddleGraph.norm_lt_of_mem_box`: the points in the boxes before the last
  stage are over the ball of the lift.
* `TangleGeneral.Higher.isThinBox_squeezedTimes`: the squeezed intervals.
-/

open Set Function HigherBord
open scoped ContDiff

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- Blended bounds of a window are below the square of the blended gap. -/
theorem blend_window_le {θ X δ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hX : 0 ≤ X)
    (hδ : δ ≤ 3 * min 1 X ^ 2) :
    (1 - θ * θ) * δ + θ * θ * 3 ≤ 3 * ((1 - θ) * X + θ) ^ 2 := by
  obtain ⟨h₀, h₁⟩ := hθ
  have hm : 0 ≤ min 1 X := le_min zero_le_one hX
  have hX₂ : δ ≤ 3 * X ^ 2 :=
    hδ.trans (by nlinarith [pow_le_pow_left₀ hm (min_le_right 1 X) 2])
  have hX₁ : δ ≤ 3 * X :=
    hδ.trans (by nlinarith [min_le_left 1 X, min_le_right 1 X])
  nlinarith [mul_le_mul_of_nonneg_left hX₂ (sq_nonneg (1 - θ)),
    mul_le_mul_of_nonneg_left hX₁ (mul_nonneg (sub_nonneg.2 h₁) h₀)]

section Box

variable {d l : ℕ} {K : Fin (d + 1) → ℕ}

/-- **Intervals with given sizes and gaps about a point**: the outer ends of the last `j`
directions before the last are within `R`, those of the last within `δ`; the intervals of the
former are off by `X`, those of the directions before them by `G`. -/
structure IsThinBox (I : ∀ i, IntSimplex (K i) l) (j : ℕ) (c : Fin (d + 1) → ℝ)
    (s : ExtSimplex l) (R G X δ : ℝ) : Prop where
  /-- The point is in the box. -/
  mem : (c, s) ∈ boxFamily I
  /-- The rows are narrow. -/
  rows_le : ∀ r : Fin d, d ≤ (r : ℕ) + j →
    c r.castSucc - R ≤ (I r.castSucc).a 0 s ∧ (I r.castSucc).b (Fin.last _) s ≤ c r.castSucc + R
  /-- So is the window. -/
  last_le : c (Fin.last d) - δ ≤ (I (Fin.last d)).a 0 s ∧
    (I (Fin.last d)).b (Fin.last _) s ≤ c (Fin.last d) + δ
  /-- The intervals of the rows keep a gap. -/
  rows_clear : ∀ r : Fin d, d ≤ (r : ℕ) + j → ∀ a,
    (I r.castSucc).b a s ≤ c r.castSucc - X ∨ c r.castSucc + X ≤ (I r.castSucc).a a s
  /-- So do the other horizontal intervals. -/
  others_clear : ∀ r : Fin d, ¬ d ≤ (r : ℕ) + j → ∀ a,
    (I r.castSucc).b a s ≤ c r.castSucc - G ∨ c r.castSucc + G ≤ (I r.castSucc).a a s
  /-- The point is off those of the last coordinate. -/
  last_clear : ∀ a, (I (Fin.last d)).b a s < c (Fin.last d) ∨
    c (Fin.last d) < (I (Fin.last d)).a a s

/-- **Standard intervals on the same sides** of the origin as given ones of a point: with ends at
least one from it and within three. -/
structure IsStandardSide (I J : ∀ i, IntSimplex (K i) l) (c : Fin (d + 1) → ℝ)
    (s : ExtSimplex l) : Prop where
  /-- The outer ends are within three. -/
  le_three : ∀ i, -3 ≤ (J i).a 0 s ∧ (J i).b (Fin.last _) s ≤ 3
  /-- The intervals are on the same sides, at least one away. -/
  side : ∀ i a, ((I i).b a s < c i ∧ (J i).b a s ≤ -1) ∨ (c i < (I i).a a s ∧ 1 ≤ (J i).a a s)

/-- A small offset misses an interval moved to one on the same side. -/
theorem blend_notMem {θ G x c a b a' b' : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hG : 0 < G) (hab : a < b)
    (hoff : b ≤ c - G ∨ c + G ≤ a) (hside : (b < c ∧ b' ≤ -1) ∨ (c < a ∧ 1 ≤ a'))
    (hx : |x| < (1 - θ) * G + θ) :
    ¬ ((1 - θ) * a + θ * a' ≤ (1 - θ) * c + x ∧ (1 - θ) * c + x ≤ (1 - θ) * b + θ * b') := by
  obtain ⟨h₀, h₁⟩ := hθ
  obtain ⟨hx₁, hx₂⟩ := abs_lt.1 hx
  rintro ⟨ha, hb⟩
  rcases hside with ⟨hc, h'⟩ | ⟨hc, h'⟩ <;> rcases hoff with ho | ho
  · nlinarith [mul_le_mul_of_nonneg_left ho (sub_nonneg.2 h₁), mul_le_mul_of_nonneg_left h' h₀]
  · linarith
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_left ho (sub_nonneg.2 h₁), mul_le_mul_of_nonneg_left h' h₀]

end Box

namespace SaddleGraph

variable {k n j l : ℕ} {K : Fin (k + (n + 1)) → ℕ} {Γ : SaddleGraph k n j l}
  {P : Γ.StraightPath} {ξ : Progress l} {I J : ∀ i, IntSimplex (K i) l} {s : ExtSimplex l}

variable (Γ P ξ) in
/-- The bounds of a saddle at the stages of a progress before the last, in given intervals. -/
structure IsThinStage (I : ∀ i, IntSimplex (K i) l) (ρ : ℝ) (s : ExtSimplex l) (R G X δ : ℝ) :
    Prop where
  /-- The intervals about the centre. -/
  box : IsThinBox (d := k + n) I j (Γ.centre s) s R G X δ
  /-- The gaps are positive. -/
  pos : 0 < G ∧ 0 < X
  /-- The rows are narrow against the gap. -/
  rows_narrow : R ≤ 3 * min 1 G
  /-- So is the window. -/
  window_narrow : δ ≤ 3 * min 1 G ^ 2 ∧ δ ≤ 3 * min 1 X ^ 2
  /-- Low points over the rows lie over the ball and their other coordinates in the gaps. -/
  low : ξ.step 4 s = 0 → ∀ v,
    (∀ r : Fin (k + n), k + n ≤ (r : ℕ) + j → |Γ.frame s v r.castSucc| ≤ R) →
    (Γ.staged P ξ).height s v ≤ δ → ‖v‖ < ρ ∧ ∀ r : Fin (k + n), ¬ k + n ≤ (r : ℕ) + j →
      |Γ.frame s v r.castSucc + (Γ.staged P ξ).rest v s r.castSucc| < G
  /-- The folds above the lower end have their rows in the gaps. -/
  fold : ξ.step 4 s = 0 → ∀ v,
    (∀ z ∈ Γ.others s, fderiv ℝ ((Γ.staged P ξ).height s) v z = 0) →
    -δ ≤ (Γ.staged P ξ).height s v →
    ∀ r : Fin (k + n), k + n ≤ (r : ℕ) + j → |Γ.frame s v r.castSucc| < X

variable (Γ P ξ) in
/-- A coordinate of the moved centre which is not the last. -/
theorem centre_staged_castSucc (r : Fin (k + n)) (s : ExtSimplex l) :
    (Γ.staged P ξ).centre s r.castSucc = (1 - ξ.step 4 s) * Γ.centre s r.castSucc := by
  show (1 - if (r.castSucc : Fin (k + (n + 1))) = Fin.last (k + n) then _ else _) * _ = _
  rw [if_neg (Fin.castSucc_ne_last r)]

variable (Γ P ξ) in
/-- The last coordinate of the moved centre. -/
theorem centre_staged_last (s : ExtSimplex l) :
    (Γ.staged P ξ).centre s (Fin.last (k + n)) =
      (1 - ξ.step 4 s * ξ.step 4 s) * Γ.centre s (Fin.last (k + n)) := by
  show (1 - if (Fin.last (k + n) : Fin (k + (n + 1))) = Fin.last (k + n) then _ else _) * _ = _
  rw [if_pos rfl]

variable (Γ P ξ) in
/-- In the last stage the displacement is that of the end of the path. -/
theorem rest_staged_of_moving (h : ξ.step 4 s ≠ 0) (v : Fin (n + 1) → ℝ) :
    (Γ.staged P ξ).rest v s = P.tilt 1 s v + (2⁻¹ * P.form 1 s v v) • lastUnit k n := by
  simp [staged, stagedRest, ξ.eq_one_of_ne_zero (i := 0) (j := 4) (by decide) h,
    ξ.eq_one_of_ne_zero (i := 3) (j := 4) (by decide) h]

variable (Γ P ξ) in
/-- In the last stage the height is that of the end of the path. -/
theorem height_staged_of_moving (h : ξ.step 4 s ≠ 0) (v : Fin (n + 1) → ℝ) :
    (Γ.staged P ξ).height s v = 2⁻¹ * P.form 1 s v v := by
  simp [height, rest_staged_of_moving Γ P ξ h, P.tilt_last, lastUnit]

variable (Γ P ξ) in
/-- **The folds in the last stage** fall with the squares of the rows. -/
theorem height_le_of_fold_of_moving (hj : j ≤ n) (h : ξ.step 4 s ≠ 0) {v : Fin (n + 1) → ℝ}
    (hv : ∀ z ∈ Γ.others s, fderiv ℝ ((Γ.staged P ξ).height s) v z = 0) {i : Fin (k + n)}
    (hi : k + n ≤ (i : ℕ) + j) :
    (Γ.staged P ξ).height s v ≤ -3 * Γ.frame s v i.castSucc ^ 2 := by
  rw [height_staged_of_moving Γ P ξ h]
  refine P.end_fold hj s v (fun z hz ↦ ?_) i hi
  have hd := hv z hz
  rwa [show (Γ.staged P ξ).height s = fun w ↦ Γ.stagedRest P ξ w s (Fin.last (k + n)) from rfl,
    fderiv_stagedRest_last, ξ.eq_one_of_ne_zero (i := 0) (j := 4) (by decide) h,
    ξ.eq_one_of_ne_zero (i := 3) (j := 4) (by decide) h, sub_self, zero_smul, zero_add,
    one_smul] at hd

variable (ξ I J) in
/-- The ends of a moved interval of a coordinate which is not the last. -/
theorem movedIntervals_castSucc (r : Fin (k + n)) (a : Fin (K r.castSucc + 1)) (s : ExtSimplex l) :
    (movedIntervals ξ I J r.castSucc).a a s =
        (1 - ξ.step 4 s) * (I r.castSucc).a a s + ξ.step 4 s * (J r.castSucc).a a s ∧
      (movedIntervals ξ I J r.castSucc).b a s =
        (1 - ξ.step 4 s) * (I r.castSucc).b a s + ξ.step 4 s * (J r.castSucc).b a s := by
  simp [movedIntervals, blendIntervals, Fin.castSucc_ne_last]

variable (ξ I J) in
/-- The ends of a moved interval of the last coordinate. -/
theorem movedIntervals_last (a : Fin (K (Fin.last (k + n)) + 1)) (s : ExtSimplex l) :
    (movedIntervals ξ I J (Fin.last (k + n))).a a s =
        (1 - ξ.step 4 s * ξ.step 4 s) * (I (Fin.last (k + n))).a a s +
          ξ.step 4 s * ξ.step 4 s * (J (Fin.last (k + n))).a a s ∧
      (movedIntervals ξ I J (Fin.last (k + n))).b a s =
        (1 - ξ.step 4 s * ξ.step 4 s) * (I (Fin.last (k + n))).b a s +
          ξ.step 4 s * ξ.step 4 s * (J (Fin.last (k + n))).b a s := by
  simp [movedIntervals, blendIntervals]

variable {ρ R G X δ : ℝ}

/-- **In the box of a moved window the height is small.** -/
theorem abs_height_le_of_mem {i : ℕ}
    (hbox : IsThinBox (d := k + n) I i (Γ.centre s) s R G X δ)
    (hJ : IsStandardSide (d := k + n) I J (Γ.centre s) s) {v : Fin (n + 1) → ℝ}
    (hv : ((Γ.staged P ξ).point v s, s) ∈ boxFamily (movedIntervals ξ I J)) :
    |(Γ.staged P ξ).height s v| ≤
      (1 - ξ.step 4 s * ξ.step 4 s) * δ + ξ.step 4 s * ξ.step 4 s * 3 := by
  obtain ⟨h₀, h₁⟩ := ξ.mem_Icc 4 s
  obtain ⟨ha, hb⟩ := hv (Fin.last (k + n))
  simp only [(movedIntervals_last ξ I J _ s).1, (movedIntervals_last ξ I J _ s).2, point_last,
    centre_staged_last] at ha hb
  obtain ⟨hl, hu⟩ := hbox.last_le
  obtain ⟨hl', hu'⟩ := hJ.le_three (Fin.last (k + n))
  have h₂ : 0 ≤ ξ.step 4 s * ξ.step 4 s := mul_self_nonneg _
  have h₃ : 0 ≤ 1 - ξ.step 4 s * ξ.step 4 s := sub_nonneg.2 (mul_le_one₀ h₁ h₀ h₁)
  exact abs_le.2
    ⟨by nlinarith [mul_le_mul_of_nonneg_left hl h₃, mul_le_mul_of_nonneg_left hl' h₂],
      by nlinarith [mul_le_mul_of_nonneg_left hu h₃, mul_le_mul_of_nonneg_left hu' h₂]⟩

variable (P ξ) in
/-- **The moved centre is in the moved box.** -/
theorem centre_mem_movedIntervals {i' : ℕ}
    (hbox : IsThinBox (d := k + n) I i' (Γ.centre s) s R G X δ)
    (hJ : IsStandardSide (d := k + n) I J (Γ.centre s) s) :
    ((Γ.staged P ξ).centre s, s) ∈ boxFamily (movedIntervals ξ I J) := fun i ↦ by
  obtain ⟨h₀, h₁⟩ := ξ.mem_Icc 4 s
  have hc : (I i).a 0 s < Γ.centre s i ∧ Γ.centre s i < (I i).b (Fin.last _) s := hbox.mem i
  have ha : (J i).a 0 s < 0 := by
    rcases hJ.side i 0 with ⟨-, h⟩ | ⟨h, -⟩
    · linarith [(J i).lt 0 s]
    · linarith
  have hb : 0 < (J i).b (Fin.last _) s := by
    rcases hJ.side i (Fin.last _) with ⟨h, -⟩ | ⟨-, h⟩
    · linarith
    · linarith [(J i).lt (Fin.last _) s]
  obtain ⟨r, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last (n := k + n) i
  · show (movedIntervals ξ I J r.castSucc).a 0 s < (Γ.staged P ξ).centre s r.castSucc ∧
      (Γ.staged P ξ).centre s r.castSucc < (movedIntervals ξ I J r.castSucc).b (Fin.last _) s
    rw [(movedIntervals_castSucc ξ I J r _ s).1, (movedIntervals_castSucc ξ I J r _ s).2,
      centre_staged_castSucc]
    rcases h₀.eq_or_lt with e | e
    · rw [← e]
      exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
    · constructor <;> nlinarith [hc.1, hc.2]
  · show (movedIntervals ξ I J (Fin.last (k + n))).a 0 s <
        (Γ.staged P ξ).centre s (Fin.last (k + n)) ∧
      (Γ.staged P ξ).centre s (Fin.last (k + n)) <
        (movedIntervals ξ I J (Fin.last (k + n))).b (Fin.last _) s
    rw [(movedIntervals_last ξ I J _ s).1, (movedIntervals_last ξ I J _ s).2,
      centre_staged_last]
    rcases (mul_self_nonneg (ξ.step 4 s)).eq_or_lt with e | e
    · rw [← e]
      exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
    · constructor <;> nlinarith [hc.1, hc.2, mul_le_one₀ h₁ h₀ h₁]

variable (P ξ) in
/-- **It is outside the moved intervals of the last coordinate.** -/
theorem centre_notMem_movedIntervals_last {i : ℕ}
    (hbox : IsThinBox (d := k + n) I i (Γ.centre s) s R G X δ)
    (hJ : IsStandardSide (d := k + n) I J (Γ.centre s) s) (a : Fin (K (Fin.last (k + n)) + 1)) :
    ¬ ((movedIntervals ξ I J (Fin.last (k + n))).a a s ≤
        (Γ.staged P ξ).centre s (Fin.last (k + n)) ∧
      (Γ.staged P ξ).centre s (Fin.last (k + n)) ≤
        (movedIntervals ξ I J (Fin.last (k + n))).b a s) := by
  obtain ⟨h₀, h₁⟩ := ξ.mem_Icc 4 s
  rw [(movedIntervals_last ξ I J a s).1, (movedIntervals_last ξ I J a s).2, centre_staged_last]
  rintro ⟨ha, hb⟩
  have h₃ : 0 ≤ 1 - ξ.step 4 s * ξ.step 4 s := sub_nonneg.2 (mul_le_one₀ h₁ h₀ h₁)
  rcases (mul_self_nonneg (ξ.step 4 s)).eq_or_lt with e | e
  · rw [← e] at ha hb
    rcases hbox.last_clear a with h | h <;> linarith
  · rcases hJ.side (Fin.last (k + n)) a with ⟨h, h'⟩ | ⟨h, h'⟩
    · nlinarith [mul_le_mul_of_nonneg_left h.le h₃, mul_le_mul_of_nonneg_left h' e.le]
    · nlinarith [mul_le_mul_of_nonneg_left h.le h₃, mul_le_mul_of_nonneg_left h' e.le]

/-- In the box of a stage the rows and the height are small. -/
theorem IsThinStage.abs_le_of_mem (hj : j ≤ n) (h : IsThinStage Γ P ξ I ρ s R G X δ)
    (hJ : IsStandardSide (d := k + n) I J (Γ.centre s) s) {v : Fin (n + 1) → ℝ}
    (hv : ((Γ.staged P ξ).point v s, s) ∈ boxFamily (movedIntervals ξ I J)) :
    (∀ r : Fin (k + n), k + n ≤ (r : ℕ) + j →
        |Γ.frame s v r.castSucc| ≤ (1 - ξ.step 4 s) * R + ξ.step 4 s * 3) ∧
      |(Γ.staged P ξ).height s v| ≤
        (1 - ξ.step 4 s * ξ.step 4 s) * δ + ξ.step 4 s * ξ.step 4 s * 3 := by
  obtain ⟨h₀, h₁⟩ := ξ.mem_Icc 4 s
  constructor
  · intro r hr
    obtain ⟨ha, hb⟩ := hv r.castSucc
    simp only [(movedIntervals_castSucc ξ I J r _ s).1, (movedIntervals_castSucc ξ I J r _ s).2,
      point, Pi.add_apply, rest_eq_zero_of_neg (Γ.staged P ξ) v s hj hr, add_zero,
      centre_staged_castSucc] at ha hb
    change _ < (1 - ξ.step 4 s) * Γ.centre s r.castSucc + Γ.frame s v r.castSucc at ha
    change (1 - ξ.step 4 s) * Γ.centre s r.castSucc + Γ.frame s v r.castSucc < _ at hb
    obtain ⟨hl, hu⟩ := h.box.rows_le r hr
    obtain ⟨hl', hu'⟩ := hJ.le_three r.castSucc
    exact abs_le.2
      ⟨by nlinarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.2 h₁),
          mul_le_mul_of_nonneg_left hl' h₀],
        by nlinarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.2 h₁),
          mul_le_mul_of_nonneg_left hu' h₀]⟩
  · exact abs_height_le_of_mem h.box hJ hv

/-- In the last stage the other coordinates are within the gaps. -/
theorem IsThinStage.other_lt_of_mem (hj : j ≤ n) (h : IsThinStage Γ P ξ I ρ s R G X δ)
    (hJ : IsStandardSide (d := k + n) I J (Γ.centre s) s) {v : Fin (n + 1) → ℝ}
    (hv : ((Γ.staged P ξ).point v s, s) ∈ boxFamily (movedIntervals ξ I J)) {r : Fin (k + n)}
    (hr : ¬ k + n ≤ (r : ℕ) + j) :
    |Γ.frame s v r.castSucc + (Γ.staged P ξ).rest v s r.castSucc| <
      (1 - ξ.step 4 s) * G + ξ.step 4 s := by
  obtain ⟨hrows, hheight⟩ := h.abs_le_of_mem hj hJ hv
  obtain ⟨h₀, h₁⟩ := ξ.mem_Icc 4 s
  by_cases hθ : ξ.step 4 s = 0
  · simp only [hθ, sub_zero, one_mul, zero_mul, add_zero, mul_zero] at hrows hheight ⊢
    exact (h.low hθ v hrows ((le_abs_self _).trans hheight)).2 r hr
  have hpos : 0 < (1 - ξ.step 4 s) * G + ξ.step 4 s := add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.2 h₁) h.pos.1.le) (h₀.lt_of_ne' hθ)
  rw [rest_staged_of_moving Γ P ξ hθ]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lastUnit,
    Pi.single_eq_of_ne (Fin.castSucc_ne_last r), mul_zero, add_zero]
  refine P.end_other hj s v _ hpos (fun i hi ↦ (hrows i hi).trans ?_) ?_ r hr
  · nlinarith [mul_le_mul_of_nonneg_left (h.rows_narrow.trans
      (mul_le_mul_of_nonneg_left (min_le_right 1 G) (by norm_num))) (sub_nonneg.2 h₁)]
  · exact (height_staged_of_moving Γ P ξ hθ v).ge.trans (((le_abs_self _).trans hheight).trans
      (blend_window_le ⟨h₀, h₁⟩ h.pos.1.le h.window_narrow.1))

/-- At every stage the folds have their rows within the gaps. -/
theorem IsThinStage.row_lt_of_fold (hj : j ≤ n) (h : IsThinStage Γ P ξ I ρ s R G X δ)
    (hJ : IsStandardSide (d := k + n) I J (Γ.centre s) s) {v : Fin (n + 1) → ℝ}
    (hv : ((Γ.staged P ξ).point v s, s) ∈ boxFamily (movedIntervals ξ I J))
    (hfold : ∀ z ∈ Γ.others s, fderiv ℝ ((Γ.staged P ξ).height s) v z = 0) {r : Fin (k + n)}
    (hr : k + n ≤ (r : ℕ) + j) :
    |Γ.frame s v r.castSucc| < (1 - ξ.step 4 s) * X + ξ.step 4 s := by
  have hheight := (h.abs_le_of_mem hj hJ hv).2
  obtain ⟨h₀, h₁⟩ := ξ.mem_Icc 4 s
  by_cases hθ : ξ.step 4 s = 0
  · simp only [hθ, sub_zero, one_mul, zero_mul, add_zero, mul_zero] at hheight ⊢
    exact h.fold hθ v hfold (abs_le.1 hheight).1 r hr
  obtain ⟨ha, -⟩ := hv (Fin.last (k + n))
  simp only [(movedIntervals_last ξ I J _ s).1, point_last, centre_staged_last] at ha
  have hlt : -((1 - ξ.step 4 s * ξ.step 4 s) * δ + ξ.step 4 s * ξ.step 4 s * 3) <
      (Γ.staged P ξ).height s v := by
    nlinarith [mul_le_mul_of_nonneg_left h.box.last_le.1
        (sub_nonneg.2 (mul_le_one₀ h₁ h₀ h₁)),
      mul_le_mul_of_nonneg_left (hJ.le_three (Fin.last (k + n))).1 (mul_self_nonneg (ξ.step 4 s))]
  have hle := height_le_of_fold_of_moving Γ P ξ hj hθ hfold hr
  refine abs_lt_of_sq_lt_sq ?_ (add_nonneg (mul_nonneg (sub_nonneg.2 h₁) h.pos.2.le) h₀)
  linarith [blend_window_le ⟨h₀, h₁⟩ h.pos.2.le h.window_narrow.2]

variable {ρ : ExtSimplex l → ℝ}

/-- **Every stage is thin** in the moved intervals. -/
theorem isThin_staged (hj : j ≤ n)
    (h : ∀ s, ∃ R G X δ, IsThinStage Γ P ξ I (ρ s) s R G X δ)
    (hJ : ∀ s, IsStandardSide (d := k + n) I J (Γ.centre s) s) :
    (Γ.staged P ξ).IsThin (movedIntervals ξ I J) where
  other_notMem s v hv r hr a := by
    obtain ⟨R, G, X, δ, hs⟩ := h s
    rw [(movedIntervals_castSucc ξ I J r a s).1, (movedIntervals_castSucc ξ I J r a s).2,
      point, Pi.add_apply, Pi.add_apply, centre_staged_castSucc, add_assoc]
    exact blend_notMem (ξ.mem_Icc 4 s) hs.pos.1 ((I r.castSucc).lt a s)
      (hs.box.others_clear r hr a) ((hJ s).side r.castSucc a)
      (hs.other_lt_of_mem hj (hJ s) hv hr)
  fold_notMem s v hv hfold r hr a := by
    obtain ⟨R, G, X, δ, hs⟩ := h s
    rw [(movedIntervals_castSucc ξ I J r a s).1, (movedIntervals_castSucc ξ I J r a s).2,
      point, Pi.add_apply, Pi.add_apply, centre_staged_castSucc,
      rest_eq_zero_of_neg (Γ.staged P ξ) v s hj hr, add_zero]
    exact blend_notMem (ξ.mem_Icc 4 s) hs.pos.2 ((I r.castSucc).lt a s)
      (hs.box.rows_clear r hr a) ((hJ s).side r.castSucc a)
      (hs.row_lt_of_fold hj (hJ s) hv hfold hr)
  centre_mem s := by
    obtain ⟨R, G, X, δ, hs⟩ := h s
    exact centre_mem_movedIntervals P ξ hs.box (hJ s)
  centre_notMem_last s a := by
    obtain ⟨R, G, X, δ, hs⟩ := h s
    exact centre_notMem_movedIntervals_last P ξ hs.box (hJ s) a

/-- **Before the last stage the points in the boxes are over the ball of the lift.** -/
theorem norm_lt_of_mem_box {ρ : ℝ} (hj : j ≤ n) (h : IsThinStage Γ P ξ I ρ s R G X δ)
    (hJ : IsStandardSide (d := k + n) I J (Γ.centre s) s) (hθ : ξ.step 4 s = 0)
    {v : Fin (n + 1) → ℝ}
    (hv : ((Γ.staged P ξ).point v s, s) ∈ boxFamily (movedIntervals ξ I J)) : ‖v‖ < ρ := by
  obtain ⟨hrows, hheight⟩ := h.abs_le_of_mem hj hJ hv
  simp only [hθ, sub_zero, one_mul, zero_mul, add_zero, mul_zero] at hrows hheight
  exact (h.low hθ v hrows ((le_abs_self _).trans hheight)).1

end SaddleGraph

/-- **The squeezed intervals are small about the point**: with a room below all gaps and a reach
above all lengths. -/
theorem isThinBox_squeezedTimes {n d j l : ℕ} {K : Fin (d + 1) → ℕ}
    {σ : PBordSimplex 0 n (d + 1) K l} {c : ExtSimplex l → Fin (d + 1) → ℝ}
    (h : IsCentredFamily σ c) (R : SqueezeRates l) {s : ExtSimplex l} {room reach : ℝ}
    (hroom : ∀ i, room ≤ rowGap σ.I c s i)
    (hreach : ∀ i, (σ.I i).b (Fin.last _) s - (σ.I i).a 0 s ≤ reach) :
    IsThinBox (squeezedTimes σ.I j c h.smooth R) j (c s) s (R.rows s * reach) room
      (R.rows s * room) (R.last s * reach) := by
  have htrim := fun i (a : Fin (K i + 1)) ↦ trimTimes_mem_Icc σ.I R.trim R.smooth_trim
    (fun s ↦ (R.trim_mem s).1) (fun s ↦ (R.trim_mem s).2) i a s
  have hbox := mem_boxFamily_trimTimes_of_horizontal σ R.trim R.smooth_trim
    (fun s ↦ (R.trim_mem s).1) (fun s ↦ (R.trim_mem s).2) (h.mem s) (h.horizontal s)
  have hrate := fun i ↦ (rowRate_mem (d := d) (j := j) R.last_mem R.rows_mem i s).1.le
  have hends : ∀ i, -reach ≤ (trimTimes σ.I R.trim R.smooth_trim (fun s ↦ (R.trim_mem s).1)
        (fun s ↦ (R.trim_mem s).2) i).a 0 s - c s i ∧
      (trimTimes σ.I R.trim R.smooth_trim (fun s ↦ (R.trim_mem s).1)
        (fun s ↦ (R.trim_mem s).2) i).b (Fin.last _) s - c s i ≤ reach := fun i ↦ by
    obtain ⟨hl, hu⟩ := hbox i
    exact ⟨by linarith [hreach i, (htrim i 0).1.1, (htrim i (Fin.last _)).2.2],
      by linarith [hreach i, (htrim i 0).1.1, (htrim i (Fin.last _)).2.2]⟩
  have hsize : ∀ i, c s i - rowRate d j R.last R.rows i s * reach ≤
        (squeezedTimes σ.I j c h.smooth R i).a 0 s ∧
      (squeezedTimes σ.I j c h.smooth R i).b (Fin.last _) s ≤
        c s i + rowRate d j R.last R.rows i s * reach := fun i ↦ by
    rw [squeezedTimes, shrinkRows_a, shrinkRows_b]
    constructor <;> nlinarith [hrate i, (hends i).1, (hends i).2]
  have hclear : ∀ i a, (squeezedTimes σ.I j c h.smooth R i).b a s ≤
        c s i - rowRate d j R.last R.rows i s * room ∨
      c s i + rowRate d j R.last R.rows i s * room ≤
        (squeezedTimes σ.I j c h.smooth R i).a a s := fun i a ↦ by
    rw [squeezedTimes, shrinkRows_a, shrinkRows_b]
    rcases le_max_iff.1 ((hroom i).trans (rowGap_le σ.I c s i a)) with hg | hg
    · refine Or.inr (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (hrate i)))
      linarith [(htrim i a).1.1]
    · refine Or.inl ?_
      nlinarith [mul_le_mul_of_nonneg_left hg (hrate i),
        mul_le_mul_of_nonneg_left (htrim i a).2.2 (hrate i)]
  have hrow : ∀ r : Fin d, d ≤ (r : ℕ) + j →
      rowRate d j R.last R.rows r.castSucc = R.rows := fun r hr ↦ rowRate_row
    (show d - j ≤ (r : ℕ) by omega) (Fin.castSucc_ne_last r)
  refine ⟨mem_boxFamily_squeezedTimes h s, fun r hr ↦ hrow r hr ▸ hsize r.castSucc,
    by simpa [rowRate_last] using hsize (Fin.last d),
    fun r hr a ↦ hrow r hr ▸ hclear r.castSucc a, fun r hr a ↦ ?_, fun a ↦ ?_⟩
  · have hlt : r.castSucc < firstRow d j := show (r : ℕ) < d - j by omega
    simpa [rowRate_of_lt hlt] using hclear r.castSucc a
  · by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    exact h.notMem_interval s _ a (by
      rw [squeezedTimes, shrinkRows_a, shrinkRows_b] at hc
      have hl := (rowRate_mem (d := d) (j := j) R.last_mem R.rows_mem (Fin.last d) s).1
      constructor <;> nlinarith [hc.1, hc.2, (htrim (Fin.last d) a).1.1,
        (htrim (Fin.last d) a).2.2])

end TangleGeneral.Higher

end
