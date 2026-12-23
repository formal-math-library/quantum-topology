import Canon.Other.Proofs.Lemmas.Skein.Encircling.Excursion
import Canon.Other.Proofs.Lemmas.Skein.Encircling.Winding
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.CrossingSum
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.HeightShear
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.PlaneMap

/-!
# A winding strand as a flat zigzag

Let straight strands stand at positions `x j` left of the axis. A strand that winds once round
them is isotopic to the zigzag that crosses the strand at `x j` at the two levels `± crossLevel
(x j)`: the picture is flat apart from the bump of the upper strand at each crossing, so in a
small box round each crossing it is the model crossing.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space framed axis)

/-- The sign of a truth value. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

lemma boolSign_eq (b : Bool) : boolSign b = 1 ∨ boolSign b = -1 := by cases b <;> simp [boolSign]

lemma abs_boolSign (b : Bool) : |boolSign b| = 1 := by cases b <;> simp [boolSign]

/-- The level of the two crossings of the zigzag with the strand at a position. -/
def crossLevel (u : ℝ) : ℝ := 1 / 12 + (u + 1 / 16) / 4

/-- The first coordinate of the zigzag. -/
def zigPos (y : ℝ) : ℝ := (excursion 1 (-1 / 16) 4 y).1

lemma excursion_fst (ν y : ℝ) : (excursion ν (-1 / 16) 4 y).1 = zigPos y := rfl

lemma contDiff_zigPos : ContDiff ℝ ∞ zigPos := contDiff_excursion.fst

/-- The bump of the upper strand of a crossing at the level `c`. -/
def crossBump (δ c y : ℝ) : ℝ := bend (((y - c) / δ) ^ 2)

lemma crossBump_eq_zero {δ c y : ℝ} (hδ : 0 < δ) (h : δ / 2 ≤ |y - c|) :
    crossBump δ c y = 0 := by
  refine bend_eq_zero ?_
  rw [div_pow, le_div_iff₀ (pow_pos hδ 2), ← sq_abs (y - c)]
  nlinarith [abs_nonneg (y - c)]

lemma crossBump_mem (δ c y : ℝ) : crossBump δ c y ∈ Icc (0 : ℝ) (1 / 16) :=
  ⟨bend_nonneg _, bend_le _⟩

lemma contDiff_crossBump (δ c : ℝ) : ContDiff ℝ ∞ (crossBump δ c) :=
  contDiff_bend.comp (by fun_prop)

variable {m : ℕ}

/-- The admissible positions and width of crossing boxes. -/
structure IsRow (δ : ℝ) (x : Fin m → ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1 / 1000
  mem : ∀ j, x j ∈ Ioo (-(1 / 8)) 0
  gap : ∀ i j, i < j → 16 * δ < x j - x i
  below : ∀ j, x j < -(16 * δ)

/-- The bumps of the zigzag where it is the upper strand. -/
def upperBumps (up : Bool) (δ : ℝ) (x : Fin m → ℝ) (y : ℝ) : ℝ :=
  ∑ j, crossBump δ (boolSign up * crossLevel (x j)) y

/-- The zigzag, bumped where it is the upper strand. -/
def zigPath (up : Bool) (δ : ℝ) (x : Fin m → ℝ) (y : ℝ) : ℝ × ℝ := (zigPos y, upperBumps up δ x y)

/-- A straight strand, bumped where the zigzag passes under it. -/
def columnPath (up : Bool) (δ : ℝ) (x : Fin m → ℝ) (j : Fin m) (y : ℝ) : ℝ × ℝ :=
  (x j, crossBump δ (boolSign (!up) * crossLevel (x j)) y)

/-- The framed points of the zigzag and the straight strands. -/
def zigSet (up : Bool) (δ : ℝ) (x : Fin m → ℝ) : Set (Space × Space) :=
  graphSet (zigPath up δ x) ∪ ⋃ j, graphSet (columnPath up δ x j)

/-- The heights of the zigzag before the lower crossings are raised. -/
def zigLifted (up : Bool) (δ : ℝ) (x : Fin m → ℝ) (y : ℝ) : ℝ × ℝ :=
  (zigPos y, upperBumps up δ x y - upperBumps (!up) δ x y)

/-- The cut off of the raising beside a straight strand. -/
def columnCut (δ t : ℝ) : ℝ := smoothTransition (2 - (t / (4 * δ)) ^ 2)

/-- The raising of the lower crossings. -/
def crossShift (up : Bool) (δ : ℝ) (x : Fin m → ℝ) (u y : ℝ) : ℝ :=
  ∑ j, crossBump δ (boolSign (!up) * crossLevel (x j)) y * columnCut δ (u - x j)

/-- The chart of the crossing of the zigzag with the strand at `x j` on the side `b`. -/
def zigChart (up : Bool) (δ : ℝ) (x : Fin m → ℝ) (p : Fin m × Bool) : Space → Space :=
  planeMap (x p.1, boolSign p.2 * crossLevel (x p.1))
    (if p.2 = up then 4 * δ * boolSign p.2 else 0)
    (if p.2 = up then 0 else 4 * δ * boolSign p.2 * boolSign up) δ (δ * boolSign up)

lemma abs_zigPos_lt (y : ℝ) : |zigPos y| < 1 / 2 := by
  show |(1 - outCut y) * (-1 / 16 + 4 * (bendRadius y - 1 / 12))| < 1 / 2
  rcases le_or_gt (1 / 8) (bendRadius y) with h | h
  · rw [show outCut y = 1 from smoothTransition.one_of_one_le (by linarith)]
    norm_num
  · have h0 : 0 ≤ bendRadius y := (abs_nonneg y).trans (abs_le_bendRadius y)
    rw [abs_mul, abs_of_nonneg (a := 1 - outCut y) (sub_nonneg.2 (smoothTransition.le_one _))]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ?_) ?_
    · linarith [smoothTransition.nonneg (48 * (bendRadius y - 5 / 48)),
        show outCut y = smoothTransition (48 * (bendRadius y - 5 / 48)) from rfl]
    · rw [abs_lt]; constructor <;> linarith

lemma zigPos_eq_zero {y : ℝ} (h : 1 / 8 ≤ |y|) : zigPos y = 0 := by
  show (1 - outCut y) * _ = 0
  rw [outCut_eq_one h, sub_self, zero_mul]

lemma isPath_excursion (up : Bool) : IsPath (excursion (boolSign up) (-1 / 16) 4) where
  smooth := contDiff_excursion
  eq_zero y hy := Prod.ext (zigPos_eq_zero (by linarith)) (by
    show (1 - liftCut y) * _ = 0
    rw [liftCut_eq_one (by linarith), sub_self, zero_mul])
  mem_box y := by
    refine ⟨(abs_zigPos_lt y).trans (by norm_num), ?_⟩
    show |(1 - liftCut y) * (side (boolSign up) y / 16)| < 1
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    have h1 := abs_side_le (boolSign up) y
    have h2 : |1 - liftCut y| ≤ 1 := abs_le.2
      ⟨by linarith [smoothTransition.le_one (16 * (bendRadius y - 1 / 8)),
          show liftCut y = smoothTransition (16 * (bendRadius y - 1 / 8)) from rfl],
        by linarith [smoothTransition.nonneg (16 * (bendRadius y - 1 / 8)),
          show liftCut y = smoothTransition (16 * (bendRadius y - 1 / 8)) from rfl]⟩
    nlinarith [abs_nonneg (1 - liftCut y), abs_nonneg (side (boolSign up) y)]

namespace IsRow

variable {δ : ℝ} {x : Fin m → ℝ} (hx : IsRow δ x)
include hx

lemma crossLevel_mem (j : Fin m) : crossLevel (x j) ∈ Ioo (13 / 192 : ℝ) (19 / 192) := by
  obtain ⟨h₁, h₂⟩ := hx.mem j
  constructor <;> rw [crossLevel] <;> linarith

lemma abs_sub_gap {i j : Fin m} (h : i ≠ j) : 16 * δ < |x i - x j| := by
  rcases lt_or_gt_of_ne h with h | h
  · linarith [hx.gap i j h, neg_abs_le (x i - x j)]
  · linarith [hx.gap j i h, le_abs_self (x i - x j)]

lemma injective : Injective x := fun i j e => by
  by_contra h
  have := hx.abs_sub_gap h
  rw [e, sub_self, abs_zero] at this
  linarith [hx.pos]

lemma notMem_zero : (0 : ℝ) ∉ Finset.univ.image x := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  exact fun j e => by linarith [(hx.mem j).2]

/-- Crossing levels are four widths apart. -/
lemma levels_apart {p q : Fin m × Bool} (h : p ≠ q) :
    4 * δ < |boolSign p.2 * crossLevel (x p.1) - boolSign q.2 * crossLevel (x q.1)| := by
  obtain ⟨⟨a₁, -⟩, ⟨b₁, -⟩⟩ := And.intro (hx.crossLevel_mem p.1) (hx.crossLevel_mem q.1)
  by_cases hb : p.2 = q.2
  · have hj : p.1 ≠ q.1 := fun e => h (Prod.ext e hb)
    rw [hb, ← mul_sub, abs_mul, abs_boolSign, one_mul,
      show crossLevel (x p.1) - crossLevel (x q.1) = (x p.1 - x q.1) / 4 by
        rw [crossLevel, crossLevel]; ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [hx.abs_sub_gap hj]
  · have hs := hx.small
    obtain ⟨i, b⟩ := p
    obtain ⟨j, c⟩ := q
    cases b <;> cases c <;>
      simp only [not_true_eq_false, boolSign, Bool.false_eq_true, if_false, if_true] at hb ⊢
    · exact lt_abs.2 (.inr (by linarith))
    · exact lt_abs.2 (.inl (by linarith))

/-- Near a crossing level only the bump of that level is left. -/
lemma upperBumps_near {up : Bool} {p : Fin m × Bool} {y : ℝ}
    (hy : |y - boolSign p.2 * crossLevel (x p.1)| < 2 * δ) :
    upperBumps up δ x y =
      if p.2 = up then crossBump δ (boolSign p.2 * crossLevel (x p.1)) y else 0 := by
  have hfar : ∀ j, (j, up) ≠ p → crossBump δ (boolSign up * crossLevel (x j)) y = 0 := fun j hj =>
      by
    refine crossBump_eq_zero hx.pos ?_
    have h := hx.levels_apart hj
    have := abs_sub_le (boolSign up * crossLevel (x j)) y (boolSign p.2 * crossLevel (x p.1))
    rw [abs_sub_comm y] at *
    linarith [hx.pos, abs_sub_comm (boolSign up * crossLevel (x j)) y]
  split_ifs with h
  · rw [upperBumps, Finset.sum_eq_single p.1 (fun j _ hj => hfar j fun e => hj (by rw [← e]))
      (by simp), h]
  · exact Finset.sum_eq_zero fun j _ => hfar j fun e => h (by rw [← e])

lemma column_near {up : Bool} {p : Fin m × Bool} {y : ℝ}
    (hy : |y - boolSign p.2 * crossLevel (x p.1)| < 2 * δ) (hp : p.2 = up) :
    crossBump δ (boolSign (!up) * crossLevel (x p.1)) y = 0 := by
  refine crossBump_eq_zero hx.pos ?_
  have hne : (p.1, !up) ≠ p := fun e => by
    have := congrArg Prod.snd e
    simp [hp] at this
  have h := hx.levels_apart hne
  have := abs_sub_le (boolSign (!up) * crossLevel (x p.1)) y (boolSign p.2 * crossLevel (x p.1))
  rw [abs_sub_comm y] at *
  linarith [hx.pos, abs_sub_comm (boolSign (!up) * crossLevel (x p.1)) y]

/-- Near a crossing level the zigzag is linear. -/
lemma zigPos_near {p : Fin m × Bool} {y : ℝ}
    (hy : |y - boolSign p.2 * crossLevel (x p.1)| < 2 * δ) :
    zigPos y = x p.1 + 4 * boolSign p.2 * (y - boolSign p.2 * crossLevel (x p.1)) := by
  obtain ⟨h₁, h₂⟩ := hx.crossLevel_mem p.1
  obtain ⟨hl, hr⟩ := abs_lt.1 hy
  have hs := hx.small
  have habs : |y| = boolSign p.2 * y := by
    rcases boolSign_eq p.2 with e | e <;> rw [e] at hl hr ⊢
    · rw [abs_of_nonneg (by linarith), one_mul]
    · rw [abs_of_nonpos (by linarith), neg_one_mul]
  have hr' : bendRadius y = |y| := bendRadius_eq_abs (by
    rw [habs]; rcases boolSign_eq p.2 with e | e <;> rw [e] at hl hr ⊢ <;> linarith)
  show (1 - outCut y) * (-1 / 16 + 4 * (bendRadius y - 1 / 12)) = _
  rw [outCut_eq_zero (by
    rw [hr', habs]; rcases boolSign_eq p.2 with e | e <;> rw [e] at hl hr ⊢ <;> linarith),
    hr', habs, crossLevel]
  rcases boolSign_eq p.2 with e | e <;> rw [e] <;> ring

omit hx in
/-- Where the zigzag meets a straight strand it is at a crossing level. -/
lemma exists_level_of_zigPos_eq {u y : ℝ} (hu : u < 0) (hu' : -(1 / 8) < u) (h : zigPos y = u) :
    bendRadius y = |y| ∧ |y| = crossLevel u ∧ outCut y = 0 ∧ liftCut y = 0 := by
  change (1 - outCut y) * (-1 / 16 + 4 * (bendRadius y - 1 / 12)) = u at h
  have ho : 0 ≤ 1 - outCut y := sub_nonneg.2 (smoothTransition.le_one _)
  have hr : bendRadius y < 5 / 48 := by
    by_contra hge
    nlinarith
  rw [outCut_eq_zero hr.le, sub_zero, one_mul] at h
  have hr' : bendRadius y = crossLevel u := by rw [crossLevel]; linarith
  have habs : 1 / 128 ≤ |y| := by
    by_contra hlt
    have := bendRadius_le y
    rw [hr', crossLevel] at this
    linarith
  exact ⟨bendRadius_eq_abs habs, (bendRadius_eq_abs habs).symm.trans hr', outCut_eq_zero hr.le,
    liftCut_eq_zero (by linarith)⟩

lemma isWinding_excursion (up : Bool) :
    IsWinding (boolSign up) (Finset.univ.image x) ∅ (excursion (boolSign up) (-1 / 16) 4) where
  isPath := isPath_excursion up
  gt_out _ _ h := absurd h (Finset.notMem_empty _)
  outer y hy u hu := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
    rw [excursion_fst]
    change x j < (1 - outCut y) * _
    rw [outCut_eq_one hy, sub_self, zero_mul]
    exact (hx.mem j).2
  inner y hy u hu := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
    have hr := bendRadius_le y
    rw [excursion_fst]
    change (1 - outCut y) * _ < x j
    rw [outCut_eq_zero (by linarith), sub_zero, one_mul]
    linarith [(hx.mem j).1]
  going y hy _ := by
    have hy' : |y| = -y := abs_of_nonpos (by linarith [hy.2])
    show boolSign up * ((1 - liftCut y) * (side (boolSign up) y / 16)) < 0
    rw [liftCut_eq_zero (by rw [bendRadius_eq_abs] <;> rw [hy'] <;> linarith [hy.1, hy.2])]
    rcases boolSign_eq up with e | e <;> rw [e]
    · rw [side_eq_neg_one (by linarith [hy.2])]; norm_num
    · rw [side_eq_one (by linarith [hy.2])]; norm_num
  returning y hy _ := by
    have hy' : |y| = y := abs_of_nonneg (by linarith [hy.1])
    show 0 < boolSign up * ((1 - liftCut y) * (side (boolSign up) y / 16))
    rw [liftCut_eq_zero (by rw [bendRadius_eq_abs] <;> rw [hy'] <;> linarith [hy.1, hy.2])]
    rcases boolSign_eq up with e | e <;> rw [e]
    · rw [side_eq_one (by linarith [hy.1])]; norm_num
    · rw [side_eq_neg_one (by linarith [hy.1])]; norm_num

lemma abs_upperBumps_le (up : Bool) (y : ℝ) : |upperBumps up δ x y| ≤ 1 / 16 := by
  by_cases h : ∃ j, |y - boolSign up * crossLevel (x j)| < 2 * δ
  · obtain ⟨j, hj⟩ := h
    rw [hx.upperBumps_near (p := (j, up)) hj, if_pos rfl,
      abs_of_nonneg (crossBump_mem _ _ _).1]
    exact (crossBump_mem _ _ _).2
  · push Not at h
    rw [upperBumps, Finset.sum_eq_zero fun j _ => crossBump_eq_zero hx.pos
      (by linarith [h j, hx.pos])]
    norm_num

omit hx in
lemma contDiff_upperBumps (up : Bool) : ContDiff ℝ ∞ (upperBumps up δ x) :=
  ContDiff.sum fun _ _ => contDiff_crossBump _ _

lemma isPath_zigLifted (up : Bool) : IsPath (zigLifted up δ x) where
  smooth := contDiff_zigPos.prodMk ((contDiff_upperBumps up).sub (contDiff_upperBumps (!up)))
  eq_zero y hy := by
    have h0 : ∀ b, upperBumps b δ x y = 0 := fun b => Finset.sum_eq_zero fun j _ => by
      refine crossBump_eq_zero hx.pos ?_
      obtain ⟨a₁, a₂⟩ := hx.crossLevel_mem j
      have h := abs_sub_abs_le_abs_sub y (boolSign b * crossLevel (x j))
      rw [abs_mul, abs_boolSign, one_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ crossLevel (x j) by linarith)] at h
      linarith [hx.small, hx.pos]
    exact Prod.ext (zigPos_eq_zero (by linarith)) (by simp [zigLifted, h0])
  mem_box y := by
    refine ⟨(abs_zigPos_lt y).trans (by norm_num), lt_of_le_of_lt (abs_sub _ _) ?_⟩
    linarith [hx.abs_upperBumps_le up y, hx.abs_upperBumps_le (!up) y]

/-- The segments between the winding path and the lifted zigzag miss the straight strands. -/
lemma blend_notMem_lineSet (up : Bool) (s y : ℝ) :
    graphPt (blend s (excursion (boolSign up) (-1 / 16) 4 y) (zigLifted up δ x y)) y ∉
      Prod.fst '' lineSet (Finset.univ.image x) := by
  intro h
  obtain ⟨hu, hz⟩ := mem_image_fst_lineSet.1 h
  simp only [graphPt_zero, graphPt_two, blend_apply_fst, blend_apply_snd] at hu hz
  rw [excursion_fst, show (zigLifted up δ x y).1 = zigPos y from rfl, ← add_mul, sub_add_cancel,
    one_mul] at hu
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hu
  obtain ⟨-, habs, -, hl⟩ := exists_level_of_zigPos_eq (hx.mem j).2 (hx.mem j).1 hj.symm
  obtain ⟨b, hb⟩ : ∃ b, y = boolSign b * crossLevel (x j) := by
    rcases abs_choice y with e | e <;> rw [e] at habs
    · exact ⟨true, by simp [boolSign, habs]⟩
    · exact ⟨false, by simp [boolSign]; linarith⟩
  have hlev := hx.crossLevel_mem j
  have hnear : |y - boolSign (j, b).2 * crossLevel (x (j, b).1)| < 2 * δ := by
    simp [hb, hx.pos]
  have hbump : crossBump δ (boolSign b * crossLevel (x j)) y = 1 / 16 := by
    simp [hb, crossBump, bend, smoothTransition.one_of_one_le]
  have e₁ : (excursion (boolSign up) (-1 / 16) 4 y).2 = boolSign up * boolSign b / 16 := by
    show (1 - liftCut y) * (side (boolSign up) y / 16) = _
    rw [hl]
    rcases boolSign_eq up with eu | eu <;> rcases boolSign_eq b with eb | eb <;>
      simp only [eu, eb] at hb ⊢
    all_goals first
      | rw [side_eq_one (by linarith [hlev.1])]; ring
      | rw [side_eq_neg_one (by linarith [hlev.1])]; ring
  have e₂ : (zigLifted up δ x y).2 = boolSign up * boolSign b / 16 := by
    show upperBumps up δ x y - upperBumps (!up) δ x y = _
    rw [hx.upperBumps_near hnear, hx.upperBumps_near hnear, hbump]
    cases up <;> cases b <;> norm_num [boolSign]
  rw [e₁, e₂, ← add_mul, sub_add_cancel, one_mul] at hz
  rcases boolSign_eq up with eu | eu <;> rcases boolSign_eq b with eb | eb <;>
    rw [eu, eb] at hz <;> norm_num at hz

omit hx in
lemma contDiff_crossShift (up : Bool) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => crossShift up δ x p.1 p.2 :=
  ContDiff.sum fun _ _ => ((contDiff_crossBump _ _).comp contDiff_snd).mul
    (smoothTransition.contDiff.comp (by fun_prop))

omit hx in
lemma columnCut_mem (δ t : ℝ) : columnCut δ t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

lemma columnCut_eq_one {t : ℝ} (h : |t| ≤ 4 * δ) : columnCut δ t = 1 := by
  refine smoothTransition.one_of_one_le ?_
  have : (t / (4 * δ)) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos (by linarith [hx.pos] : (0 : ℝ) < 4 * δ),
      div_le_one (by linarith [hx.pos])]
    exact h
  linarith

lemma columnCut_eq_zero {t : ℝ} (h : 6 * δ ≤ |t|) : columnCut δ t = 0 := by
  refine smoothTransition.zero_of_nonpos ?_
  have : (3 / 2 : ℝ) ^ 2 ≤ |t / (4 * δ)| ^ 2 := by
    refine pow_le_pow_left₀ (by norm_num) ?_ 2
    rw [abs_div, abs_of_pos (by linarith [hx.pos] : (0 : ℝ) < 4 * δ),
      le_div_iff₀ (by linarith [hx.pos])]
    linarith
  rw [sq_abs] at this
  linarith

lemma abs_crossShift_le (up : Bool) (u y : ℝ) : |crossShift up δ x u y| ≤ 1 / 16 := by
  refine le_trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    (le_trans (le_abs_self _) (hx.abs_upperBumps_le (!up) y))
  rw [abs_mul, abs_of_nonneg (crossBump_mem _ _ _).1, abs_of_nonneg (columnCut_mem _ _).1]
  exact mul_le_of_le_one_right (crossBump_mem _ _ _).1 (columnCut_mem _ _).2

lemma crossShift_supp (up : Bool) {u y : ℝ} (h : crossShift up δ x u y ≠ 0) :
    |u| ≤ 1 / 2 ∧ |y| ≤ 1 / 2 := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hb, hc⟩ := mul_ne_zero_iff.1 hj
  have hu : |u - x j| < 6 * δ := not_le.1 fun h => hc (hx.columnCut_eq_zero h)
  have hy : |y - boolSign (!up) * crossLevel (x j)| < δ / 2 :=
    not_le.1 fun h => hb (crossBump_eq_zero hx.pos h)
  obtain ⟨a₁, a₂⟩ := hx.mem j
  obtain ⟨b₁, b₂⟩ := hx.crossLevel_mem j
  have hs := hx.small
  have hu' := abs_sub_abs_le_abs_sub u (x j)
  have hy' := abs_sub_abs_le_abs_sub y (boolSign (!up) * crossLevel (x j))
  rw [abs_mul, abs_boolSign, one_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ crossLevel _)] at hy'
  rw [abs_of_nonpos a₂.le] at hu'
  exact ⟨by linarith, by linarith⟩

/-- The raising takes the lifted zigzag to the zigzag. -/
lemma crossShift_zigPos (up : Bool) (y : ℝ) :
    crossShift up δ x (zigPos y) y = upperBumps (!up) δ x y := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hy : δ / 2 ≤ |y - boolSign (!up) * crossLevel (x j)|
  · simp [crossBump_eq_zero hx.pos hy]
  push Not at hy
  have hy' : |y - boolSign (j, !up).2 * crossLevel (x (j, !up).1)| < 2 * δ := by
    show |_| < _; linarith [hx.pos]
  rw [hx.zigPos_near hy', hx.columnCut_eq_one, mul_one]
  rw [add_sub_cancel_left, abs_mul, abs_mul, abs_boolSign]
  norm_num
  linarith [hx.pos]

lemma crossShift_column (up : Bool) (j : Fin m) (y : ℝ) :
    crossShift up δ x (x j) y = crossBump δ (boolSign (!up) * crossLevel (x j)) y := by
  rw [crossShift, Finset.sum_eq_single j (fun i _ hi => ?_) (by simp), sub_self,
    hx.columnCut_eq_one (by simp [hx.pos.le]), mul_one]
  rw [hx.columnCut_eq_zero (by linarith [hx.abs_sub_gap (Ne.symm hi), hx.pos]), mul_zero]

lemma raised_lifted (up : Bool) :
    (fun q : Space × Space => (q.1 + crossShift up δ x (q.1 0) (q.1 1) • vertical, q.2)) ''
      (graphSet (zigLifted up δ x) ∪ lineSet (Finset.univ.image x)) = zigSet up δ x := by
  ext q
  constructor
  · rintro ⟨p, hp | hp, rfl⟩
    · refine .inl ⟨by simpa [vertical, zigLifted, zigPath] using hp.1, ?_, hp.2.2⟩
      simp [vertical, hp.1, hp.2.1, zigLifted, zigPath, hx.crossShift_zigPos]
    · obtain ⟨u, hu, hp⟩ := mem_lineSet.1 hp
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
      refine .inr (mem_iUnion.2 ⟨j, by simpa [vertical, columnPath] using hp.1, ?_, hp.2.2⟩)
      simp [vertical, hp.1, hp.2.1, columnPath, hx.crossShift_column]
  · rintro (hq | hq)
    · refine ⟨(!₂[q.1 0, q.1 1, (zigLifted up δ x (q.1 1)).2], q.2),
        .inl ⟨hq.1, rfl, hq.2.2⟩, Prod.ext ?_ rfl⟩
      ext i
      fin_cases i <;> simp [vertical, hq.1, hq.2.1, zigLifted, zigPath, hx.crossShift_zigPos]
    · obtain ⟨j, hq⟩ := mem_iUnion.1 hq
      refine ⟨(!₂[q.1 0, q.1 1, 0], q.2), .inr ⟨?_, rfl, hq.2.2⟩, Prod.ext ?_ rfl⟩
      · simp [hq.1, columnPath]
      ext i
      fin_cases i <;> simp [vertical, hq.1, hq.2.1, columnPath, hx.crossShift_column]

end IsRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : ManifoldOrientation I M} {φ : Space → M}
  {C : Set (TangentBundle I M)} {L₀ W : FramedLink I M} {δ : ℝ} {x : Fin m → ℝ}

/-- **The zigzag.** A strand that winds round straight strands is isotopic to the flat zigzag. -/
theorem IsRow.exists_isIsotopic_zigSet (hx : IsRow δ x) (up : Bool)
    (hφ : IsPositiveEmbedding o φ)
    (h₀ : HoldsInBox φ C (axisSet ∪ lineSet (Finset.univ.image x)) L₀)
    (hW : HoldsInBox φ C (graphSet (excursion (boolSign up) (-1 / 16) 4) ∪
      lineSet (Finset.univ.image x)) W) :
    ∃ W', W.IsIsotopic W' ∧ HoldsInBox φ C (zigSet up δ x) W' := by
  have hS : IsStrand φ C (lineSet (Finset.univ.image x)) L₀ :=
    ⟨hφ.1, hφ.2.1, hφ.bijective_mfderiv, h₀, isClosed_image_fst_lineSet _, fun σ h =>
      hx.notMem_zero (by simpa [axis] using (mem_image_fst_lineSet.1 h).1)⟩
  obtain ⟨W₁, h₁⟩ := hS.exists_holds_path (hx.isPath_zigLifted up) isFrame_vertical
    (fun _ => by simp) fun y => by
      simpa [blend_eq_one_right le_rfl] using hx.blend_notMem_lineSet up 1 y
  have hiso₁ : W.IsIsotopic W₁ := hS.isIsotopic_paths (isPath_excursion up)
    (hx.isPath_zigLifted up) isFrame_vertical isFrame_vertical (fun s y => by simp)
    (fun s y _ => hx.blend_notMem_lineSet up s y)
    (by rwa [framedGraph_vertical]) h₁
  rw [framedGraph_vertical] at h₁
  obtain ⟨W', hiso₂, h₂⟩ := h₁.exists_isIsotopic_shift hφ (IsRow.contDiff_crossShift up)
    (hx.abs_crossShift_le up) (fun u y => hx.crossShift_supp up) fun q hq => by
      rcases hq with hq | hq
      · refine ⟨?_, hq.2.2⟩
        rw [hq.2.1]
        refine lt_of_le_of_lt (abs_sub _ _) ?_
        linarith [hx.abs_upperBumps_le up (q.1 1), hx.abs_upperBumps_le (!up) (q.1 1)]
      · exact ⟨by rw [hq.2.1]; norm_num, hq.2.2⟩
  exact ⟨W', hiso₁.trans _ _ _ hiso₂, hx.raised_lifted up ▸ h₂⟩

end Canon.Skein.Encircling

end
