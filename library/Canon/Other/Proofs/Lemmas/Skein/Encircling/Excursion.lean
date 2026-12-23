import Canon.Other.Proofs.Lemmas.Skein.Encircling.Crossing
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Profile

/-!
# An excursion round one strand

The excursion is a path in the plane that leaves the origin, passes the strand at `m` over or
under, turns back and passes it on the other side. When both crossings are resolved it becomes two
paths: one that stops short of the strand, and a bulge of the strand itself.
-/

noncomputable section

open Set Function Real
open scoped ContDiff

namespace Canon.Skein.Encircling

open LineKink (signum)

/-- The absolute height, smoothed near zero. -/
def bendRadius (y : ℝ) : ℝ := smoothingWidth (64 * y) / 64

lemma abs_le_bendRadius (y : ℝ) : |y| ≤ bendRadius y := by
  have := abs_le_smoothingWidth (64 * y)
  rw [abs_mul] at this
  norm_num at this
  rw [bendRadius]; linarith

lemma bendRadius_le (y : ℝ) : bendRadius y ≤ |y| + 1 / 128 := by
  have := smoothingWidth_le_abs_add (64 * y)
  rw [abs_mul] at this
  norm_num at this
  rw [bendRadius]; linarith

lemma bendRadius_eq_abs {y : ℝ} (hy : 1 / 128 ≤ |y|) : bendRadius y = |y| := by
  rw [bendRadius, smoothingWidth_of_half_le_abs (by rw [abs_mul]; norm_num; linarith), abs_mul]
  norm_num

lemma contDiff_bendRadius : ContDiff ℝ ∞ bendRadius :=
  (contDiff_smoothingWidth.comp (contDiff_const.mul contDiff_id)).div_const _

/-- The signed time to the crossings, in units of the width of their boxes. -/
def crossTime (y : ℝ) : ℝ := (bendRadius y - 1 / 12) * 128

lemma contDiff_crossTime : ContDiff ℝ ∞ crossTime :=
  (contDiff_bendRadius.sub contDiff_const).mul contDiff_const

/-- The cut off of the excursion. -/
def outCut (y : ℝ) : ℝ := smoothTransition (48 * (bendRadius y - 5 / 48))

/-- The cut off of the heights. -/
def liftCut (y : ℝ) : ℝ := smoothTransition (16 * (bendRadius y - 1 / 8))

lemma contDiff_outCut : ContDiff ℝ ∞ outCut :=
  smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_bendRadius.sub contDiff_const))

lemma contDiff_liftCut : ContDiff ℝ ∞ liftCut :=
  smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_bendRadius.sub contDiff_const))

lemma outCut_eq_zero {y : ℝ} (h : bendRadius y ≤ 5 / 48) : outCut y = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

lemma liftCut_eq_zero {y : ℝ} (h : bendRadius y ≤ 1 / 8) : liftCut y = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

lemma outCut_eq_one {y : ℝ} (h : 1 / 8 ≤ |y|) : outCut y = 1 :=
  smoothTransition.one_of_one_le (by linarith [abs_le_bendRadius y])

lemma liftCut_eq_one {y : ℝ} (h : 3 / 16 ≤ |y|) : liftCut y = 1 :=
  smoothTransition.one_of_one_le (by linarith [abs_le_bendRadius y])

/-- The smoothed side on which the excursion is, for the sign `ν`. -/
def side (ν y : ℝ) : ℝ := signum (128 * ν * y)

lemma contDiff_side (ν : ℝ) : ContDiff ℝ ∞ (side ν) :=
  LineKink.contDiff_signum.comp (contDiff_const.mul contDiff_id)

lemma abs_side_le (ν y : ℝ) : |side ν y| ≤ 1 := by
  rw [side, abs_le]
  have h := LineKink.signum_le_one (-(128 * ν * y))
  rw [LineKink.signum_neg] at h
  exact ⟨by linarith, LineKink.signum_le_one _⟩

lemma side_eq_one {ν y : ℝ} (h : 1 ≤ 128 * ν * y) : side ν y = 1 := LineKink.signum_of_one_le h

lemma side_eq_neg_one {ν y : ℝ} (h : 128 * ν * y ≤ -1) : side ν y = -1 := by
  rw [side, ← neg_neg (128 * ν * y), LineKink.signum_neg, LineKink.signum_of_one_le (by linarith)]

/-- The bump of one of the two arcs at a crossing. -/
def arcBump (σ y : ℝ) : ℝ := bend (((crossTime y + σ * smoothingWidth (crossTime y)) / 2) ^ 2)

lemma contDiff_arcBump (σ : ℝ) : ContDiff ℝ ∞ (arcBump σ) :=
  contDiff_bend.comp (((contDiff_crossTime.add
    (contDiff_const.mul (contDiff_smoothingWidth.comp contDiff_crossTime))).div_const _).pow 2)

lemma arcBump_mem (σ y : ℝ) : arcBump σ y ∈ Icc (0 : ℝ) (1 / 16) := ⟨bend_nonneg _, bend_le _⟩

/-- The position of one of the two arcs at a crossing, in units of the width of its box. -/
def arcShift (σ y : ℝ) : ℝ := (crossTime y + σ * smoothingWidth (crossTime y)) / 2

lemma contDiff_arcShift (σ : ℝ) : ContDiff ℝ ∞ (arcShift σ) :=
  (contDiff_crossTime.add
    (contDiff_const.mul (contDiff_smoothingWidth.comp contDiff_crossTime))).div_const _

lemma arcShift_one_nonneg (y : ℝ) : 0 ≤ arcShift 1 y := by
  have := abs_le.1 (abs_le_smoothingWidth (crossTime y))
  rw [arcShift]; linarith

lemma arcShift_neg_one_nonpos (y : ℝ) : arcShift (-1) y ≤ 0 := by
  have := abs_le.1 (abs_le_smoothingWidth (crossTime y))
  rw [arcShift]; linarith

lemma arcShift_lt (y : ℝ) : arcShift (-1) y < arcShift 1 y := by
  have := smoothingWidth_pos (crossTime y)
  rw [arcShift, arcShift]; linarith

lemma arcs_of_le {y : ℝ} (h : crossTime y ≤ -(1 / 2)) : arcShift 1 y = 0 ∧
    arcShift (-1) y = crossTime y ∧ arcBump 1 y = 1 / 16 ∧ arcBump (-1) y = 0 := by
  have e : smoothingWidth (crossTime y) = -crossTime y := by
    rw [smoothingWidth_of_half_le_abs (by rw [abs_of_nonpos] <;> linarith),
      abs_of_nonpos (by linarith)]
  refine ⟨by rw [arcShift, e]; ring, by rw [arcShift, e]; ring, ?_, ?_⟩
  · rw [arcBump, e]; simp [bend, smoothTransition.one_of_one_le]
  · rw [arcBump, e]; exact bend_eq_zero (by nlinarith)

lemma arcs_of_ge {y : ℝ} (h : 1 / 2 ≤ crossTime y) : arcShift 1 y = crossTime y ∧
    arcShift (-1) y = 0 ∧ arcBump 1 y = 0 ∧ arcBump (-1) y = 1 / 16 := by
  have e : smoothingWidth (crossTime y) = crossTime y := by
    rw [smoothingWidth_of_half_le_abs (h.trans (le_abs_self _)), abs_of_nonneg (by linarith)]
  refine ⟨by rw [arcShift, e]; ring, by rw [arcShift, e]; ring, ?_, ?_⟩
  · rw [arcBump, e]; exact bend_eq_zero (by nlinarith)
  · rw [arcBump, e]; simp [bend, smoothTransition.one_of_one_le]

/-- The excursion round the strand at `m`, of slope `κ`, for the sign `ν`. -/
def excursion (ν m κ y : ℝ) : ℝ × ℝ :=
  ((1 - outCut y) * (m + κ * (bendRadius y - 1 / 12)), (1 - liftCut y) * (side ν y / 16))

/-- The resolved excursion, which stops short of the strand. -/
def shortened (ν m κ y : ℝ) : ℝ × ℝ :=
  ((1 - outCut y) * (m + κ / 128 * arcShift 1 y),
    (1 - liftCut y) * ((1 + side ν y) / 2 * (1 / 16 - arcBump 1 y) -
      (1 - side ν y) / 2 * arcBump (-1) y))

/-- The bulge left in the strand at `m`. -/
def bulge (ν m κ y : ℝ) : ℝ × ℝ :=
  (m + κ / 128 * arcShift (-1) y,
    (1 + side ν y) / 2 * (1 / 16 - arcBump (-1) y) - (1 - side ν y) / 2 * arcBump 1 y)

/-- The resolved excursion moved clear of the strand, at the heights of the excursion. -/
def retreat (ν m κ y : ℝ) : ℝ × ℝ :=
  ((1 - outCut y) * (m + κ / 128 * arcShift 1 y + κ), (excursion ν m κ y).2)

variable {ν m κ y : ℝ}

lemma shortened_bulge_of_ge (h : 1 / 2 ≤ crossTime y) :
    shortened ν m κ y = excursion ν m κ y ∧ bulge ν m κ y = (m, 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := arcs_of_ge h
  simp only [shortened, excursion, bulge, h1, h2, h3, h4]
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · show _ * _ = _ * _
    rw [crossTime]; ring
  · show _ * _ = _ * _
    ring
  · show _ + _ = m
    ring
  · show _ - _ = (0 : ℝ)
    ring

lemma bendRadius_lt_of_le (h : crossTime y ≤ -(1 / 2)) : bendRadius y < 1 / 12 := by
  rw [crossTime] at h; linarith

lemma shortened_bulge_of_le (h : crossTime y ≤ -(1 / 2)) :
    shortened ν m κ y = (m, 0) ∧ bulge ν m κ y = excursion ν m κ y := by
  obtain ⟨h1, h2, h3, h4⟩ := arcs_of_le h
  have hr := bendRadius_lt_of_le h
  simp only [shortened, excursion, bulge, h1, h2, h3, h4, outCut_eq_zero (by linarith :
    bendRadius y ≤ 5 / 48), liftCut_eq_zero (by linarith : bendRadius y ≤ 1 / 8)]
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · show _ * _ = m
    ring
  · show _ * _ = (0 : ℝ)
    ring
  · show _ + _ = _ * _
    rw [crossTime]; ring
  · show _ - _ = _ * _
    ring

lemma contDiff_excursion : ContDiff ℝ ∞ (excursion ν m κ) :=
  ((contDiff_const.sub contDiff_outCut).mul
    (contDiff_const.add (contDiff_const.mul (contDiff_bendRadius.sub contDiff_const)))).prodMk
    ((contDiff_const.sub contDiff_liftCut).mul ((contDiff_side ν).div_const _))

lemma contDiff_shortened : ContDiff ℝ ∞ (shortened ν m κ) :=
  ((contDiff_const.sub contDiff_outCut).mul
    (contDiff_const.add (contDiff_const.mul (contDiff_arcShift 1)))).prodMk
    ((contDiff_const.sub contDiff_liftCut).mul
      ((((contDiff_const.add (contDiff_side ν)).div_const _).mul
        (contDiff_const.sub (contDiff_arcBump 1))).sub
        (((contDiff_const.sub (contDiff_side ν)).div_const _).mul (contDiff_arcBump (-1)))))

lemma contDiff_bulge : ContDiff ℝ ∞ (bulge ν m κ) :=
  (contDiff_const.add (contDiff_const.mul (contDiff_arcShift (-1)))).prodMk
    ((((contDiff_const.add (contDiff_side ν)).div_const _).mul
      (contDiff_const.sub (contDiff_arcBump (-1)))).sub
      (((contDiff_const.sub (contDiff_side ν)).div_const _).mul (contDiff_arcBump 1)))

lemma contDiff_retreat : ContDiff ℝ ∞ (retreat ν m κ) :=
  ((contDiff_const.sub contDiff_outCut).mul ((contDiff_const.add
    (contDiff_const.mul (contDiff_arcShift 1))).add contDiff_const)).prodMk
    ((contDiff_snd.comp contDiff_excursion))

/-- The side of a crossing: one at the later crossing when `ν` is one. -/
lemma side_at_crossing {τ : ℝ} (hν : ν = 1 ∨ ν = -1) (hτ : τ = 1 ∨ τ = -1)
    (hy : |y - τ / 12| < 1 / 64) : bendRadius y = τ * y ∧ outCut y = 0 ∧ liftCut y = 0 ∧
      side ν y = ν * τ := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hy
  have hr : bendRadius y = τ * y := by
    rcases hτ with rfl | rfl <;>
    · rw [bendRadius_eq_abs (le_abs.2 (by first | exact .inl (by linarith) |
        exact .inr (by linarith)))]
      first
        | rw [abs_of_nonneg (by linarith), one_mul]
        | rw [abs_of_nonpos (by linarith), neg_one_mul]
  refine ⟨hr, outCut_eq_zero ?_, liftCut_eq_zero ?_, ?_⟩
  · rw [hr]; rcases hτ with rfl | rfl <;> linarith
  · rw [hr]; rcases hτ with rfl | rfl <;> linarith
  · rcases hν with rfl | rfl <;> rcases hτ with rfl | rfl <;> norm_num <;>
      first
        | exact side_eq_one (by linarith)
        | exact side_eq_neg_one (by linarith)

/-- At a crossing the excursion is the slanted strand and the resolved paths are the two arcs. -/
lemma paths_at_crossing {τ : ℝ} {over : Bool} (hν : ν = 1 ∨ ν = -1) (hτ : τ = 1 ∨ τ = -1)
    (hover : over = true ↔ ν = τ) (hy : |y - τ / 12| < 1 / 64) :
    excursion ν m κ y = slantPath over (τ * κ) m (τ / 12) y ∧
      arcPath over (τ * κ) (1 / 128) m (τ / 12) τ y = shortened ν m κ y ∧
      arcPath over (τ * κ) (1 / 128) m (τ / 12) (-τ) y = bulge ν m κ y := by
  obtain ⟨hr, ho, hl, hs⟩ := side_at_crossing hν hτ hy
  have hpos : crossingPos (1 / 128) (τ / 12) y = τ * crossTime y := by
    rw [crossingPos, crossTime, hr]
    rcases hτ with rfl | rfl <;> ring
  have harc : ∀ t, smoothingWidth (τ * t) = smoothingWidth t := fun t => by
    rcases hτ with rfl | rfl <;> simp [smoothingWidth]
  have hsq : ∀ u, (τ * u) ^ 2 = u ^ 2 := fun u => by rcases hτ with rfl | rfl <;> ring
  have hb : ∀ σ, bend (((τ * crossTime y + τ * σ * smoothingWidth (crossTime y)) / 2) ^ 2) =
      arcBump σ y := fun σ => by
    rw [arcBump, ← hsq ((crossTime y + σ * smoothingWidth (crossTime y)) / 2)]
    congr 2; ring
  have hx : ∀ σ, τ * κ * (1 / 128) * ((τ * crossTime y + τ * σ * smoothingWidth (crossTime y)) / 2)
      =
      κ / 128 * arcShift σ y := fun σ => by
    rw [arcShift]; rcases hτ with rfl | rfl <;> ring
  have h1 := hb 1; have h1' := hb (-1)
  have hx1 := hx 1; have hx1' := hx (-1)
  simp only [mul_one] at h1 h1' hx1 hx1'
  rw [show τ * -1 = -τ from mul_neg_one τ] at h1' hx1'
  cases over
  · have hντ : ν * τ = -1 := by
      rcases hν with rfl | rfl <;> rcases hτ with rfl | rfl <;> simp at hover ⊢
    refine ⟨?_, ?_, ?_⟩
    · simp only [excursion, slantPath, slantHeight, ho, hl, hs, hντ, hr, Bool.false_eq_true,
        if_false, sub_zero, one_mul]
      refine Prod.ext ?_ ?_
      · show m + κ * (τ * y - 1 / 12) = m + τ * κ * (y - τ / 12)
        rcases hτ with rfl | rfl <;> ring
      · show (-1 : ℝ) / 16 = -(1 / 16)
        norm_num
    · simp only [arcPath, shortened, upperHeight, hpos, harc, hs, hντ, ho, hl, Bool.false_eq_true,
        if_false, h1', hx1]
      ring_nf
    · simp only [arcPath, bulge, upperHeight, hpos, harc, hs, hντ, Bool.false_eq_true, if_false,
        neg_neg, h1, hx1']
      ring_nf
  · have hντ : ν * τ = 1 := by
      rw [hover.1 rfl]; rcases hτ with rfl | rfl <;> norm_num
    refine ⟨?_, ?_, ?_⟩
    · simp only [excursion, slantPath, slantHeight, ho, hl, hs, hντ, hr, if_true, sub_zero,
        one_mul]
      refine Prod.ext ?_ ?_
      · show m + κ * (τ * y - 1 / 12) = m + τ * κ * (y - τ / 12)
        rcases hτ with rfl | rfl <;> ring
      · rfl
    · simp only [arcPath, shortened, upperHeight, hpos, harc, hs, hντ, ho, hl, if_true, h1, hx1]
      ring_nf
    · simp only [arcPath, bulge, upperHeight, hpos, harc, hs, hντ, if_true, h1', hx1']
      ring_nf

end Canon.Skein.Encircling
