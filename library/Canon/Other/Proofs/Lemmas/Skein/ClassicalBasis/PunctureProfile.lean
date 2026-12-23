import Canon.Other.Proofs.Lemmas.Skein.LocalModel.BendProfile
import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc
import Canon.Other.Proofs.Skein.Marked.Relations

/-!
# The profiles of resolved strands round a puncture

In polar coordinates about a puncture the smoothings of the crossings of equally spaced rays with
a circle are written with one profile: the first coordinate of an arc of a smoothing as a function
of the sum of its coordinates. A ray that turns onto the circle and leaves it by the next ray, or
returns along it, has as angle the difference of two such profiles.
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Canon.MarkedSurface

/-- The first coordinate of the arc of a smoothing in the fourth quadrant, as a function of the
sum of the two coordinates. -/
def turnProfile (x : ℝ) : ℝ := (Skein.smoothingWidth x + x) / 2

lemma contDiff_turnProfile : ContDiff ℝ ∞ turnProfile :=
  (Skein.contDiff_smoothingWidth.add contDiff_id).div_const _

lemma turnProfile_neg (x : ℝ) : turnProfile (-x) = turnProfile x - x := by
  simp only [turnProfile, Skein.smoothingWidth, neg_sq]
  ring

lemma abs_le_smoothingWidth (x : ℝ) : |x| ≤ Skein.smoothingWidth x := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [Skein.bend_nonneg (x ^ 2)])

lemma turnProfile_nonneg (x : ℝ) : 0 ≤ turnProfile x := by
  have := abs_le_smoothingWidth x
  unfold turnProfile
  linarith [neg_abs_le x]

lemma le_turnProfile (x : ℝ) : x ≤ turnProfile x := by
  have := abs_le_smoothingWidth x
  unfold turnProfile
  linarith [le_abs_self x]

lemma turnProfile_eq_zero {x : ℝ} (h : x ≤ -(1 / 2)) : turnProfile x = 0 := by
  rw [turnProfile, Skein.smoothingWidth_of_half_le_abs (by linarith [neg_le_abs x]),
    abs_of_nonpos (by linarith)]
  ring

lemma turnProfile_eq_self {x : ℝ} (h : 1 / 2 ≤ x) : turnProfile x = x := by
  rw [turnProfile, Skein.smoothingWidth_of_half_le_abs (by linarith [le_abs_self x]),
    abs_of_nonneg (by linarith)]
  ring

lemma turnProfile_pos {x : ℝ} (h : 0 ≤ x) : 0 < turnProfile x := by
  unfold turnProfile
  linarith [Skein.smoothingWidth_pos x]

lemma turnProfile_lt_one {x : ℝ} (h : x < 1) : turnProfile x < 1 := by
  rcases le_or_gt x (-(1 / 2)) with hx | hx
  · rw [turnProfile_eq_zero hx]
    norm_num
  rcases le_or_gt (1 / 2) x with hx' | hx'
  · rwa [turnProfile_eq_self hx']
  · have hg : Skein.smoothingWidth x ≤ 1 := by
      rw [Skein.smoothingWidth, Real.sqrt_le_one]
      nlinarith [Skein.bend_le (x ^ 2)]
    unfold turnProfile
    linarith

/-- The two arcs of the first smoothing in the square. -/
lemma mem_smoothingShapeA_inter_modelSquare_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ smoothingShapeA ∩ modelSquare ↔ ∃ x ∈ Ioo (-1 : ℝ) 1,
      (p 0 = turnProfile x ∧ p 1 = -turnProfile (-x)) ∨
      (p 0 = -turnProfile x ∧ p 1 = turnProfile (-x)) := by
  constructor
  · rintro ⟨hp, hq⟩
    have h0 := abs_lt.1 (hq 0)
    have h1 := abs_lt.1 (hq 1)
    have hd : (p 0 - p 1) ^ 2 = Skein.smoothingWidth (p 0 + p 1) ^ 2 := by
      rw [Skein.sq_smoothingWidth]
      have : p 0 * p 1 = -Skein.bend ((p 0 + p 1) ^ 2) := hp
      linear_combination -4 * this
    have key : ∀ a b : ℝ, a ∈ Ioo (-1) 1 → b ∈ Ioo (-1) 1 →
        a - b = Skein.smoothingWidth (a + b) →
        a + b ∈ Ioo (-1 : ℝ) 1 ∧ a = turnProfile (a + b) ∧ b = -turnProfile (-(a + b)) := by
      intro a b ha hb h
      have hU : a = turnProfile (a + b) := by unfold turnProfile; linarith
      refine ⟨⟨?_, ?_⟩, hU, by rw [turnProfile_neg]; linarith⟩
      · by_contra hle
        rw [turnProfile_eq_zero (by linarith)] at hU
        linarith [hb.1]
      · by_contra hle
        rw [turnProfile_eq_self (by linarith)] at hU
        linarith [ha.2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hd with h | h
    · obtain ⟨hx, ha, hb⟩ := key _ _ h0 h1 h
      exact ⟨_, hx, .inl ⟨ha, hb⟩⟩
    · obtain ⟨hx, ha, hb⟩ := key (-p 0) (-p 1) ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ (by
          rw [show -p 0 + -p 1 = -(p 0 + p 1) by ring]
          simp only [Skein.smoothingWidth, neg_sq] at h ⊢
          linarith)
      exact ⟨_, hx, .inr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨x, hx, h⟩
    have hu := turnProfile_lt_one hx.2
    have hv := turnProfile_lt_one (x := -x) (by linarith [hx.1])
    have h0 := turnProfile_nonneg x
    have h1 := turnProfile_nonneg (-x)
    refine ⟨?_, fun i => ?_⟩
    · show p 0 * p 1 = -Skein.bend ((p 0 + p 1) ^ 2)
      have hg := Skein.sq_smoothingWidth x
      have hprod : turnProfile x * turnProfile (-x) = Skein.bend (x ^ 2) := by
        rw [turnProfile_neg, turnProfile]
        linear_combination hg / 4
      have hsum : (p 0 + p 1) ^ 2 = x ^ 2 := by
        rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b, turnProfile_neg] <;> ring
      rw [hsum]
      rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> linarith
    · fin_cases i <;> rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b, abs_lt] <;>
        constructor <;> linarith

/-- The second smoothing is the mirror image of the first. -/
lemma mem_smoothingShapeB_inter_modelSquare_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ smoothingShapeB ∩ modelSquare ↔ ∃ x ∈ Ioo (-1 : ℝ) 1,
      (p 0 = -turnProfile x ∧ p 1 = -turnProfile (-x)) ∨
      (p 0 = turnProfile x ∧ p 1 = turnProfile (-x)) := by
  set q : EuclideanSpace ℝ (Fin 2) := Canon.planePoint (-p 0) (p 1)
  have hq : q ∈ smoothingShapeA ∩ modelSquare ↔ p ∈ smoothingShapeB ∩ modelSquare := by
    refine and_congr ?_ ?_
    · show q 0 * q 1 = -Skein.bend ((q 0 + q 1) ^ 2) ↔ p 0 * p 1 = Skein.bend ((p 0 - p 1) ^ 2)
      have hsq : (q 0 + q 1) ^ 2 = (p 0 - p 1) ^ 2 := by simp [q, Canon.planePoint]; ring
      rw [hsq]
      simp [q, Canon.planePoint]
    · exact forall_congr' fun i => by fin_cases i <;> simp [q, Canon.planePoint]
  rw [← hq, mem_smoothingShapeA_inter_modelSquare_iff]
  simp [q, Canon.planePoint, neg_eq_iff_eq_neg]

/-- The angle along a strand that turns from a ray onto the circle and leaves it by the ray at the
angle `a`, with corners of size `η`. -/
def twistAngle (η a τ : ℝ) : ℝ := η * turnProfile (τ / η) - η * turnProfile ((τ - a) / η)

/-- The radius along a strand that turns from a ray onto the circle of radius `ε` and back along
the ray at the angle `a`. -/
def loopRadius (ε η a τ : ℝ) : ℝ :=
  ε - η * turnProfile (-(τ / η)) - η * turnProfile ((τ - a) / η)

variable {η a ε τ : ℝ} (hη : 0 < η) (ha : 2 * η ≤ a)

lemma contDiff_twistAngle : ContDiff ℝ ∞ (twistAngle η a) :=
  (contDiff_const.mul (contDiff_turnProfile.comp (contDiff_id.div_const η))).sub
    (contDiff_const.mul (contDiff_turnProfile.comp ((contDiff_id.sub contDiff_const).div_const η)))

lemma continuous_loopRadius : Continuous (loopRadius ε η a) :=
  (continuous_const.sub (continuous_const.mul (contDiff_turnProfile.continuous.comp
    (continuous_id.div_const η).neg))).sub (continuous_const.mul
      (contDiff_turnProfile.continuous.comp ((continuous_id.sub continuous_const).div_const η)))

include hη ha

/-- Up to the middle the angle is a single profile. -/
lemma twistAngle_of_le (h : τ ≤ a / 2) : twistAngle η a τ = η * turnProfile (τ / η) := by
  rw [twistAngle, turnProfile_eq_zero (x := (τ - a) / η) (by
    rw [div_le_iff₀ hη]; linarith), mul_zero, sub_zero]

/-- From the middle on the angle is `a` less a single profile. -/
lemma twistAngle_of_ge (h : a / 2 ≤ τ) :
    twistAngle η a τ = a - η * turnProfile ((a - τ) / η) := by
  rw [twistAngle, turnProfile_eq_self (x := τ / η) (by rw [le_div_iff₀ hη]; linarith),
    show (a - τ) / η = -((τ - a) / η) by ring, turnProfile_neg]
  field_simp
  ring

lemma twistAngle_eq_zero (h : τ ≤ -(η / 2)) : twistAngle η a τ = 0 := by
  rw [twistAngle_of_le hη ha (by linarith), turnProfile_eq_zero, mul_zero]
  rw [div_le_iff₀ hη]; linarith

omit ha in
lemma twistAngle_eq_self (h : η / 2 ≤ τ) (h' : τ ≤ a - η / 2) : twistAngle η a τ = τ := by
  rw [twistAngle, turnProfile_eq_self (x := τ / η) (by rw [le_div_iff₀ hη]; linarith),
    turnProfile_eq_zero (x := (τ - a) / η) (by rw [div_le_iff₀ hη]; linarith)]
  field_simp
  ring

lemma twistAngle_eq_right (h : a + η / 2 ≤ τ) : twistAngle η a τ = a := by
  rw [twistAngle_of_ge hη ha (by linarith), turnProfile_eq_zero, mul_zero, sub_zero]
  rw [div_le_iff₀ hη]; linarith

/-- The angle stays between the two rays. -/
lemma twistAngle_mem_Icc : twistAngle η a τ ∈ Icc 0 a := by
  rcases le_total τ (a / 2) with h | h
  · rw [twistAngle_of_le hη ha h]
    refine ⟨mul_nonneg hη.le (turnProfile_nonneg _), ?_⟩
    rcases le_or_gt (1 / 2) (τ / η) with h' | h'
    · rw [turnProfile_eq_self h', mul_div_cancel₀ _ hη.ne']
      linarith
    · nlinarith [turnProfile_lt_one (x := τ / η) (by linarith)]
  · rw [twistAngle_of_ge hη ha h]
    refine ⟨?_, by linarith [mul_nonneg hη.le (turnProfile_nonneg ((a - τ) / η))]⟩
    rcases le_or_gt (1 / 2) ((a - τ) / η) with h' | h'
    · rw [turnProfile_eq_self h', mul_div_cancel₀ _ hη.ne']
      linarith
    · nlinarith [turnProfile_lt_one (x := (a - τ) / η) (by linarith)]

/-- Where the angle is that of the first ray the strand is inside the circle. -/
lemma neg_of_twistAngle_eq_zero (h : twistAngle η a τ = 0) : τ < 0 := by
  by_contra h0
  rcases le_total τ (a / 2) with hl | hl
  · rw [twistAngle_of_le hη ha hl] at h
    exact (mul_pos hη (turnProfile_pos (div_nonneg (not_lt.1 h0) hη.le))).ne' h
  · rw [twistAngle_of_ge hη ha hl] at h
    rcases le_or_gt (1 / 2) ((a - τ) / η) with h' | h'
    · rw [turnProfile_eq_self h', mul_div_cancel₀ _ hη.ne'] at h
      linarith
    · nlinarith [turnProfile_lt_one (x := (a - τ) / η) (by linarith)]

/-- Where the angle is that of the second ray the parameter is past it. -/
lemma lt_of_twistAngle_eq_right (h : twistAngle η a τ = a) : a < τ := by
  by_contra h0
  rcases le_total τ (a / 2) with hl | hl
  · rw [twistAngle_of_le hη ha hl] at h
    rcases le_or_gt (1 / 2) (τ / η) with h' | h'
    · rw [turnProfile_eq_self h', mul_div_cancel₀ _ hη.ne'] at h
      linarith
    · nlinarith [turnProfile_lt_one (x := τ / η) (by linarith)]
  · rw [twistAngle_of_ge hη ha hl] at h
    nlinarith [mul_pos hη (turnProfile_pos (div_nonneg (sub_nonneg.2 (not_lt.1 h0)) hη.le))]

omit ha in
/-- The loop stays inside the circle. -/
lemma loopRadius_le : loopRadius ε η a τ ≤ ε := by
  unfold loopRadius
  nlinarith [mul_nonneg hη.le (turnProfile_nonneg (-(τ / η))),
    mul_nonneg hη.le (turnProfile_nonneg ((τ - a) / η))]

/-- Up to the middle the loop is the twisted strand. -/
lemma loopRadius_of_le (h : τ ≤ a / 2) :
    loopRadius ε η a τ = ε + τ - twistAngle η a τ := by
  rw [loopRadius, twistAngle_of_le hη ha h, turnProfile_neg,
    turnProfile_eq_zero (x := (τ - a) / η) (by rw [div_le_iff₀ hη]; linarith)]
  field_simp
  ring

/-- From the middle on the loop is the mirror image of the twisted strand. -/
lemma loopRadius_of_ge (h : a / 2 ≤ τ) :
    loopRadius ε η a τ = ε - τ + twistAngle η a τ := by
  rw [loopRadius, twistAngle, turnProfile_eq_self (x := τ / η) (by
      rw [le_div_iff₀ hη]; linarith),
    turnProfile_eq_zero (x := -(τ / η)) (by rw [← neg_div, div_le_iff₀ hη]; linarith)]
  field_simp
  ring

end Canon.MarkedSurface

end
