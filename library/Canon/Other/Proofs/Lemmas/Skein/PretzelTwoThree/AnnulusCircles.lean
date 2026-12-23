import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.Annulus
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.CopyLinks
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.SpaceLink

/-!
# Concentric circles of the annulus coordinates

In the planar coordinates the circles of a constant distance in the annulus coordinates are round
circles, nested about the left puncture. Framed by vectors across them in the disc they form a link
whose class is the product of the loops round the left puncture, for the distances less than
`4 / 5`, and round both, for the others.

## Main definitions

* `Canon.PretzelTwoThree.annulusRadial`: the vector across a circle.

## Main results

* `Canon.PretzelTwoThree.range_annulusPoint`
* `Canon.PretzelTwoThree.exists_mk_radialCircles`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff
open Canon.Skein Canon.Skein.TwicePuncturedDisc

namespace Canon.PretzelTwoThree

/-- The derivative of a point in annulus coordinates in its distance. -/
def annulusRadial (U ρ : ℝ) : ℝ × ℝ :=
  Complex.equivRealProdCLM
    (-12 * Complex.exp ((2 * π * U : ℝ) * Complex.I) / (2 - annulusCoord U ρ) ^ 2)

/-- The left end on the axis of the circle of distance `ρ`. -/
def circleLeft (ρ : ℝ) : ℝ := 12 / (2 + ρ) - 8

/-- The right end on the axis of the circle of distance `ρ`. -/
def circleRight (ρ : ℝ) : ℝ := 12 / (2 - ρ) - 8

variable {ρ σ U c : ℝ} {n : ℕ}

lemma hasDerivAt_annulusPoint_radius (U : ℝ) (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (annulusPoint U) (annulusRadial U ρ) ρ := by
  have h := hasDerivAt_annulusPoint (u := fun _ => U) (r := fun x : ℝ => x) (u' := 0) (r' := 1)
    (hasDerivAt_const ρ U) (hasDerivAt_id' ρ) hρ
  simpa [annulusRadial] using h

lemma contDiff_annulusPoint_angle (c : ℝ) (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ContDiff ℝ ∞ fun t => annulusPoint (t - c) ρ := by
  have he : ContDiff ℝ ∞ fun t : ℝ => annulusCoord (t - c) ρ :=
    contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul contDiff_const).cexp
  simp only [annulusPoint, discCoordInv, div_eq_mul_inv]
  exact Complex.equivRealProdCLM.contDiff.comp
    (((contDiff_const.mul he).sub contDiff_const).mul ((contDiff_const.sub he).inv
      fun t => two_sub_annulusCoord_ne_zero hρ))

lemma contDiff_annulusRadial (c : ℝ) (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ContDiff ℝ ∞ fun t => annulusRadial (t - c) ρ := by
  have hexp : ContDiff ℝ ∞ fun t : ℝ => Complex.exp ((2 * π * (t - c) : ℝ) * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul contDiff_const).cexp
  simp only [annulusRadial, div_eq_mul_inv]
  exact Complex.equivRealProdCLM.contDiff.comp ((contDiff_const.mul hexp).mul
    (((contDiff_const.sub (contDiff_const.mul hexp)).pow 2).inv
      fun t => pow_ne_zero 2 (two_sub_annulusCoord_ne_zero hρ)))

lemma annulusCoord_add_one (U ρ : ℝ) : annulusCoord (U + 1) ρ = annulusCoord U ρ := by
  rw [annulusCoord, annulusCoord, show ((2 * π * (U + 1) : ℝ) : ℂ) * Complex.I =
    (2 * π * U : ℝ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma annulusRadial_add_one (U ρ : ℝ) : annulusRadial (U + 1) ρ = annulusRadial U ρ := by
  rw [annulusRadial, annulusRadial, annulusCoord_add_one,
    show ((2 * π * (U + 1) : ℝ) : ℂ) * Complex.I =
      (2 * π * U : ℝ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Along a circle the velocity is independent of the vector across it and of the vertical. -/
lemma linearIndependent_circle (t : ℝ) (hρ : ρ ∈ Ioo (0 : ℝ) 1) {m v : ℝ} (h : m ≠ 0 ∨ v ≠ 0) :
    LinearIndependent ℝ ![deriv (fun s => (annulusPoint (s - c) ρ, (1 / 2 : ℝ))) t,
      ((m • annulusRadial (t - c) ρ, v) : (ℝ × ℝ) × ℝ)] := by
  have hd := hasDerivAt_annulusPoint (u := fun s => s - c) (r := fun _ => ρ) (u' := 1) (r' := 0)
    ((hasDerivAt_id' t).sub_const c) (hasDerivAt_const t ρ) hρ
  rw [(hd.prodMk (hasDerivAt_const t (1 / 2 : ℝ))).deriv, LinearIndependent.pair_iff]
  set W := -12 * Complex.exp ((2 * π * (t - c) : ℝ) * Complex.I) /
    (2 - annulusCoord (t - c) ρ) ^ 2 with hW
  have hW0 : W ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
    (pow_ne_zero _ (two_sub_annulusCoord_ne_zero hρ))
  intro a b hab
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero, mul_zero, zero_add,
    annulusRadial, ← hW] at hab
  obtain ⟨h1, h2⟩ := hab
  rw [← map_smul, ← map_smul, ← map_smul, ← map_add,
    map_eq_zero_iff _ Complex.equivRealProdCLM.injective] at h1
  simp only [Complex.real_smul] at h1
  have h3 : W * (((b * m : ℝ) : ℂ) + ((a * (2 * π * ρ) : ℝ) : ℂ) * Complex.I) = 0 := by
    push_cast at h1 ⊢
    linear_combination h1
  have h4 := (mul_eq_zero.1 h3).resolve_left hW0
  simp [Complex.ext_iff, pi_ne_zero, hρ.1.ne'] at h4
  refine ⟨h4.2, ?_⟩
  rcases h with h | h
  · exact h4.1.resolve_right h
  · exact (mul_eq_zero.1 h2).resolve_right h

lemma circleLeft_lt (hρ : 0 < ρ) (h : ρ < σ) : circleLeft σ < circleLeft ρ := by
  have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 12) (by linarith : (0 : ℝ) < 2 + ρ)
    (by linarith : 2 + ρ < 2 + σ)
  simp only [circleLeft]
  linarith

lemma circleRight_lt (h : ρ < σ) (hσ : σ < 2) : circleRight ρ < circleRight σ := by
  have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 12) (by linarith : (0 : ℝ) < 2 - σ)
    (by linarith : 2 - σ < 2 - ρ)
  simp only [circleRight]
  linarith

lemma circle_ends_mem (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    circleLeft ρ ∈ Ioo (-4 : ℝ) (-2) ∧ circleRight ρ ∈ Ioo (-2 : ℝ) 4 := by
  have a := circleLeft_lt hρ.1 hρ.2
  have b := circleRight_lt hρ.2 (by norm_num)
  have a' : circleLeft ρ < -2 := by
    have h := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 12) two_pos
      (by linarith [hρ.1] : (2 : ℝ) < 2 + ρ)
    rw [circleLeft]
    linarith
  have b' : -2 < circleRight ρ := by
    have h := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 12)
      (by linarith [hρ.2] : (0 : ℝ) < 2 - ρ) (by linarith [hρ.1] : 2 - ρ < 2)
    rw [circleRight]
    linarith
  norm_num [circleLeft, circleRight] at a b ⊢
  simp only [circleLeft, circleRight] at a' b'
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- A point of the circle with given centre and radius has an angle. -/
lemma exists_circlePoint_eq {C P : ℝ} (hP : 0 < P) {x : ℝ × ℝ}
    (h : (x.1 - C) ^ 2 + x.2 ^ 2 = P ^ 2) : ∃ t, circlePoint C P t = x := by
  set z : ℂ := ⟨x.1 - C, x.2⟩ with hz
  have hn : ‖z‖ = P := (sq_eq_sq₀ (norm_nonneg _) hP.le).1 (by
    rw [Complex.sq_norm, Complex.normSq_apply, hz]; linear_combination h)
  refine ⟨z.arg / (2 * π), ?_⟩
  rw [circlePoint, mul_div_cancel₀ _ two_pi_pos.ne', ← hn, Complex.norm_mul_cos_arg,
    Complex.norm_mul_sin_arg]
  exact Prod.ext (by simp [hz]) rfl

/-- The circles of the annulus coordinates are round. -/
theorem range_annulusPoint (c : ℝ) (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    range (fun t => annulusPoint (t - c) ρ) = range
      (circlePoint ((circleLeft ρ + circleRight ρ) / 2)
        ((circleRight ρ - circleLeft ρ) / 2)) := by
  set C := (circleLeft ρ + circleRight ρ) / 2 with hC
  set P := (circleRight ρ - circleLeft ρ) / 2 with hP
  have h2 : (4 : ℝ) - ρ ^ 2 ≠ 0 := by nlinarith [hρ.1, hρ.2]
  have n1 : (2 : ℝ) + ρ ≠ 0 := by linarith [hρ.1]
  have n2 : (2 : ℝ) - ρ ≠ 0 := by linarith [hρ.2]
  have e1 : C * (4 - ρ ^ 2) = 8 * (ρ ^ 2 - 1) := by
    rw [hC, circleLeft, circleRight]; field_simp; ring
  have e2 : P * (4 - ρ ^ 2) = 12 * ρ := by
    rw [hP, circleLeft, circleRight]; field_simp; ring
  have hP0 : 0 < P := by
    rw [hP]; linarith [(circle_ends_mem hρ).1.2, (circle_ends_mem hρ).2.1]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨f1, f2⟩ := annulusPoint_mul (U := t - c) hρ
    have hD := annulusDenom_pos (U := t - c) hρ
    set D := 4 + 4 * ρ * cos (2 * π * (t - c)) + ρ ^ 2 with hDdef
    set Q := annulusPoint (t - c) ρ
    refine exists_circlePoint_eq hP0 ?_
    have key : ((Q.1 - C) ^ 2 + Q.2 ^ 2 - P ^ 2) * (D * (4 - ρ ^ 2)) ^ 2 = 0 := by
      have g1 : (Q.1 - C) * (D * (4 - ρ ^ 2)) =
          (-6 * ρ * (2 * cos (2 * π * (t - c)) + ρ) - 2 * D) * (4 - ρ ^ 2) -
            8 * (ρ ^ 2 - 1) * D := by linear_combination (4 - ρ ^ 2) * f1 - D * e1
      have g2 : Q.2 * (D * (4 - ρ ^ 2)) = -12 * ρ * sin (2 * π * (t - c)) * (4 - ρ ^ 2) := by
        linear_combination (4 - ρ ^ 2) * f2
      have g3 : P * (D * (4 - ρ ^ 2)) = 12 * ρ * D := by linear_combination D * e2
      calc ((Q.1 - C) ^ 2 + Q.2 ^ 2 - P ^ 2) * (D * (4 - ρ ^ 2)) ^ 2
          = ((Q.1 - C) * (D * (4 - ρ ^ 2))) ^ 2 + (Q.2 * (D * (4 - ρ ^ 2))) ^ 2 -
              (P * (D * (4 - ρ ^ 2))) ^ 2 := by ring
        _ = 0 := by
          rw [g1, g2, g3, hDdef]
          linear_combination (144 * ρ ^ 2 * (4 - ρ ^ 2) ^ 2) *
            sin_sq_add_cos_sq (2 * π * (t - c))
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · exact absurd h (pow_ne_zero _ (mul_ne_zero hD.ne' h2))
  · rintro ⟨t, rfl⟩
    set q := circlePoint C P t with hq
    have hc : (q.1 - C) ^ 2 + q.2 ^ 2 = P ^ 2 := by
      simp only [hq, circlePoint]
      linear_combination P ^ 2 * sin_sq_add_cos_sq (2 * π * t)
    obtain ⟨⟨l0, l1⟩, r0, r1⟩ := circle_ends_mem hρ
    set z : ℂ := ⟨q.1, q.2⟩ with hz
    have hlt : ‖z‖ < 4 := by
      refine (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
      rw [Complex.sq_norm, Complex.normSq_apply, hz]
      have hcos := mul_nonneg hP0.le (by linarith [cos_le_one (2 * π * t)] :
        (0 : ℝ) ≤ 1 - cos (2 * π * t))
      have hcos' := mul_nonneg hP0.le (by linarith [neg_one_le_cos (2 * π * t)] :
        (0 : ℝ) ≤ 1 + cos (2 * π * t))
      have hx : q.1 = C + P * cos (2 * π * t) := rfl
      rcases le_total 0 C with hc0 | hc0
      · nlinarith [mul_nonneg hc0 hcos]
      · nlinarith [mul_nonneg (neg_nonneg.2 hc0) hcos']
    set v := discCoord z with hv
    have h8 := add_eight_ne_zero hlt
    have hvn : ‖v‖ = ρ := by
      refine (sq_eq_sq₀ (norm_nonneg _) hρ.1.le).1 ?_
      rw [hv, discCoord, norm_div, div_pow, div_eq_iff (pow_ne_zero _ (norm_ne_zero_iff.2 h8))]
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp [hz]
      have key : (4 - ρ ^ 2) * ((2 * q.1 + 4) * (2 * q.1 + 4) + 2 * q.2 * (2 * q.2) -
          ρ ^ 2 * ((q.1 + 8) * (q.1 + 8) + q.2 * q.2)) = 0 := by
        linear_combination (4 - ρ ^ 2) ^ 2 * hc + (2 * q.1 * (4 - ρ ^ 2) - (C * (4 - ρ ^ 2)) -
          8 * (ρ ^ 2 - 1)) * e1 + (P * (4 - ρ ^ 2) + 12 * ρ) * e2
      have := (mul_eq_zero.1 key).resolve_left h2
      linarith
    refine ⟨(-v).arg / (2 * π) + c, ?_⟩
    show annulusPoint _ ρ = q
    rw [add_sub_cancel_right, annulusPoint, annulusCoord, mul_div_cancel₀ _ two_pi_pos.ne',
      neg_mul, show ρ = ‖-v‖ by rw [norm_neg, hvn], Complex.norm_mul_exp_arg_mul_I, neg_neg, hv,
      discCoordInv_discCoord hlt]
    rfl

variable {l r : Fin n → ℝ}

/-- Nested round circles about the left puncture form a link. -/
lemma isDiscLink_nested (hl : ∀ i, l i ∈ Ioo (-4 : ℝ) (-2))
    (hr : ∀ i, r i ∈ Ioo (-2 : ℝ) 4 ∧ r i ≠ 2)
    (hnest : ∀ i j, i ≠ j → l i < l j ∧ r j < r i ∨ l j < l i ∧ r i < r j) :
    IsDiscLink (fun i => circlePoint ((l i + r i) / 2) ((r i - l i) / 2))
      fun _ _ => (1 / 2 : ℝ) := by
  have hP : ∀ i, 0 < (r i - l i) / 2 := fun i => by linarith [(hl i).2, (hr i).1.1]
  refine ⟨fun i => contDiff_circlePoint _ _, fun _ => contDiff_const, fun i t => ?_,
    fun _ _ => by norm_num, fun i t => by simp [circlePoint, mul_add],
    fun _ _ => rfl, fun i j s t e _ => ?_, fun i t => ?_⟩
  · obtain ⟨⟨l0, l1⟩, ⟨r0, r1⟩, r2⟩ := hl i, hr i
    have hs := sin_sq_add_cos_sq (2 * π * t)
    have c1 : (0 : ℝ) ≤ 1 - cos (2 * π * t) := by linarith [cos_le_one (2 * π * t)]
    have c2 : (0 : ℝ) ≤ 1 + cos (2 * π * t) := by linarith [neg_one_le_cos (2 * π * t)]
    refine mem_twicePuncturedDisc_of ?_ (fun h => ?_) (fun h => ?_)
    · have e : (circlePoint ((l i + r i) / 2) ((r i - l i) / 2) t).1 ^ 2 +
          (circlePoint ((l i + r i) / 2) ((r i - l i) / 2) t).2 ^ 2 =
            ((1 - cos (2 * π * t)) * l i ^ 2 + (1 + cos (2 * π * t)) * r i ^ 2) / 2 := by
        simp only [circlePoint]
        linear_combination ((r i - l i) / 2) ^ 2 * hs
      rw [e]
      rcases c1.lt_or_eq with c0 | c0
      · nlinarith [mul_lt_mul_of_pos_left (show l i ^ 2 < 16 by nlinarith) c0,
          mul_le_mul_of_nonneg_left (show r i ^ 2 ≤ 16 by nlinarith) c2]
      · rw [← c0]
        nlinarith
    all_goals
      simp only [circlePoint, Prod.mk.injEq, mul_eq_zero, (hP i).ne', false_or] at h
      rw [h.2, zero_pow two_ne_zero, zero_add, sq_eq_one_iff] at hs
      rcases hs with e | e <;> rw [e] at h
    · exact r2 (by linarith [h.1])
    · linarith [h.1]
    · linarith [h.1]
    · linarith [h.1]
  · rcases eq_or_ne i j with rfl | hij
    · exact ⟨rfl, circlePoint_injective (hP i).ne' s t e⟩
    exfalso
    have onCircle : ∀ (i : Fin n) (t : ℝ), ((circlePoint ((l i + r i) / 2) ((r i - l i) / 2) t).1 -
        (l i + r i) / 2) ^ 2 + (circlePoint ((l i + r i) / 2) ((r i - l i) / 2) t).2 ^ 2 =
          ((r i - l i) / 2) ^ 2 := fun i t => by
      simp only [circlePoint]
      linear_combination ((r i - l i) / 2) ^ 2 * sin_sq_add_cos_sq (2 * π * t)
    have hi := onCircle i s
    have hj := onCircle j t
    rw [← show circlePoint _ _ s = circlePoint _ _ t from e] at hj
    set x := (circlePoint ((l i + r i) / 2) ((r i - l i) / 2) s).1
    set y := (circlePoint ((l i + r i) / 2) ((r i - l i) / 2) s).2
    -- the point lies between the ends of both circles
    have xi : l i ≤ x ∧ x ≤ r i :=
      ⟨by nlinarith [sq_nonneg y, hP i], by nlinarith [sq_nonneg y, hP i]⟩
    have xj : l j ≤ x ∧ x ≤ r j :=
      ⟨by nlinarith [sq_nonneg y, hP j], by nlinarith [sq_nonneg y, hP j]⟩
    have heq : (x - l i) * (r i - x) = (x - l j) * (r j - x) := by nlinarith
    rcases hnest i j hij with ⟨a, b⟩ | ⟨a, b⟩
    · nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_right b.le x)
        (sub_nonneg.2 xj.1), mul_pos (sub_pos.2 a) (show 0 < r i - x by linarith)]
    · nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_right b.le x)
        (sub_nonneg.2 xi.1), mul_pos (sub_pos.2 a) (show 0 < r j - x by linarith)]
  · intro h0
    rw [(hasDerivAt_circlePoint _ _ t).deriv, Prod.mk_eq_zero] at h0
    simp only [mul_eq_zero, (hP i).ne', neg_eq_zero, two_pi_pos.ne', or_false, false_or] at h0
    have := sin_sq_add_cos_sq (2 * π * t)
    rw [h0.1, h0.2] at this
    norm_num at this

lemma circleRight_eq_two_iff (hρ : ρ ∈ Ioo (0 : ℝ) 1) : circleRight ρ = 2 ↔ ρ = 4 / 5 := by
  rw [circleRight, sub_eq_iff_eq_add, div_eq_iff (by linarith [hρ.2] : (2 : ℝ) - ρ ≠ 0)]
  constructor <;> intro h <;> linarith

/-- Circles at distinct distances at one height, framed by vectors across them, form a link whose
class is the product of their loops. -/
theorem exists_mk_radialCircles {ρ : Fin n → ℝ} (hρ : ∀ i, ρ i ∈ Ioo (0 : ℝ) 1)
    (h4 : ∀ i, ρ i ≠ 4 / 5) (hinj : Injective ρ) (c : ℝ) {m : Fin n → ℝ} (hm : ∀ i, m i ≠ 0)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ h : IsDiscSpaceLink (fun i t => (annulusPoint (t - c) (ρ i), (1 / 2 : ℝ)))
        fun i t => (m i • annulusRadial (t - c) (ρ i), (0 : ℝ)),
      SkeinAlgebra.mk TwicePuncturedDisc.orientation R A h.link =
        (List.ofFn fun i => SkeinAlgebra.mk TwicePuncturedDisc.orientation R A
          (standardLoop (if ρ i < 4 / 5 then 0 else 2)).flatLift).prod := by
  classical
  have base : ∀ {k v : Fin n → ℝ}, (∀ i, k i ≠ 0 ∨ v i ≠ 0) →
      IsDiscSpaceLink (fun i t => (annulusPoint (t - c) (ρ i), (1 / 2 : ℝ)))
        fun i t => (k i • annulusRadial (t - c) (ρ i), v i) := fun {k v} hk =>
    { smooth := fun i => (contDiff_annulusPoint_angle c (hρ i)).prodMk contDiff_const
      smooth_framing := fun i =>
        ((contDiff_annulusRadial c (hρ i)).const_smul (k i)).prodMk contDiff_const
      mem := fun i t => ⟨annulusPoint_mem (hρ i) fun e => absurd e (h4 i), by norm_num⟩
      periodic := fun i t => by
        simp only [annulusPoint, show t + 1 - c = t - c + 1 by ring, annulusCoord_add_one]
      periodic_framing := fun i t => by
        simp only [show t + 1 - c = t - c + 1 by ring, annulusRadial_add_one]
      injective := fun i j s t e => by
        obtain ⟨e', k, hk⟩ := (annulusPoint_eq_iff (hρ i) (hρ j)).1 (congrArg Prod.fst e)
        exact ⟨hinj (by linarith), k, by linarith⟩
      independent := fun i t => linearIndependent_circle t (hρ i) (hk i) }
  have hrad := base (k := m) (v := fun _ => 0) fun i => .inl (hm i)
  have hvert := base (k := fun _ => 0) (v := fun _ => 1) fun _ => .inr one_ne_zero
  refine ⟨hrad, ?_⟩
  -- the vectors across are turned upright
  have turn : hrad.link.IsIsotopic hvert.link := by
    refine hrad.isIsotopic hvert (fun i y => (annulusPoint (y.2 - c) (ρ i), (1 / 2 : ℝ)))
      (fun i y => (((1 - y.1) * m i) • annulusRadial (y.2 - c) (ρ i), y.1))
      (fun i => ((contDiff_annulusPoint_angle c (hρ i)).comp contDiff_snd).prodMk contDiff_const)
      (fun i => (((contDiff_const.sub contDiff_fst).mul contDiff_const).smul
        ((contDiff_annulusRadial c (hρ i)).comp contDiff_snd)).prodMk contDiff_fst)
      (fun u _ => base (k := fun i => (1 - u) * m i) (v := fun _ => u) fun i => ?_)
      (fun i t => by simp) (fun i t => by simp)
    rcases eq_or_ne u 0 with rfl | hu
    · exact .inl (by simpa using hm i)
    · exact .inr hu
  -- the circles are round, and are moved to copies of the loops
  set p : Fin n → Fin 3 × ℕ := fun i =>
    (if ρ i < 4 / 5 then 0 else 2, (Finset.univ.filter fun k => ρ i < ρ k).card) with hp
  have hanti : ∀ {i j}, ρ i < ρ j → (p j).2 < (p i).2 := fun {i j} h => by
    show (Finset.univ.filter fun k => ρ j < ρ k).card < (Finset.univ.filter fun k => ρ i < ρ k).card
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => ?_).2
      ⟨j, by simp [h], by simp⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h.trans hx
  have hpinj : Injective p := fun i j e => hinj <| le_antisymm
    (not_lt.1 fun h => (hanti h).ne (by rw [e])) (not_lt.1 fun h => (hanti h).ne' (by rw [e]))
  set L' : Fin n → ℝ := fun i => centre (p i).1 - copyRadius (p i).1 (p i).2 with hL'
  set R' : Fin n → ℝ := fun i => centre (p i).1 + copyRadius (p i).1 (p i).2 with hR'
  have hcop : ∀ i, (ρ i < 4 / 5 → L' i ∈ Ico (-3 : ℝ) (-5 / 2) ∧ R' i ∈ Ioc (-3 / 2 : ℝ) (-1)) ∧
      (4 / 5 < ρ i → L' i ∈ Ico (-7 / 2 : ℝ) (-3) ∧ R' i ∈ Ioc (3 : ℝ) (7 / 2)) := fun i => by
    have h := copyRadius_admissible (p i).1 (p i).2
    constructor <;> intro hlt
    · rw [show (p i).1 = 0 from if_pos hlt] at h
      simp only [hL', hR', show (p i).1 = 0 from if_pos hlt, centre] at h ⊢
      simp at h ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h.1, h.2]
    · rw [show (p i).1 = 2 from if_neg hlt.not_gt] at h
      simp only [hL', hR', show (p i).1 = 2 from if_neg hlt.not_gt, centre] at h ⊢
      simp at h ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h.1, h.2]
  have hnestT : ∀ {i j}, ρ i < ρ j → L' j < L' i ∧ R' i < R' j := fun {i j} h => by
    rcases (h4 i).lt_or_gt with a | a <;> rcases (h4 j).lt_or_gt with b | b
    · have := hanti h
      have hx : copyRadius 0 (p i).2 < copyRadius 0 (p j).2 := by
        simp only [copyRadius]
        gcongr
      simp only [hL', hR', show (p i).1 = 0 from if_pos a, show (p j).1 = 0 from if_pos b]
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := (hcop i).1 a
      obtain ⟨⟨b1, b2⟩, b3, b4⟩ := (hcop j).2 b
      exact ⟨by linarith, by linarith⟩
    · linarith
    · have := hanti h
      have hx : copyRadius 2 (p i).2 < copyRadius 2 (p j).2 := by
        simp only [copyRadius]
        gcongr
      simp only [hL', hR', show (p i).1 = 2 from if_neg a.not_gt,
        show (p j).1 = 2 from if_neg b.not_gt]
      exact ⟨by linarith, by linarith⟩
  set L : ℝ → Fin n → ℝ := fun u i => (1 - u) * circleLeft (ρ i) + u * L' i with hLdef
  set R₁ : ℝ → Fin n → ℝ := fun u i => (1 - u) * circleRight (ρ i) + u * R' i with hRdef
  have hround : ∀ u ∈ Icc (0 : ℝ) 1, IsDiscLink
      (fun i => circlePoint ((L u i + R₁ u i) / 2) ((R₁ u i - L u i) / 2))
      fun _ _ => (1 / 2 : ℝ) := fun u hu => by
    refine isDiscLink_nested (fun i => ?_) (fun i => ⟨?_, ?_⟩) fun i j hij => ?_
    · refine convex_Ioo (-4 : ℝ) (-2) (circle_ends_mem (hρ i)).1 ?_ (sub_nonneg.2 hu.2) hu.1
        (by ring)
      rcases (h4 i).lt_or_gt with a | a
      · obtain ⟨⟨a1, a2⟩, -⟩ := (hcop i).1 a
        exact ⟨by linarith, by linarith⟩
      · obtain ⟨⟨a1, a2⟩, -⟩ := (hcop i).2 a
        exact ⟨by linarith, by linarith⟩
    · refine convex_Ioo (-2 : ℝ) 4 (circle_ends_mem (hρ i)).2 ?_ (sub_nonneg.2 hu.2) hu.1
        (by ring)
      rcases (h4 i).lt_or_gt with a | a
      · obtain ⟨-, a1, a2⟩ := (hcop i).1 a
        exact ⟨by linarith, by linarith⟩
      · obtain ⟨-, a1, a2⟩ := (hcop i).2 a
        exact ⟨by linarith, by linarith⟩
    · have h2 := (circleRight_eq_two_iff (hρ i)).not.2 (h4 i)
      have hfix : circleRight (4 / 5) = 2 := by norm_num [circleRight]
      rcases (h4 i).lt_or_gt with a | a
      · have h1 := circleRight_lt a (by norm_num : (4 / 5 : ℝ) < 2)
        rw [hfix] at h1
        exact ne_of_lt (show (1 - u) * circleRight (ρ i) + u * R' i ∈ Iio (2 : ℝ) from
          convex_Iio 2 h1 (show R' i ∈ Iio 2 by
            obtain ⟨-, -, a2⟩ := (hcop i).1 a; simp; linarith) (sub_nonneg.2 hu.2) hu.1 (by ring))
      · have h1 := circleRight_lt a (by linarith [(hρ i).2])
        rw [hfix] at h1
        exact ne_of_gt (show (1 - u) * circleRight (ρ i) + u * R' i ∈ Ioi (2 : ℝ) from
          convex_Ioi 2 h1 (show R' i ∈ Ioi 2 by
            obtain ⟨-, a2, -⟩ := (hcop i).2 a; simp; linarith) (sub_nonneg.2 hu.2) hu.1 (by ring))
    · have key : ∀ {a b : ℝ} {a' b' : ℝ}, a < b → a' < b' →
          (1 - u) * a + u * a' < (1 - u) * b + u * b' := fun {a b a' b'} h h' => by
        rcases hu.2.lt_or_eq with h1 | rfl
        · linarith [mul_lt_mul_of_pos_left h (sub_pos.2 h1),
            mul_le_mul_of_nonneg_left h'.le hu.1]
        · simpa using h'
      rcases (hinj.ne hij).lt_or_gt with h | h
      · exact .inr ⟨key (circleLeft_lt (hρ i).1 h) (hnestT h).1,
          key (circleRight_lt h (by linarith [(hρ j).2])) (hnestT h).2⟩
      · exact .inl ⟨key (circleLeft_lt (hρ j).1 h) (hnestT h).1,
          key (circleRight_lt h (by linarith [(hρ i).2])) (hnestT h).2⟩
  have h0 := hround 0 (left_mem_Icc.2 zero_le_one)
  have hsupp : hvert.link.IsIsotopic (discLink 1 one_ne_zero h0) := by
    refine FramedLink.isIsotopic_of_support_eq ?_
    rw [IsDiscSpaceLink.support_link, support_discLink]
    refine iUnion_congr fun i => ?_
    have e : (fun t => spaceFramed (annulusPoint (t - c) (ρ i), (1 / 2 : ℝ))
        ((0 : ℝ) • annulusRadial (t - c) (ρ i), (1 : ℝ))) =
        (fun x => discPoint 1 x (1 / 2)) ∘ fun t => annulusPoint (t - c) (ρ i) := funext fun t => by
      rw [zero_smul, comp_apply]
      exact spaceFramed_vertical (hrad.mem i t) 1
    rw [e, range_comp, range_annulusPoint c (hρ i), ← range_comp]
    simp [hLdef, hRdef, comp_def]
  have hcopies : (discLink 1 one_ne_zero h0).IsIsotopic
      (discLink 1 one_ne_zero (isDiscLink_copies hpinj (z := 1 / 2) (by norm_num))) := by
    refine isIsotopic_discLink (fun _ => 1)
      (fun i y => circlePoint ((L y.1 i + R₁ y.1 i) / 2) ((R₁ y.1 i - L y.1 i) / 2) y.2)
      (fun _ _ => (1 / 2 : ℝ)) contDiff_const (fun i => ?_) (fun _ => contDiff_const)
      (fun _ _ => one_ne_zero) hround ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩
      ⟨rfl, fun i t => ⟨?_, rfl⟩⟩
    · simp only [hLdef, hRdef, circlePoint]
      fun_prop
    · simp only [hLdef, hRdef, hL', hR', copyPoint, sub_self, zero_mul, zero_add, one_mul]
      congr 1 <;> ring
  rw [SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ turn, SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ hsupp,
    SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ hcopies, mk_copies hpinj (by norm_num)]

end Canon.PretzelTwoThree

end
