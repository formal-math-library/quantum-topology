import Canon.Lemmas.Brouwer.Sphere
import Canon.Sutured.Models.BallSlice

/-!
# Fields over the disc below a polar cap

The disc at height `2 / √5` and the cap above it form a sphere, on which the outward normal cannot
be pushed off a field that extends over the ball without zeros.  Hence such a field, outward on the
cap, is somewhere on the disc a positive multiple of any upward field there that is tangent to the
sphere along the rim.

## Main results

* `Sutured.Test.exists_isPositiveMultiple_capDisc`: the existence of such a point.
-/

open scoped Manifold ContDiff RealInnerProductSpace unitInterval
open Set Metric Manifold

noncomputable section

namespace Sutured.Test

/-- The horizontal part of a point of space. -/
def horizontal (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) := !₂[x 0, x 1]

theorem continuous_horizontal : Continuous horizontal := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.continuous.comp
    (continuous_pi fun i => ?_)
  fin_cases i
  exacts [(EuclideanSpace.proj 0).continuous, (EuclideanSpace.proj 1).continuous]

theorem norm_sq_horizontal (x : EuclideanSpace ℝ (Fin 3)) :
    ‖horizontal x‖ ^ 2 + x 2 ^ 2 = ‖x‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, horizontal, Fin.sum_univ_two, Fin.sum_univ_three]

/-- The divisor that sends the part of the upper hemisphere below height one half to the rim. -/
def rimScale (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if x 2 ≤ 0 then 1 else max ‖horizontal x‖ (Real.sqrt (3 / 4))

theorem norm_horizontal_eq {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) (h : x 2 = 0) :
    ‖horizontal x‖ = 1 := by
  have := norm_sq_horizontal x
  rw [hx, h] at this
  nlinarith [norm_nonneg (horizontal x)]

theorem sqrt_three_quarters_le_one : Real.sqrt (3 / 4) ≤ 1 := Real.sqrt_le_one.2 (by norm_num)

theorem rimScale_pos (x : EuclideanSpace ℝ (Fin 3)) : 0 < rimScale x := by
  unfold rimScale
  split
  · exact one_pos
  · exact (Real.sqrt_pos.2 (by norm_num)).trans_le (le_max_right _ _)

theorem continuous_rimScale :
    Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => rimScale x := by
  refine continuous_if_le ((EuclideanSpace.proj 2).continuous.comp continuous_subtype_val)
    continuous_const continuousOn_const
    (((continuous_horizontal.comp continuous_subtype_val).norm.max
      continuous_const).continuousOn) fun x hx => ?_
  change (1 : ℝ) = max ‖horizontal x.1‖ (Real.sqrt (3 / 4))
  rw [norm_horizontal_eq (mem_sphere_zero_iff_norm.1 x.2) hx,
    max_eq_left sqrt_three_quarters_le_one]

/-- The disc coordinate of a point of the unit sphere. -/
def discCoord (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ClosedBall 2 :=
  ClosedBall.mk ((rimScale x)⁻¹ • horizontal x) (by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (rimScale_pos _).le,
      inv_mul_le_one₀ (rimScale_pos _), rimScale]
    split
    · have := norm_sq_horizontal x.1
      rw [mem_sphere_zero_iff_norm.1 x.2] at this
      nlinarith [norm_nonneg (horizontal x.1)]
    · exact le_max_left _ _)

theorem val_discCoord (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (discCoord x).val = (rimScale x)⁻¹ • horizontal x := rfl

theorem continuous_discCoord : Continuous discCoord :=
  Continuous.subtype_mk ((continuous_rimScale.inv₀ fun _ => (rimScale_pos _).ne').smul
    (continuous_horizontal.comp continuous_subtype_val)) _

theorem norm_capPoint (y : ClosedBall 2) :
    ‖(!₂[y.val 0 / Real.sqrt 5, y.val 1 / Real.sqrt 5,
      Real.sqrt (1 - ‖y.val‖ ^ 2 / 5)] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have h1 : 0 ≤ 1 - ‖y.val‖ ^ 2 / 5 := by nlinarith [y.norm_val_le, norm_nonneg y.val]
  have h2 : y.val 0 ^ 2 + y.val 1 ^ 2 = ‖y.val‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one]
  simp only [Real.norm_eq_abs, sq_abs]
  change (y.val 0 / Real.sqrt 5) ^ 2 + (y.val 1 / Real.sqrt 5) ^ 2 + Real.sqrt _ ^ 2 = 1
  rw [div_pow, div_pow, Real.sq_sqrt h1, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  linarith

/-- The point of the polar cap over a point of the disc. -/
def capLift (y : ClosedBall 2) : ClosedBall 3 :=
  ClosedBall.mk !₂[y.val 0 / Real.sqrt 5, y.val 1 / Real.sqrt 5,
      Real.sqrt (1 - ‖y.val‖ ^ 2 / 5)] (norm_capPoint y).le

theorem norm_capLift (y : ClosedBall 2) : ‖(capLift y).val‖ = 1 := norm_capPoint y

theorem continuous_capLift : Continuous capLift := by
  refine Continuous.subtype_mk
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.continuous.comp
    (continuous_pi fun i => ?_)) _
  fin_cases i
  exacts [((EuclideanSpace.proj 0).continuous.comp ClosedBall.continuous_val).div_const _,
    ((EuclideanSpace.proj 1).continuous.comp ClosedBall.continuous_val).div_const _,
    (continuous_const.sub ((ClosedBall.continuous_val.norm.pow 2).div_const 5)).sqrt]

theorem four_fifths_le_sq_capLift (y : ClosedBall 2) : 4 / 5 ≤ (capLift y).val 2 ^ 2 ∧
    0 ≤ (capLift y).val 2 := by
  have h1 : 0 ≤ 1 - ‖y.val‖ ^ 2 / 5 := by nlinarith [y.norm_val_le, norm_nonneg y.val]
  refine ⟨?_, by simp [capLift]⟩
  simp [capLift, Real.sq_sqrt h1]
  nlinarith [y.norm_val_le, norm_nonneg y.val]

theorem val_slice_two (y : ClosedBall 2) :
    (slice (y, 2)).val = !₂[y.val 0 / Real.sqrt 5, y.val 1 / Real.sqrt 5, 2 / Real.sqrt 5] := by
  rw [val_slice, slicePoint]
  ext i
  fin_cases i <;> simp [div_eq_inv_mul] <;> norm_num

theorem capLift_eq_slice {y : ClosedBall 2} (hy : ‖y.val‖ = 1) : capLift y = slice (y, 2) := by
  refine ClosedBall.ext ?_
  rw [val_slice_two, capLift, ClosedBall.val_mk, hy]
  ext i
  fin_cases i <;> simp
  rw [eq_div_iff (by positivity), ← Real.sqrt_mul (by norm_num)]
  norm_num

variable (A : ClosedBall 2 → EuclideanSpace ℝ (Fin 3))

/-- The share of the inward normal at a height. -/
def inwardShare (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ := min 1 (2 * x.1 2)

/-- The upward field on the disc, turned on the cap into the inward normal. -/
def capField (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3) :=
  if x.1 2 ≤ 0 then A (discCoord x)
  else (1 - inwardShare x) • A (discCoord x) - inwardShare x • (capLift (discCoord x)).val

variable {A}

theorem continuous_capField (hA : Continuous A) : Continuous (capField A) := by
  have hz : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => x.1 2 :=
    (EuclideanSpace.proj 2).continuous.comp continuous_subtype_val
  have hs : Continuous inwardShare := continuous_const.min (continuous_const.mul hz)
  refine continuous_if_le hz continuous_const (hA.comp continuous_discCoord).continuousOn
    (((continuous_const.sub hs).smul (hA.comp continuous_discCoord)).sub
      (hs.smul (ClosedBall.continuous_val.comp
        (continuous_capLift.comp continuous_discCoord)))).continuousOn fun x hx => ?_
  simp [inwardShare, hx]

/-- Off the share of the inward normal the disc coordinate is on the rim. -/
theorem discCoord_rim {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (h0 : 0 ≤ x.1 2)
    (h : x.1 2 < 1 / 2) :
    (discCoord x).val = ‖horizontal x.1‖⁻¹ • horizontal x.1 ∧ ‖(discCoord x).val‖ = 1 := by
  have hn := norm_sq_horizontal x.1
  rw [mem_sphere_zero_iff_norm.1 x.2] at hn
  have hc : Real.sqrt (3 / 4) ≤ ‖horizontal x.1‖ := Real.sqrt_le_iff.2
    ⟨norm_nonneg _, by nlinarith⟩
  have hpos : 0 < ‖horizontal x.1‖ := (Real.sqrt_pos.2 (by norm_num)).trans_le hc
  have e : rimScale x.1 = ‖horizontal x.1‖ := by
    rw [rimScale]
    split
    · exact (norm_horizontal_eq (mem_sphere_zero_iff_norm.1 x.2) (by linarith)).symm
    · exact max_eq_left hc
  refine ⟨by rw [val_discCoord, e], ?_⟩
  rw [val_discCoord, e, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']

variable (hup : ∀ y, 0 < A y 2)
  (hrim : ∀ y : ClosedBall 2, ‖y.val‖ = 1 → ⟪A y, (slice (y, 2)).val⟫ = 0)

include hup hrim

omit hup in
theorem inner_capField_nonpos {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hx : 0 < x.1 2) :
    ⟪capField A x, (capLift (discCoord x)).val⟫ ≤ 0 := by
  have hs0 : 0 ≤ inwardShare x := le_min zero_le_one (by linarith)
  rw [capField, if_neg hx.not_ge, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_capLift]
  rcases lt_or_ge (x.1 2) (1 / 2) with h | h
  · have hy := (discCoord_rim hx.le h).2
    rw [capLift_eq_slice hy, hrim _ hy]
    linarith
  · rw [inwardShare, min_eq_left (by linarith)]
    linarith

/-- On the upper hemisphere the field has negative product with the horizontal part, up to the
pole, where it points down. -/
theorem inner_horizontal_capField {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hx : 0 ≤ x.1 2) :
    (capField A x) 0 * x.1 0 + (capField A x) 1 * x.1 1 < 0 ∨
      (x.1 0 = 0 ∧ x.1 1 = 0 ∧ capField A x = -x.1) := by
  have hn := norm_sq_horizontal x.1
  rw [mem_sphere_zero_iff_norm.1 x.2] at hn
  have hh : ‖horizontal x.1‖ ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, horizontal, Fin.sum_univ_two]
  have h5 : (0 : ℝ) < Real.sqrt 5 := by positivity
  set y := discCoord x with hy
  have hy0 : y.val 0 = (rimScale x.1)⁻¹ * x.1 0 := by simp [hy, val_discCoord, horizontal]
  have hy1 : y.val 1 = (rimScale x.1)⁻¹ * x.1 1 := by simp [hy, val_discCoord, horizontal]
  have hm := inv_pos.2 (rimScale_pos x.1)
  have hP0 : (capLift y).val 0 = y.val 0 / Real.sqrt 5 := by simp [capLift]
  have hP1 : (capLift y).val 1 = y.val 1 / Real.sqrt 5 := by simp [capLift]
  have hA : x.1 2 < 1 / 2 → A y 0 * x.1 0 + A y 1 * x.1 1 < 0 := fun h => by
    obtain ⟨-, hn1⟩ := discCoord_rim hx h
    have h0 := hrim y hn1
    rw [val_slice_two] at h0
    simp [PiLp.inner_apply, Fin.sum_univ_three] at h0
    rw [hy0, hy1] at h0
    have h1 : (rimScale x.1)⁻¹ * (A y 0 * x.1 0 + A y 1 * x.1 1) = -(2 * A y 2) := by
      field_simp at h0 ⊢
      linarith
    nlinarith [hup y]
  rcases eq_or_lt_of_le hx with h0 | h0
  · left
    rw [capField, if_pos h0.ge]
    exact hA (by linarith)
  rw [capField, if_neg h0.not_ge]
  rcases (add_nonneg (sq_nonneg (x.1 0)) (sq_nonneg (x.1 1))).eq_or_lt with hr | hr
  · right
    obtain ⟨h00, h11⟩ : x.1 0 = 0 ∧ x.1 1 = 0 := by constructor <;> nlinarith
    have h2 : x.1 2 = 1 := by nlinarith
    refine ⟨h00, h11, ?_⟩
    rw [inwardShare, min_eq_left (by linarith)]
    ext i
    fin_cases i
    · simp [capLift, val_discCoord, horizontal, h00]
    · simp [capLift, val_discCoord, horizontal, h11]
    · simp [capLift, val_discCoord, EuclideanSpace.norm_eq, horizontal, Fin.sum_univ_two,
        h00, h11, h2]
  left
  have hs0 : 0 < inwardShare x := lt_min one_pos (by linarith)
  have hs1 : inwardShare x ≤ 1 := min_le_left _ _
  have hP : 0 < (capLift y).val 0 * x.1 0 + (capLift y).val 1 * x.1 1 := by
    rw [hP0, hP1, hy0, hy1]
    have : 0 < (rimScale x.1)⁻¹ * (x.1 0 ^ 2 + x.1 1 ^ 2) / Real.sqrt 5 := by positivity
    linarith [show (rimScale x.1)⁻¹ * x.1 0 / Real.sqrt 5 * x.1 0 +
      (rimScale x.1)⁻¹ * x.1 1 / Real.sqrt 5 * x.1 1 =
        (rimScale x.1)⁻¹ * (x.1 0 ^ 2 + x.1 1 ^ 2) / Real.sqrt 5 by ring]
  rcases hs1.eq_or_lt with hs | hs
  · simp [hs]
    linarith
  · have hlt : x.1 2 < 1 / 2 := by
      by_contra h
      exact hs.ne (min_eq_left (by linarith [not_lt.1 h]))
    simp
    nlinarith [hA hlt, mul_pos hs0 hP]

theorem capField_homotopy_ne_zero (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • x.1 - t • capField A x ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp at h0 h1 h2
  rcases lt_or_ge (x.1 2) 0 with hx | hx
  · have hW : 0 < capField A x 2 := by rw [capField, if_pos hx.le]; exact hup _
    rcases ht.1.eq_or_lt with rfl | ht0
    · linarith
    · nlinarith [mul_pos ht0 hW, ht.2]
  rcases inner_horizontal_capField hup hrim hx with hW | ⟨-, -, hW⟩
  · rcases ht.1.eq_or_lt with rfl | ht0
    · norm_num at h0 h1
      rw [h0, h1] at hW
      simp at hW
    · have e : (1 - t) * (x.1 0 ^ 2 + x.1 1 ^ 2) =
          t * (capField A x 0 * x.1 0 + capField A x 1 * x.1 1) := by
        linear_combination x.1 0 * h0 + x.1 1 * h1
      linarith [mul_neg_of_pos_of_neg ht0 hW, mul_nonneg (sub_nonneg.2 ht.2)
        (add_nonneg (sq_nonneg (x.1 0)) (sq_nonneg (x.1 1)))]
  · rw [hW, smul_neg, sub_neg_eq_add, ← add_smul, sub_add_cancel, one_smul] at h
    exact ne_zero_of_mem_unit_sphere x h

omit hup hrim

/-- The point of the sphere made of disc and cap over a point of the unit sphere. -/
def capSphere (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ClosedBall 3 :=
  if x.1 2 ≤ 0 then slice (discCoord x, 2) else capLift (discCoord x)

theorem continuous_capSphere : Continuous capSphere := by
  refine continuous_if_le ((EuclideanSpace.proj 2).continuous.comp continuous_subtype_val)
    continuous_const (contMDiff_slice.continuous.comp
      (continuous_discCoord.prodMk continuous_const)).continuousOn
    (continuous_capLift.comp continuous_discCoord).continuousOn fun x hx => ?_
  refine (capLift_eq_slice ?_).symm
  exact (discCoord_rim hx.ge (by rw [hx]; norm_num)).2

/-- A field over the ball without zeros, outward on the cap of height at least `2 / √5`, is
somewhere on the disc at that height a positive multiple of each upward field there that is
tangent to the sphere along the rim. -/
theorem exists_isPositiveMultiple_capDisc {U : ClosedBall 3 → EuclideanSpace ℝ (Fin 3)}
    (hU : Continuous U) (hU0 : ∀ p, U p ≠ 0)
    (hout : ∀ p : ClosedBall 3, ‖p.val‖ = 1 → 4 / 5 ≤ p.val 2 ^ 2 → 0 ≤ p.val 2 →
      0 < ⟪U p, p.val⟫)
    (hA : Continuous A) (hup : ∀ y, 0 < A y 2)
    (hrim : ∀ y : ClosedBall 2, ‖y.val‖ = 1 → ⟪A y, (slice (y, 2)).val⟫ = 0) :
    ∃ y : ClosedBall 2, ∃ c : ℝ, 0 < c ∧ U (slice (y, 2)) = c • A y := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  have hW : ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (c : ℝ), 0 < c →
      U (capSphere x) ≠ c • capField A x := by
    intro x c hc h
    rcases le_or_gt (x.1 2) 0 with hx | hx
    · rw [capSphere, capField, if_pos hx, if_pos hx] at h
      exact hne _ c hc h
    · rw [capSphere, if_neg hx.not_ge] at h
      obtain ⟨h4, h0⟩ := four_fifths_le_sq_capLift (discCoord x)
      have h1 := hout _ (norm_capLift _) h4 h0
      rw [h, real_inner_smul_left] at h1
      exact absurd h1 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hc.le
        (inner_capField_nonpos hrim hx)))
  have hW0 : ∀ x, capField A x ≠ 0 := fun x h => by
    have := capField_homotopy_ne_zero hup hrim x (t := 1) ⟨zero_le_one, le_rfl⟩
    simp [h] at this
  have hWc := continuous_capField hA
  have hUc : Continuous fun x => U (capSphere x) := hU.comp continuous_capSphere
  have hI : Continuous fun p : I × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  let m : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨fun x => ⟨-capField A x, neg_ne_zero.2 (hW0 x)⟩, hWc.neg.subtype_mk _⟩
  let n : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨fun x => ⟨U (capSphere x), hU0 _⟩, hUc.subtype_mk _⟩
  let origin : ClosedBall 3 := ClosedBall.mk 0 (by simp)
  have e1 : Brouwer.sphereToComplZero.Homotopic m :=
    ⟨{ toFun := fun p => ⟨(1 - (p.1 : ℝ)) • p.2.1 - (p.1 : ℝ) • capField A p.2,
          capField_homotopy_ne_zero hup hrim p.2 p.1.2⟩
       continuous_toFun := ((((continuous_const.sub hI).smul
          (continuous_subtype_val.comp continuous_snd)).sub
            (hI.smul (hWc.comp continuous_snd)))).subtype_mk _
       map_zero_left := fun x => Subtype.ext (by simp [Brouwer.sphereToComplZero])
       map_one_left := fun x => Subtype.ext (by simp [m]) }⟩
  have hseg : ∀ p : I × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (p.1 : ℝ) • U (capSphere p.2) - (1 - (p.1 : ℝ)) • capField A p.2 ∈
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := by
    rintro ⟨⟨t, ht0, ht1⟩, x⟩ h
    have h' : t • U (capSphere x) = (1 - t) • capField A x := sub_eq_zero.1 h
    rcases ht0.eq_or_lt with rfl | h0
    · simp [eq_comm, hW0 x] at h'
    rcases ht1.eq_or_lt with rfl | h1
    · simp [hU0] at h'
    refine hW x ((1 - t) / t) (div_pos (by linarith) h0) ?_
    rw [div_eq_inv_mul, mul_smul, ← h', smul_smul, inv_mul_cancel₀ h0.ne', one_smul]
  have e2 : m.Homotopic n :=
    ⟨{ toFun := fun p =>
          ⟨(p.1 : ℝ) • U (capSphere p.2) - (1 - (p.1 : ℝ)) • capField A p.2, hseg p⟩
       continuous_toFun := ((hI.smul (hUc.comp continuous_snd)).sub
          ((continuous_const.sub hI).smul (hWc.comp continuous_snd))).subtype_mk _
       map_zero_left := fun x => Subtype.ext (by simp [m])
       map_one_left := fun x => Subtype.ext (by simp [n]) }⟩
  let shrink : I × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ClosedBall 3 := fun p =>
    ClosedBall.mk ((1 - (p.1 : ℝ)) • (capSphere p.2).val) (by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 p.1.2.2)]
      exact mul_le_one₀ (by linarith [p.1.2.1]) (norm_nonneg _) (capSphere p.2).norm_val_le)
  have hshrink : Continuous shrink := Continuous.subtype_mk ((continuous_const.sub hI).smul
    (ClosedBall.continuous_val.comp (continuous_capSphere.comp continuous_snd))) _
  have e3 : n.Homotopic (ContinuousMap.const _ ⟨U origin, hU0 origin⟩) :=
    ⟨{ toFun := fun p => ⟨U (shrink p), hU0 _⟩
       continuous_toFun := (hU.comp hshrink).subtype_mk _
       map_zero_left := fun x => Subtype.ext (congrArg U (ClosedBall.ext (by simp [shrink])))
       map_one_left := fun x => Subtype.ext
         (congrArg U (ClosedBall.ext (by simp [shrink, origin]))) }⟩
  exact Brouwer.not_nullhomotopic_sphereToComplZero ⟨_, e1.trans (e2.trans e3)⟩

end Sutured.Test
