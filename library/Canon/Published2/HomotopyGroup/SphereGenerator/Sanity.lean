import Canon.Lemmas.HomotopyGroup.CollapseOrder
import Canon.Published2.HomotopyGroup.SphereGenerator

/-!
# Tests for the standard generator of `π_n(S^n)`

* The collapse map: a value on the circle, the image of the centre, the fibres, the image, and the
  orientation.
* The class generates the homotopy group and has infinite order.
-/

noncomputable section

namespace Published2.HomotopyGroup.SphereGeneratorSanity

open Metric
open scoped unitInterval Topology Topology.Homotopy

variable {n : ℕ}

/-- The coordinates of a point of the cube, seen from the centre. -/
def centred (x : Fin n → I) (i : Fin n) : ℝ := 2 * x i - 1

/-- The number that is zero exactly on the boundary. -/
def weight (y : Fin n → ℝ) : ℝ := ∏ i, (1 - y i ^ 2)

theorem apply_zero (x : Fin n → I) : (sphereCollapse n x).1 0 =
    (weight (centred x) ^ 2 + ∑ i, centred x i ^ 2)⁻¹ *
      (weight (centred x) ^ 2 - ∑ i, centred x i ^ 2) :=
  rfl

theorem apply_succ (x : Fin n → I) (i : Fin n) : (sphereCollapse n x).1 i.succ =
    (weight (centred x) ^ 2 + ∑ i, centred x i ^ 2)⁻¹ * (2 * weight (centred x) * centred x i) :=
  rfl

/-- A value of the map from the interval to the circle. -/
theorem sphereCollapse_one : (sphereCollapse 1 fun _ => ⟨3 / 4, by norm_num, by norm_num⟩).1 =
    !₂[5 / 13, 12 / 13] := by
  refine PiLp.ext fun j => ?_
  fin_cases j
  · refine (apply_zero _).trans ?_
    norm_num [weight, centred]
  · refine (apply_succ _ 0).trans ?_
    norm_num [weight, centred]

/-- The centre of the cube goes to the point opposite the base point. -/
theorem sphereCollapse_centre : (sphereCollapse n fun _ => ⟨1 / 2, by norm_num, by norm_num⟩).1 =
    EuclideanSpace.single 0 1 := by
  refine PiLp.ext fun j => Fin.cases ?_ (fun i => ?_) j
  · refine (apply_zero _).trans ?_
    norm_num [weight, centred]
  · refine (apply_succ _ i).trans ?_
    norm_num [weight, centred]

theorem weight_eq_zero_iff (x : Fin n → I) :
    weight (centred x) = 0 ↔ x ∈ Cube.boundary (Fin n) := by
  rw [weight, Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨i, _, hi⟩ => ⟨i, ?_⟩, fun ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, ?_⟩⟩
  · have h : (x i : ℝ) * (1 - x i) = 0 := by unfold centred at hi; linarith
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext (sub_eq_zero.1 h).symm)
  · rcases hi with h | h <;> norm_num [centred, h]

theorem abs_centred_le (x : Fin n → I) (i : Fin n) : |centred x i| ≤ 1 :=
  abs_le.2 ⟨by unfold centred; linarith [(x i).2.1], by unfold centred; linarith [(x i).2.2]⟩

theorem denominator_pos (y : Fin n → ℝ) : 0 < weight y ^ 2 + ∑ i, y i ^ 2 := by
  refine (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)).lt_of_ne' fun h => ?_
  have h0 := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun i _ => sq_nonneg (y i))).1 h
  have hy : ∀ i, y i ^ 2 = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (y i)).1 h0.2 i (Finset.mem_univ i)
  simp [weight, hy] at h0

theorem one_add_apply_zero (x : Fin n → I) : 1 + (sphereCollapse n x).1 0 =
    (weight (centred x) ^ 2 + ∑ i, centred x i ^ 2)⁻¹ * (2 * weight (centred x) ^ 2) := by
  rw [apply_zero, ← inv_mul_cancel₀ (denominator_pos (centred x)).ne', ← mul_add]
  ring

theorem weight_nonneg (x : Fin n → I) : 0 ≤ weight (centred x) :=
  Finset.prod_nonneg fun i _ => sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 (abs_centred_le x i))

theorem centred_injective : Function.Injective (centred (n := n)) := fun x x' h =>
  funext fun i => Subtype.ext (by have := congrFun h i; unfold centred at this; linarith)

/-- If the stereographic images of two points of the open cube agree and the first is not further
from the boundary, then the points agree. -/
theorem centred_eq {x x' : Fin n → I} (hx : 0 < weight (centred x))
    (hle : weight (centred x) ≤ weight (centred x'))
    (h : ∀ i, centred x i * weight (centred x') = centred x' i * weight (centred x)) : x = x' := by
  have habs (i : Fin n) : centred x i ^ 2 ≤ centred x' i ^ 2 := by
    have h' := congrArg (· ^ 2) (h i)
    simp only [mul_pow] at h'
    refine le_of_mul_le_mul_right ?_ (pow_pos hx 2)
    rw [← h']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hle 2) (sq_nonneg _)
  have heq : weight (centred x) = weight (centred x') := hle.antisymm <|
    Finset.prod_le_prod (fun i _ => sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2
      (abs_centred_le x' i))) fun i _ => sub_le_sub_left (habs i) 1
  refine centred_injective (funext fun i => mul_right_cancel₀ hx.ne' ?_)
  rw [← h i, heq]

/-- The map identifies two points only when both lie on the boundary. -/
theorem eq_of_sphereCollapse_eq {x x' : Fin n → I} (h : sphereCollapse n x = sphereCollapse n x') :
    (x ∈ Cube.boundary (Fin n) ∧ x' ∈ Cube.boundary (Fin n)) ∨ x = x' := by
  have h0 : 1 + (sphereCollapse n x).1 0 = 1 + (sphereCollapse n x').1 0 := by rw [h]
  have hs (i : Fin n) : (sphereCollapse n x).1 i.succ = (sphereCollapse n x').1 i.succ := by rw [h]
  rw [one_add_apply_zero, one_add_apply_zero] at h0
  simp only [apply_succ] at hs
  have hd := denominator_pos (centred x)
  have hd' := denominator_pos (centred x')
  rw [← weight_eq_zero_iff, ← weight_eq_zero_iff]
  rcases (weight_nonneg x).eq_or_lt with hw | hw
  · left
    rw [← hw, zero_pow two_ne_zero, mul_zero, mul_zero] at h0
    simpa [hd'.ne', ← hw] using h0.symm
  · right
    have hw' : 0 < weight (centred x') := by
      refine (weight_nonneg x').lt_of_ne fun hw' => ?_
      rw [← hw', zero_pow two_ne_zero, mul_zero, mul_zero] at h0
      simp [hd.ne', hw.ne'] at h0
    have hi (i : Fin n) :
        centred x i * weight (centred x') = centred x' i * weight (centred x) := by
      refine mul_left_cancel₀ (mul_pos (inv_pos.2 hd') hw').ne' ?_
      linear_combination weight (centred x) / 2 * hs i - centred x i / 2 * h0
    rcases le_total (weight (centred x)) (weight (centred x')) with hle | hle
    · exact centred_eq hw hle hi
    · exact (centred_eq hw' hle fun i => (hi i).symm).symm

/-- The map is onto, except that a point misses the base point of the two points of `S^0`. -/
theorem sphereCollapse_surjective : Function.Surjective (sphereCollapse (n + 1)) := by
  rintro ⟨p, hp⟩
  have hsum : p 0 ^ 2 + ∑ i : Fin (n + 1), p i.succ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hp
    simpa [Fin.sum_univ_succ] using hp
  rcases eq_or_ne (1 + p 0) 0 with h | h
  · have h0 : p 0 = -1 := by linarith
    have hs : ∑ i : Fin (n + 1), p i.succ ^ 2 = 0 := by rw [h0] at hsum; linarith
    refine ⟨fun _ => 0, ((sphereCollapse (n + 1)).2 _ ⟨0, Or.inl rfl⟩).trans
      (Subtype.ext (PiLp.ext (Fin.cases ?_ fun i => ?_)))⟩
    · simp [h0]
    · have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 hs i (Finset.mem_univ i)
      simpa using (pow_eq_zero_iff two_ne_zero).1 this |>.symm
  -- a point `r v` of the cube with `r = weight (r v)`, where `v` is the stereographic image of `p`
  let v : Fin (n + 1) → ℝ := fun i => p i.succ / (1 + p 0)
  obtain ⟨r, hr, hv, hrv⟩ : ∃ r, 0 < r ∧ (∀ i, |r * v i| ≤ 1) ∧ weight (fun i => r * v i) = r := by
    have hc : ContinuousOn (fun r => r - ∏ i, max 0 (1 - (r * v i) ^ 2)) (Set.Icc 0 1) := by
      fun_prop
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc zero_le_one hc (show (0 : ℝ) ∈ _ from
      ⟨by simp, sub_nonneg.2 (Finset.prod_le_one (fun _ _ => le_max_left _ _) fun i _ =>
        max_le zero_le_one (sub_le_self _ (sq_nonneg _)))⟩)
    have hr' : r = ∏ i, max 0 (1 - (r * v i) ^ 2) := sub_eq_zero.1 hr0
    have hpos : 0 < r := hr.1.lt_of_ne fun h => by rw [← h] at hr'; simp at hr'
    have hi (i) : 0 < 1 - (r * v i) ^ 2 := by
      by_contra hi
      exact hpos.ne' (hr'.trans (Finset.prod_eq_zero (Finset.mem_univ i)
        (max_eq_left (not_lt.1 hi))))
    refine ⟨r, hpos, fun i => (sq_le_one_iff_abs_le_one _).1 (sub_pos.1 (hi i)).le, ?_⟩
    exact (Finset.prod_congr rfl fun i _ => (max_eq_right (hi i).le).symm).trans hr'.symm
  have hx (i) := abs_le.1 (hv i)
  let x : Fin (n + 1) → I := fun i =>
    ⟨(1 + r * v i) / 2, by linarith [(hx i).1], by linarith [(hx i).2]⟩
  have hxv : centred x = fun i => r * v i := funext fun i => by simp only [centred, x]; ring
  have hV : (1 + ∑ i, v i ^ 2) * (1 + p 0) = 2 := by
    have : (∑ i, v i ^ 2) * (1 + p 0) ^ 2 = 1 - p 0 ^ 2 := by
      rw [← eq_sub_of_add_eq' hsum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_pow, div_mul_cancel₀ _ h]
    exact mul_right_cancel₀ h (by linear_combination this)
  have hD : 0 < r ^ 2 + ∑ i, (r * v i) ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hr 2)
    (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hD' : r ^ 2 + ∑ i, (r * v i) ^ 2 = r ^ 2 * (1 + ∑ i, v i ^ 2) := by
    simp only [mul_pow, ← Finset.mul_sum]; ring
  refine ⟨x, Subtype.ext (PiLp.ext (Fin.cases ?_ fun i => ?_))⟩
  · rw [apply_zero, hxv, hrv, inv_mul_eq_iff_eq_mul₀ hD.ne', hD']
    simp only [mul_pow, ← Finset.mul_sum]
    linear_combination -r ^ 2 * hV
  · rw [apply_succ, hxv, hrv, inv_mul_eq_iff_eq_mul₀ hD.ne', hD']
    have hvi : v i * (1 + p 0) = p i.succ := div_mul_cancel₀ _ h
    change _ = _ * p i.succ
    rw [← hvi]
    linear_combination -r ^ 2 * v i * hV

/-- The map preserves the orientation: the coordinates grow in the same direction. -/
theorem apply_succ_pos_iff {x : Fin n → I} (hx : x ∉ Cube.boundary (Fin n)) (i : Fin n) :
    0 < (sphereCollapse n x).1 i.succ ↔ 1 / 2 < (x i : ℝ) := by
  have hw := (weight_nonneg x).lt_of_ne' fun h => hx ((weight_eq_zero_iff x).1 h)
  rw [apply_succ, mul_pos_iff_of_pos_left (inv_pos.2 (denominator_pos _)),
    mul_pos_iff_of_pos_left (mul_pos two_pos hw), centred, sub_pos, div_lt_iff₀' two_pos]

/-- The base point. -/
abbrev base (n : ℕ) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨-EuclideanSpace.single 0 1, by simp⟩

/-- The class generates the homotopy group. -/
theorem mem_zpowers_sphereGenerator (g : π_ (n + 1) (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
      (base (n + 1))) :
    g ∈ Subgroup.zpowers (sphereGenerator (n + 1)) :=
  Quotient.inductionOn g (GenLoop.homotopyClass_mem_zpowers_of_collapse (sphereCollapse (n + 1))
    sphereCollapse_surjective fun _ _ => eq_of_sphereCollapse_eq)

/-- The class has infinite order, so `π_n(S^n)` is infinite cyclic for `n ≥ 1`. -/
theorem not_isOfFinOrder_sphereGenerator : ¬ IsOfFinOrder (sphereGenerator (n + 1)) :=
  GenLoop.not_isOfFinOrder_homotopyClass_of_collapse (sphereCollapse (n + 1))
    sphereCollapse_surjective fun _ _ => eq_of_sphereCollapse_eq

end Published2.HomotopyGroup.SphereGeneratorSanity

end
