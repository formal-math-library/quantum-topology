import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.StartWalls
import Canon.TangleGeneral.Higher.Proofs.Meets.Squeeze

/-!
# Walls of the images of flat members

Let a map to squeeze carry, after its shear along the axis, a flat form to that of a straight
member whose axis is the image of the axis.  Let the intervals of the member, multiplied by the
factors of the squeeze, be standard: the axis within four, the last time within three and the others
between eight and nine on their sides.  Then the member is between walls: the bound of the map
holds axis and rows, and that of the preimages the coordinates which are not read.

## Main definitions

* `TangleGeneral.Higher.imageBudget p A`: the bounds of the walls.

## Main results

* `TangleGeneral.Higher.SaddlePath.IsSaddle.isWalled_image`: **the images between walls.**
-/

open Set Function

noncomputable section

namespace TangleGeneral.Higher

/-- Twice the coordinates of the values are within the bound of a linear map. -/
theorem two_mul_abs_apply_le_linearBound {p q : ℕ} (L : (Fin p → ℝ) →L[ℝ] (Fin q → ℝ))
    {v : Fin p → ℝ} {C : ℝ} (hv : ∀ a, |v a| ≤ C) (i : Fin q) :
    2 * |L v i| ≤ linearBound L * C := by
  rw [linearBound, Finset.sum_mul]
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) zero_le_two).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [abs_mul, mul_left_comm, mul_comm]
  refine mul_le_mul ?_ (hv a) (abs_nonneg _) (by positivity)
  have hle := Finset.single_le_sum (f := fun i ↦ L (Pi.single a 1) i ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ i)
  nlinarith [sq_nonneg (|L (Pi.single a 1) i| - 1), sq_abs (L (Pi.single a 1) i)]

variable {k n : ℕ} (p : Fin (n + 1 + 1))
  (A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))

/-- **The bounds of the walls of an image.** -/
def imageBudget : WallBudget where
  left := -(4 * axisEntry A)
  right := 4 * axisEntry A
  width := 9 + 11 * shiftBound A
  height := 64
  steep := 64 / (8 + 6 * shiftBound A) ^ 2
  gap := 8 + 6 * shiftBound A
  room := shiftBound A * preimageBound p A

variable {p A}

/-- The shear keeps the axis. -/
theorem axisShift_single_last (hc : axisEntry A ≠ 0) :
    axisShift A (Pi.single (Fin.last (k + n)) 1) = Pi.single (Fin.last (k + n)) 1 := by
  unfold axisEntry at hc
  simp [axisShift, axisEntry, inv_mul_cancel₀ hc]

/-- The values of a flat form: the squares which are not read with the sign less those of the
rows. -/
theorem sum_flatWeight_mul_sq (y : Fin (k + (n + 1)) → ℝ) :
    ∑ r, flatWeight p r * y r ^ 2 =
      restSign p * ∑ r, (if IsRow p r then 0 else 3 * ((n : ℝ) + 2) * y r ^ 2) -
        ∑ r, if IsRow p r then (if r = Fin.last (k + n) then 0 else y r ^ 2) else 0 := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [flatWeight]
  split_ifs <;> ring

variable {δ : ℝ} (h : IsRowPositive p A δ)
include h

/-- The sheared map is onto. -/
theorem IsRowPositive.exists_apply_axisShift_eq (z : Fin (k + (n + 1)) → ℝ) :
    ∃ y, A (axisShift A y) = z := by
  have hinj : Function.Injective (squeezeLinear p A) := by
    simpa using injective_segment_squeezeLinear h (u := 1) ⟨zero_le_one, le_rfl⟩
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective
    (f := (squeezeLinear p A).toLinearMap)).1 hinj fun r ↦ squeezeScale p A r * z r
  refine ⟨y, funext fun r ↦ mul_left_cancel₀ (h.squeezeScale_pos r).ne' ?_⟩
  exact (squeezeLinear_apply y r).symm.trans (congrFun hy r)

/-- The image of the coordinates off the rows is a multiple of them. -/
theorem IsRowPositive.apply_axisShift_offRowPart (y : Fin (k + (n + 1)) → ℝ) :
    A (axisShift A (offRowPart p y)) = δ • offRowPart p y := by
  have hz : ∀ r, IsRow p r → offRowPart p y r = 0 := fun r hr ↦ by
    rw [offRowPart_apply, if_pos hr]
  have e : axisShift A (offRowPart p y) = offRowPart p y := by
    simp [axisShift, h.apply_of_rows _ hz, hz _ (isRow_last p)]
  rw [e, h.apply_of_rows _ hz]

/-- All coordinates of a preimage are within twice the bound of the preimages, where the rows of
the image are within their width and the squares off the rows within the height and the rows. -/
theorem IsRowPositive.abs_le_two_mul_preimageBound {y : Fin (k + (n + 1)) → ℝ}
    (hlast : y (Fin.last (k + n)) = 0)
    (hrows : ∀ r, IsRow p r → r ≠ Fin.last (k + n) →
      |A (axisShift A y) r| ≤ 9 + 11 * shiftBound A)
    (hoff : (∑ r, if IsRow p r then 0 else 3 * ((n : ℝ) + 2) * y r ^ 2) ≤
      64 + ∑ r, if IsRow p r then (if r = Fin.last (k + n) then 0 else y r ^ 2) else 0)
    (r : Fin (k + (n + 1))) : |y r| ≤ 2 * preimageBound p A := by
  have hc := h.axisEntry_pos
  have hb := shiftBound_nonneg (A := A)
  have hl := linearBound_nonneg (Ring.inverse (rowMap p A))
  set M := 4 * axisEntry A + 9 * (1 + shiftBound A) with hM
  set R := linearBound (Ring.inverse (rowMap p A)) * M with hR
  have hM0 : 0 ≤ M := by positivity
  have hR0 : 0 ≤ R := mul_nonneg hl hM0
  have hw : ∀ i, |rowPart p (A (axisShift A y)) i| ≤ 2 * M := fun i ↦ by
    rw [rowPart_apply]
    split_ifs with hi
    · by_cases hl : i = Fin.last (k + n)
      · rw [hl, apply_axisShift_last hc.ne', hlast, mul_zero, abs_zero]
        positivity
      · linarith [hrows i hi hl]
    · simpa using hM0
  have hyR : ∀ i, IsRow p i → |y i| ≤ 2 * R := fun i hi ↦ by
    by_cases hl : i = Fin.last (k + n)
    · rw [hl, hlast, abs_zero]
      positivity
    · linarith [abs_le_of_rowPart_le h hw hi hl]
  set N := (k : ℝ) + ((n : ℝ) + 1)
  have hN : 0 ≤ N := by positivity
  have hsum : (∑ i, if IsRow p i then (if i = Fin.last (k + n) then 0 else y i ^ 2) else 0) ≤
      N * (2 * R) ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ ((2 * R) ^ 2) fun i _ ↦ ?_).trans
      (le_of_eq (by simp [N]))
    split_ifs with hi hi'
    · positivity
    · exact sq_le_sq' (abs_le.1 (hyR i hi)).1 (abs_le.1 (hyR i hi)).2
    · positivity
  show |y r| ≤ 2 * (8 + (N + 1) * (4 + R))
  by_cases hr : IsRow p r
  · nlinarith [hyR r hr, mul_nonneg hN hR0]
  · have hsingle := Finset.single_le_sum
      (f := fun i ↦ if IsRow p i then 0 else 3 * ((n : ℝ) + 2) * y i ^ 2)
      (fun i _ ↦ by split_ifs <;> positivity) (Finset.mem_univ r)
    simp only [if_neg hr] at hsingle
    have hsq : y r ^ 2 ≤ 3 * ((n : ℝ) + 2) * y r ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    nlinarith [mul_nonneg hN hR0, mul_nonneg (mul_nonneg hN hN) (sq_nonneg R),
      mul_nonneg hN (sq_nonneg R)]

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {σ : ℝ}
  {Q : SaddlePath k (n + 1) S T} {K : Fin (k + (n + 1 + 1)) → ℕ}
  {side : ∀ i, Fin (K i + 1) → Bool}

/-- **The images between walls**, the form at least once the flat one. -/
theorem SaddlePath.IsSaddle.isWalled_image (hQ : Q.IsSaddle p σ) (q : S × T)
    {lo hi : ∀ i, Fin (K i + 1) → ℝ} (hc₀ : Q.centre q = 0)
    (hv : Q.speed q = (axisEntry A)⁻¹ • A (Pi.single (Fin.last (k + n)) 1))
    (hrowPart : ∀ y, Q.acrossProj q (A (axisShift A y)) = A (axisShift A y) →
      Q.acrossProj q (A (axisShift A (rowPart p y))) = A (axisShift A (rowPart p y)))
    {t : ℝ} (ht : 1 ≤ t) (hform : ∀ y, Q.acrossProj q (A (axisShift A y)) = A (axisShift A y) →
      Q.form q (A (axisShift A y)) (A (axisShift A y)) = t * ∑ r, flatWeight p r * y r ^ 2)
    (hprofile : ∀ X ∈ Icc (-(4 * axisEntry A)) (4 * axisEntry A), |Q.profile (X, q)| ≤ 61)
    (haxis : ∀ r : Fin (k + (n + 1)), (r : ℕ) + 1 = k + (n + 1) →
      -4 ≤ squeezeScale p A r * lo r.castSucc 0 ∧
        squeezeScale p A r * hi r.castSucc (Fin.last _) ≤ 4)
    (hlast : -3 ≤ lo (Fin.last (k + (n + 1))) 0 ∧
      hi (Fin.last (k + (n + 1))) (Fin.last _) ≤ 3)
    (hother : ∀ r : Fin (k + (n + 1)), (r : ℕ) + 1 < k + (n + 1) →
      -9 ≤ squeezeScale p A r * lo r.castSucc 0 ∧
        squeezeScale p A r * hi r.castSucc (Fin.last _) ≤ 9 ∧ ∀ j,
          (side r.castSucc j = true → 8 ≤ squeezeScale p A r * lo r.castSucc j) ∧
            (side r.castSucc j = false → squeezeScale p A r * hi r.castSucc j ≤ -8)) :
    IsWalled p side (imageBudget p A) (Q.member q lo hi) := by
  have hc := h.axisEntry_pos
  have hb := shiftBound_nonneg (A := A)
  have hP : 8 ≤ preimageBound p A := by
    have hl := linearBound_nonneg (Ring.inverse (rowMap p A))
    unfold preimageBound
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + ((n : ℝ) + 1) + 1)
      (by positivity : (0 : ℝ) ≤ 4 + linearBound (Ring.inverse (rowMap p A)) *
        (4 * axisEntry A + 9 * (1 + shiftBound A)))]
  have hne : ∀ {r : Fin (k + (n + 1))}, (r : ℕ) + 1 < k + (n + 1) → r ≠ Fin.last (k + n) :=
    fun {r} hr e ↦ by simp [e] at hr; omega
  -- the scale of a row, that of a coordinate which is not read
  have hrowScale : ∀ r : Fin (k + (n + 1)), IsLowerRow p r →
      squeezeScale p A r = (1 + shiftBound A)⁻¹ := fun r hr ↦ by
    rw [squeezeScale, if_pos ⟨hr.1, hr.2.1⟩, if_neg (hne hr.2.2)]
  have hoffScale : ∀ r : Fin (k + (n + 1)), IsUnread p r →
      squeezeScale p A r = (1 + shiftBound A * preimageBound p A)⁻¹ := fun r hr ↦ by
    refine (if_neg fun e ↦ ?_)
    rcases hr with e' | e' <;> have := e.1 <;> have := e.2 <;> omega
  -- the axis
  have hbase : ∀ X ∈ Icc (-(4 * axisEntry A)) (4 * axisEntry A), ∀ r,
      |Q.centre q r + X * Q.speed q r| ≤ 2 * shiftBound A := fun X hX r ↦ by
    have hv' : ∀ i, |((X / axisEntry A) • Pi.single (Fin.last (k + n)) (1 : ℝ)) i| ≤ 4 :=
      fun i ↦ by
        rcases eq_or_ne i (Fin.last (k + n)) with rfl | hi
        · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, abs_le]
          exact ⟨by rw [le_div_iff₀ hc]; linarith [hX.1], by rw [div_le_iff₀ hc]; linarith [hX.2]⟩
        · simp [hi]
    have e := two_mul_abs_apply_le_linearBound (A.comp (axisShift A)) hv' r
    rw [ContinuousLinearMap.comp_apply, map_smul, axisShift_single_last hc.ne', map_smul,
      Pi.smul_apply, smul_eq_mul] at e
    rw [hc₀, hv, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      ← div_eq_mul_inv]
    change _ ≤ shiftBound A * 4 at e
    linarith
  have hscale : ∀ x : ℝ, |x| ≤ |t * x| := fun x ↦ by
    rw [abs_mul, abs_of_pos (zero_lt_one.trans_le ht)]
    exact le_mul_of_one_le_left (abs_nonneg _) ht
  refine hQ.isWalled_of_bounds q (by norm_num) (by positivity) (fun r hr ↦ ?_)
    (fun X hX ↦ ?_) (fun r hr X hX ↦ ?_) (fun r hr j X hX ↦ ?_) (fun r hr j X hX ↦ ?_)
    (fun z hz hst hH r hr ↦ ?_) fun z hz hw hH r hr ↦ ?_
  · obtain rfl : r = Fin.last (k + n) := Fin.ext (by simp; omega)
    have e := haxis _ hr
    rw [squeezeScale, if_pos (isRow_last p), if_pos rfl, inv_mul_le_iff₀ hc,
      le_inv_mul_iff₀ hc] at e
    exact ⟨by linarith [e.1], by linarith [e.2]⟩
  · obtain ⟨l₁, l₂⟩ := abs_le.1 (hprofile X hX)
    constructor <;> linarith [hlast.1, hlast.2]
  · obtain ⟨e₁, e₂, -⟩ := hother r hr.2.2
    rw [hrowScale r hr, le_inv_mul_iff₀ (by positivity)] at e₁
    rw [hrowScale r hr, inv_mul_le_iff₀ (by positivity)] at e₂
    obtain ⟨l₁, l₂⟩ := abs_le.1 (hbase X hX r)
    constructor <;> linarith
  · obtain ⟨l₁, l₂⟩ := abs_le.1 (hbase X hX r)
    obtain ⟨e₁, e₂⟩ := (hother r hr.2.2).2.2 j
    rw [hrowScale r hr, le_inv_mul_iff₀ (by positivity)] at e₁
    rw [hrowScale r hr, inv_mul_le_iff₀ (by positivity)] at e₂
    exact ⟨fun e ↦ by linarith [e₁ e], fun e ↦ by linarith [e₂ e]⟩
  · obtain ⟨l₁, l₂⟩ := abs_le.1 (hbase X hX r)
    have hr' : (r : ℕ) + 1 < k + (n + 1) := by rcases hr with e | e <;> omega
    obtain ⟨e₁, e₂⟩ := (hother r hr').2.2 j
    have hpos : 0 < 1 + shiftBound A * preimageBound p A := by positivity
    rw [hoffScale r hr, le_inv_mul_iff₀ hpos] at e₁
    rw [hoffScale r hr, inv_mul_le_iff₀ hpos] at e₂
    exact ⟨fun e ↦ by nlinarith [e₁ e, mul_le_mul_of_nonneg_left hP hb],
      fun e ↦ by nlinarith [e₂ e, mul_le_mul_of_nonneg_left hP hb]⟩
  · -- where the form is stationary the preimage is on the rows
    obtain ⟨y, rfl⟩ := h.exists_apply_axisShift_eq z
    set T : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) := A.comp (axisShift A)
    change Q.acrossProj q (T y) = T y at hz
    have hlast : y (Fin.last (k + n)) = 0 := by
      have e := hQ.across_axis q _ hz (Fin.last (k + n)) (by simp; omega)
      change A (axisShift A y) _ = 0 at e
      rw [apply_axisShift_last hc.ne'] at e
      exact (mul_eq_zero.1 e).resolve_left hc.ne'
    have hsplit : T (offRowPart p y) = T y - T (rowPart p y) := by
      rw [← map_sub]
      simp [rowPart]
    have hoffA : Q.acrossProj q (T (offRowPart p y)) = T (offRowPart p y) := by
      rw [hsplit, map_sub, hz, show Q.acrossProj q (T (rowPart p y)) = T (rowPart p y) from
        hrowPart y hz]
    have hfix : Q.restProj q (T (offRowPart p y)) = T (offRowPart p y) :=
      hQ.rest_fix q _ hoffA fun a ha ↦ by
        show A (axisShift A (offRowPart p y)) a = 0
        rw [h.apply_axisShift_offRowPart, Pi.smul_apply, offRowPart_apply,
          if_pos ⟨ha.1, ha.2.1⟩, smul_zero]
    have hzero : Q.form q (T y) (T (offRowPart p y)) = 0 := hfix ▸ hst (T (offRowPart p y))
    have e := hform (rowPart p y) (hrowPart y hz)
    change Q.form q (T (rowPart p y)) (T (rowPart p y)) = _ at e
    rw [show T (rowPart p y) = T y - T (offRowPart p y) by rw [hsplit]; abel, map_sub, map_sub,
      sub_apply, sub_apply, hzero, hQ.symm q (T (offRowPart p y)) (T y), hzero,
      show Q.form q (T y) (T y) = _ from hform y hz,
      show Q.form q (T (offRowPart p y)) (T (offRowPart p y)) = _ from hform _ hoffA] at e
    replace e : (∑ a, flatWeight p a * y a ^ 2) + ∑ a, flatWeight p a * offRowPart p y a ^ 2 =
        ∑ a, flatWeight p a * rowPart p y a ^ 2 :=
      mul_left_cancel₀ (zero_lt_one.trans_le ht).ne' (by rw [mul_add]; linarith)
    have hoff : ∑ a, (if IsRow p a then 0 else 3 * ((n : ℝ) + 2) * y a ^ 2) = 0 := by
      have e₁ : ∑ a, flatWeight p a * rowPart p y a ^ 2 +
          ∑ a, flatWeight p a * offRowPart p y a ^ 2 = ∑ a, flatWeight p a * y a ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [rowPart_apply, offRowPart_apply]
        split_ifs <;> ring
      have e₂ : ∑ a, flatWeight p a * offRowPart p y a ^ 2 = restSign p *
          ∑ a, if IsRow p a then 0 else 3 * ((n : ℝ) + 2) * y a ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [offRowPart_apply, flatWeight]
        split_ifs <;> ring
      have hs : restSign p ≠ 0 := by unfold restSign; split_ifs <;> norm_num
      exact (mul_eq_zero.1 (by linarith : restSign p * _ = 0)).resolve_left hs
    have hrowsum : ∑ a, (if IsRow p a then (if a = Fin.last (k + n) then 0 else y a ^ 2) else 0) ≤
        64 := by
      rw [hform y hz] at hH
      have e := (abs_le.1 ((hscale _).trans hH)).1
      rw [sum_flatWeight_mul_sq, hoff] at e
      linarith
    have hy : ∀ a, |y a| ≤ 8 := fun a ↦ by
      refine abs_le_of_sq_le_sq ?_ (by norm_num)
      by_cases ha : IsRow p a
      · rcases eq_or_ne a (Fin.last (k + n)) with rfl | hl
        · rw [hlast]; norm_num
        · have := Finset.single_le_sum
            (f := fun a ↦ if IsRow p a then (if a = Fin.last (k + n) then 0 else y a ^ 2) else 0)
            (fun a _ ↦ by split_ifs <;> positivity) (Finset.mem_univ a)
          simp only [if_pos ha, if_neg hl] at this
          linarith
      · have := (Finset.sum_eq_zero_iff_of_nonneg
          (fun a _ ↦ by split_ifs <;> positivity)).1 hoff a (Finset.mem_univ a)
        rw [if_neg ha] at this
        nlinarith [sq_nonneg (y a), Nat.cast_nonneg (α := ℝ) n]
    have e' : 2 * |A (axisShift A y) r| ≤ shiftBound A * 8 :=
      two_mul_abs_apply_le_linearBound T hy r
    linarith
  · obtain ⟨y, rfl⟩ := h.exists_apply_axisShift_eq z
    have hlast : y (Fin.last (k + n)) = 0 := by
      have e := hQ.across_axis q _ hz (Fin.last (k + n)) (by simp; omega)
      rw [apply_axisShift_last hc.ne'] at e
      exact (mul_eq_zero.1 e).resolve_left hc.ne'
    have hoff : (∑ a, if IsRow p a then 0 else 3 * ((n : ℝ) + 2) * y a ^ 2) ≤
        64 + ∑ a, if IsRow p a then (if a = Fin.last (k + n) then 0 else y a ^ 2) else 0 := by
      rw [hform y hz] at hH
      obtain ⟨e₁, e₂⟩ := abs_le.1 ((hscale _).trans hH)
      rw [sum_flatWeight_mul_sq] at e₁ e₂
      have hR : 0 ≤ ∑ a, if IsRow p a then (if a = Fin.last (k + n) then 0 else y a ^ 2) else 0 :=
        Finset.sum_nonneg fun a _ ↦ by split_ifs <;> positivity
      unfold restSign at e₁ e₂
      split_ifs at e₁ e₂ <;> linarith
    have hy := h.abs_le_two_mul_preimageBound hlast (fun a ha hl ↦ hw a ⟨ha.1, ha.2,
      lt_of_le_of_ne (by omega) fun e ↦ hl (Fin.ext (by simp; omega))⟩) hoff
    have e : 2 * |A (axisShift A y) r| ≤ shiftBound A * (2 * preimageBound p A) :=
      two_mul_abs_apply_le_linearBound (A.comp (axisShift A)) hy r
    linarith

end TangleGeneral.Higher
