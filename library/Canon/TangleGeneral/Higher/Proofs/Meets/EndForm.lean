import Canon.TangleGeneral.Higher.Proofs.Birth.DualPath
import Canon.TangleGeneral.Higher.Proofs.Meets.MeetMark

/-!
# The squeezed models as ends of straight moves

Without the diagonal factors, which the weights undo, the start of a long box of a meet is the
image of a flat birth by the map of its dual framing after the shear along the axis.  This image is
a straight member: its framing is that of the map, its rows are those of unchanged coordinates on
this framing, which read the sheared rows, and its product is that of the coordinates before the
map.  The model at the scale of the flat weights is then the flat height, and the slopes of the
meet allow it where the shifted slopes are positive near the rows.

## Main definitions

* `TangleGeneral.Higher.slopeMatrix p g`: the rows up to the axis of a matrix.
* `TangleGeneral.Higher.meetEndFraming`, `meetEndProduct`: **the framing and product of the end.**

## Main results

* `TangleGeneral.Higher.dualRows_meetEndFraming`, `rest_meetEndFraming`: the rows and the rest.
* `TangleGeneral.Higher.meetEndForm_eq_flatHeight`: **the model is the flat height.**
* `TangleGeneral.Higher.pairing_meetEndFraming`, `meetEndForm_allowed`: **the slopes allow it.**
-/

open Matrix Set

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} (p : Fin (n + 2))

/-- The rows up to the axis of a matrix. -/
def slopeMatrix (g : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ) :
    Matrix (Fin ((p : ℕ) + 1)) (Fin (k + (n + 1))) ℝ :=
  g.submatrix (slopeRow p ∘ rowAt p) id

/-- Its values. -/
theorem slopeMatrix_mulVec (g : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    (y : Fin (k + (n + 1)) → ℝ) : slopeMatrix p g *ᵥ y = slopeCoords p (g *ᵥ y) ∘ rowAt p :=
  rfl

variable {p} (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
  (L : (Fin (rowCount p) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ))

/-- **The framing at the end**: that of the map. -/
def meetEndFraming : Matrix (Fin (k + (n + 1))) (Fin ((p : ℕ) + 1)) ℝ :=
  (LinearMap.toMatrix' (D.comp L).toLinearMap).submatrix id (rowAt p)

/-- The map of a framing after its shear along the axis. -/
abbrev shearedMap (δ : ℝ) : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  (meetLinear p D L δ).comp (axisShift (meetLinear p D L δ))

/-- **The product at the end**: that of the coordinates before the map and the shear. -/
def meetEndProduct (δ : ℝ) : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ :=
  ((LinearMap.toMatrix' (shearedMap D L δ).toLinearMap)⁻¹)ᵀ *
    (LinearMap.toMatrix' (shearedMap D L δ).toLinearMap)⁻¹

omit D L in
/-- Below the top axis the rows are those of the coordinates up to the axis. -/
theorem bijective_rowAt (hp : (p : ℕ) ≤ n) : Function.Bijective (rowAt p) := by
  have e : rowAt p = ⇑(finCongr (rowCount_of_le hp).symm) :=
    funext fun a ↦ Fin.ext (by simp [rowAt, rowCount_of_le hp])
  rw [e]
  exact Equiv.bijective _

omit D L in
/-- Products are read at the coordinates up to the axis. -/
theorem dotProduct_comp_rowAt (hp : (p : ℕ) ≤ n) (u v : Fin (rowCount p) → ℝ) :
    (u ∘ rowAt p) ⬝ᵥ (v ∘ rowAt p) = u ⬝ᵥ v :=
  (bijective_rowAt hp).sum_comp fun a ↦ u a * v a

/-- The values of the framing. -/
theorem meetEndFraming_mulVec (hp : (p : ℕ) ≤ n) (w : Fin (rowCount p) → ℝ) :
    meetEndFraming D L *ᵥ (w ∘ rowAt p) = D (L w) := by
  refine Eq.trans (funext fun r ↦ ?_) (LinearMap.toMatrix'_mulVec (D.comp L).toLinearMap w)
  exact (bijective_rowAt hp).sum_comp fun a ↦
    LinearMap.toMatrix' (D.comp L).toLinearMap r a * w a

/-- **The slopes of dual framings pair positively on it.** -/
theorem pairing_meetEndFraming (hp : (p : ℕ) ≤ n)
    {g : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
    (h : ∀ z, z ≠ 0 → 0 < meetPairing p g D L z) (z : Fin ((p : ℕ) + 1) → ℝ) (hz : z ≠ 0) :
    0 < slopeMatrix p g *ᵥ (meetEndFraming D L *ᵥ z) ⬝ᵥ z := by
  obtain ⟨w, rfl⟩ : ∃ w, z = w ∘ rowAt p :=
    ⟨z ∘ (Equiv.ofBijective _ (bijective_rowAt hp)).symm, funext fun a ↦
      (congrArg z (Equiv.ofBijective_symm_apply_apply _ _ a)).symm⟩
  rw [meetEndFraming_mulVec D L hp, slopeMatrix_mulVec, dotProduct_comp_rowAt hp]
  exact h w fun e ↦ hz (by rw [e]; rfl)

omit D L in
/-- The shear keeps the coordinates off the rows. -/
theorem offRowPart_axisShift (A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (y : Fin (k + (n + 1)) → ℝ) : offRowPart p (axisShift A y) = offRowPart p y :=
  funext fun r ↦ by
    by_cases hr : IsRow p r
    · rw [offRowPart_apply, offRowPart_apply, if_pos hr, if_pos hr]
    · rw [offRowPart_apply, offRowPart_apply, if_neg hr, if_neg hr,
        axisShift_apply_of_ne y fun e ↦ hr (by rw [e]; exact isRow_last p)]

variable {D L} {δ : ℝ} (hp : (p : ℕ) ≤ n)
  (h1 : ∀ z, z ≠ 0 → 0 < meetPairing (k := k) p 1 D L z) (hδ : 0 < δ)
include hp h1

omit hp h1 in
/-- Vectors which only have coordinates off the rows are not sheared. -/
theorem axisShift_meetLinear_offRowPart (δ : ℝ) (y : Fin (k + (n + 1)) → ℝ) :
    axisShift (meetLinear p D L δ) (offRowPart p y) = offRowPart p y :=
  funext fun r ↦ by
    rcases eq_or_ne r (Fin.last (k + n)) with rfl | hr
    · simp [axisShift, meetLinear_last_eq_zero (D := D) (L := L)
        (y := offRowPart p y) (fun r hr ↦ by simp [offRowPart_apply, hr]) δ,
        offRowPart_apply, if_pos (isRow_last p)]
    · exact axisShift_apply_of_ne _ hr

/-- **The rows at the end read the sheared rows.** -/
theorem dualRows_meetEndFraming (δ : ℝ) (y : Fin (k + (n + 1)) → ℝ) :
    dualRows (slopeMatrix p 1) (meetEndFraming D L) *ᵥ shearedMap D L δ y =
      slopeCoords p (axisShift (meetLinear p D L δ) y) ∘ rowAt p := by
  have hu : IsUnit (slopeMatrix p 1 * meetEndFraming D L).det :=
    isUnit_det_mul_framing (pairing_meetEndFraming D L hp h1)
  set z := slopeCoords p (axisShift (meetLinear p D L δ) y)
  have e : slopeMatrix p 1 *ᵥ shearedMap D L δ y =
      (slopeMatrix p 1 * meetEndFraming D L) *ᵥ (z ∘ rowAt p) := by
    rw [← mulVec_mulVec, meetEndFraming_mulVec D L hp, slopeMatrix_mulVec, slopeMatrix_mulVec,
      one_mulVec, one_mulVec]
    exact congrArg (· ∘ rowAt p) (slopeCoords_meetLinear δ _)
  rw [dualRows, ← mulVec_mulVec, e, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]

/-- **The rest is the image of the coordinates off the rows.** -/
theorem rest_meetEndFraming (δ : ℝ) (y : Fin (k + (n + 1)) → ℝ) :
    shearedMap D L δ y -
        (meetEndFraming D L * dualRows (slopeMatrix p 1) (meetEndFraming D L)) *ᵥ
          shearedMap D L δ y =
      shearedMap D L δ (offRowPart p y) := by
  rw [← mulVec_mulVec, dualRows_meetEndFraming hp h1, meetEndFraming_mulVec D L hp, shearedMap,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    axisShift_meetLinear_offRowPart]
  have hs : slopeCoords p (offRowPart p y) = 0 := funext fun a ↦ by
    simp [slopeCoords, offRowPart_apply, isRow_slopeRow (k := k) a]
  have ho : offRowPart p (offRowPart p y) = offRowPart p y := funext fun r ↦ by
    rw [offRowPart_apply]
    split_ifs with hr <;> simp [offRowPart_apply, hr]
  simp only [meetLinear, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, hs,
    ho, map_zero, zero_add, offRowPart_axisShift]
  abel

include hδ

omit hp in
/-- The map and the shear are invertible. -/
theorem isUnit_det_shearedMap :
    IsUnit (LinearMap.toMatrix' (shearedMap D L δ).toLinearMap).det := by
  set A := meetLinear p D L δ
  have hinjA : Function.Injective A := by
    simpa [zero_smul] using injective_segment_meetLinear h1 hδ (t := 1) ⟨zero_le_one, le_rfl⟩
  have hc := (isRowPositive_meetLinear h1 hδ).axisEntry_pos.ne'
  have hinjU : Function.Injective (axisShift A) := (injective_iff_map_eq_zero _).2 fun y hy ↦ by
    have hlast : y (Fin.last (k + n)) = 0 := by
      have e := apply_axisShift_last hc y
      rw [hy, map_zero] at e
      exact (mul_eq_zero.1 e.symm).resolve_left hc
    funext r
    rcases eq_or_ne r (Fin.last (k + n)) with rfl | hr
    · exact hlast
    · rw [← axisShift_apply_of_ne (A := A) y hr, hy]
  refine (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 fun x y e ↦ ?_)
  rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at e
  exact hinjU (hinjA e)

omit hp in
/-- The product of moved vectors is that of the vectors. -/
theorem dotProduct_meetEndProduct (x y : Fin (k + (n + 1)) → ℝ) :
    shearedMap D L δ x ⬝ᵥ meetEndProduct D L δ *ᵥ shearedMap D L δ y = x ⬝ᵥ y := by
  set M := LinearMap.toMatrix' (shearedMap D L δ).toLinearMap with hM
  have e : ∀ v, M⁻¹ *ᵥ shearedMap D L δ v = v := fun v ↦ by
    rw [show shearedMap D L δ v = M *ᵥ v from (LinearMap.toMatrix'_mulVec _ _).symm,
      mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_shearedMap h1 hδ), one_mulVec]
  rw [meetEndProduct, ← hM, ← mulVec_mulVec, dotProduct_mulVec _ (M⁻¹)ᵀ, vecMul_transpose, e, e]

omit hp in
/-- **It is an inner product.** -/
theorem posDef_meetEndProduct : (meetEndProduct D L δ).PosDef := by
  set M := LinearMap.toMatrix' (shearedMap D L δ).toLinearMap
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun {x} hx ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, meetEndProduct, transpose_mul,
      transpose_transpose]
  · rw [star_trivial, meetEndProduct, ← mulVec_mulVec, dotProduct_mulVec _ (M⁻¹)ᵀ,
      vecMul_transpose]
    refine dotProduct_self_pos fun e ↦ hx ?_
    have h := congrArg (M *ᵥ ·) e
    simp only [mulVec_mulVec, mulVec_zero] at h
    rwa [mul_nonsing_inv _ (isUnit_det_shearedMap h1 hδ), one_mulVec] at h

/-- The squares of the rest and of the rows but the last, on moved vectors. -/
theorem meetEndForm_shearedMap (y : Fin (k + (n + 1)) → ℝ) :
    let x := shearedMap D L δ y
    let B := dualRows (slopeMatrix p 1) (meetEndFraming D L)
    let z := x - (meetEndFraming D L * B) *ᵥ x
    let s := slopeCoords p y ∘ rowAt p
    z ⬝ᵥ meetEndProduct D L δ *ᵥ z = offRowPart p y ⬝ᵥ offRowPart p y ∧
      B *ᵥ x ⬝ᵥ B *ᵥ x - (B *ᵥ x) (Fin.last (p : ℕ)) * (B *ᵥ x) (Fin.last (p : ℕ)) =
        s ⬝ᵥ s - s (Fin.last (p : ℕ)) * s (Fin.last (p : ℕ)) := by
  intro x B z s
  refine ⟨by rw [show z = shearedMap D L δ (offRowPart p y) from rest_meetEndFraming hp h1 δ y,
    dotProduct_meetEndProduct h1 hδ], ?_⟩
  rw [show B *ᵥ x = slopeCoords p (axisShift (meetLinear p D L δ) y) ∘ rowAt p from
    dualRows_meetEndFraming hp h1 δ y]
  simp only [dotProduct, Fin.sum_univ_castSucc]
  rw [add_sub_cancel_right, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have e : slopeCoords p (axisShift (meetLinear p D L δ) y) (rowAt p a.castSucc) =
      slopeCoords p y (rowAt p a.castSucc) :=
    axisShift_apply_of_ne y (slopeRow_castSucc_ne_last hp a)
  simp only [s, Function.comp_apply, e]

omit hp h1 hδ D L in
/-- The weighted squares are those of the coordinates off the rows, with their sign and weight,
less those of the rows but the axis. -/
theorem sum_flatWeight_eq_dotProduct (p : Fin (n + 2)) (y : Fin (k + (n + 1)) → ℝ) :
    ∑ r, flatWeight p r * y r ^ 2 =
      restSign p * (3 * ((n : ℝ) + 2)) * (offRowPart p y ⬝ᵥ offRowPart p y) -
        (y ⬝ᵥ rowPart p y - y (Fin.last (k + n)) * y (Fin.last (k + n))) := by
  have hsingle : y (Fin.last (k + n)) * y (Fin.last (k + n)) =
      ∑ r : Fin (k + (n + 1)), if r = Fin.last (k + n) then y r * y r else 0 := by
    simp [Finset.sum_ite_eq']
  rw [hsingle]
  simp only [dotProduct, rowPart_apply, offRowPart_apply, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hl : r = Fin.last (k + n)
  · have hr : IsRow p r := hl ▸ isRow_last p
    rw [flatWeight, if_pos hr, if_pos hl]
    simp only [if_pos hr, if_pos hl]
    ring
  · by_cases hr : IsRow p r
    · rw [flatWeight, if_pos hr, if_neg hl]
      simp only [if_pos hr, if_neg hl]
      ring
    · rw [flatWeight, if_neg hr]
      simp only [if_neg hr, if_neg hl]
      ring

/-- **The model at the end is the flat height**, below the top axis. -/
theorem meetEndForm_eq_flatHeight {l : ℕ}
    (μ : ℝ × (Fin (l + 1) → ℝ) → ℝ) (y : Fin (k + (n + 1)) → ℝ) (u : Fin (l + 1) → ℝ) :
    let x := shearedMap D L δ y
    let B := dualRows (slopeMatrix p 1) (meetEndFraming D L)
    let z := x - (meetEndFraming D L * B) *ᵥ x
    flatHeight p μ (y, u) = μ (y (Fin.last (k + n)), u) + 6 * ((n : ℝ) + 2) / 2 *
      (z ⬝ᵥ meetEndProduct D L δ *ᵥ z - (3 * ((n : ℝ) + 2))⁻¹ *
        (B *ᵥ x ⬝ᵥ B *ᵥ x - (B *ᵥ x) (Fin.last (p : ℕ)) * (B *ᵥ x) (Fin.last (p : ℕ)))) := by
  intro x B z
  obtain ⟨hz, hS⟩ := meetEndForm_shearedMap hp h1 hδ y
  rw [hz, hS, dotProduct_comp_rowAt hp, slopeCoords_dotProduct, Function.comp_apply]
  have hlast : (slopeRow p (rowAt p (Fin.last (p : ℕ))) : Fin (k + (n + 1))) = Fin.last (k + n) :=
    Fin.ext (by simp [slopeRow, rowAt, rowCount_of_le hp]; omega)
  have hne : p ≠ Fin.last (n + 1) := fun e ↦ by simp [e] at hp
  show μ (y (Fin.last (k + n)), u) + _ = _
  rw [sum_flatWeight_eq_dotProduct, restSign, if_neg hne, one_mul,
    show slopeCoords p y (rowAt p (Fin.last (p : ℕ))) = y (Fin.last (k + n)) from
    congrArg y hlast]
  have : (3 : ℝ) * ((n : ℝ) + 2) ≠ 0 := by positivity
  field_simp
  ring

/-- **A slope whose shift is positive near the rows allows the model**, with second derivatives
along the axis above minus the bound in the coordinates before the map. -/
theorem meetEndForm_allowed
    {g : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} {C ε c : ℝ} (hε : 0 ≤ ε) (hC : ε ≤ C)
    (hc : -C ≤ c * axisEntry (meetLinear p D L δ) ^ 2)
    (hpos : IsPositiveNearRows p (shiftedSlope g (meetLinear p D L δ)) C)
    {x : Fin (k + (n + 1)) → ℝ} (hx : x ≠ 0) :
    let B := dualRows (slopeMatrix p 1) (meetEndFraming D L)
    let z := x - (meetEndFraming D L * B) *ᵥ x
    let G := splitProduct (meetEndFraming D L) B (meetEndProduct D L δ)
    z ⬝ᵥ G *ᵥ z - ε *
        (B *ᵥ x ⬝ᵥ B *ᵥ x - (B *ᵥ x) (Fin.last (p : ℕ)) * (B *ᵥ x) (Fin.last (p : ℕ))) +
        c * (slopeMatrix p 1 *ᵥ x) (Fin.last (p : ℕ)) ^ 2 ≤ 0 →
      0 < slopeMatrix p g *ᵥ x ⬝ᵥ B *ᵥ x := by
  intro B z G hle
  set M := LinearMap.toMatrix' (shearedMap D L δ).toLinearMap
  have hM := isUnit_det_shearedMap h1 hδ
  obtain ⟨y, rfl⟩ : ∃ y, shearedMap D L δ y = x := ⟨M⁻¹ *ᵥ x, by
    rw [show shearedMap D L δ (M⁻¹ *ᵥ x) = M *ᵥ (M⁻¹ *ᵥ x) from
      (LinearMap.toMatrix'_mulVec _ _).symm, mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]⟩
  obtain ⟨hz, hS⟩ := meetEndForm_shearedMap hp h1 hδ y
  have hBL : B * meetEndFraming D L = 1 :=
    dualRows_mul (isUnit_det_mul_framing (pairing_meetEndFraming D L hp h1))
  have hPz : (meetEndFraming D L * B) *ᵥ z = 0 := by
    rw [mulVec_sub, mulVec_mulVec, Matrix.mul_assoc (meetEndFraming D L) B,
      ← Matrix.mul_assoc B (meetEndFraming D L), hBL, Matrix.one_mul, sub_self]
  have hGz : z ⬝ᵥ G *ᵥ z = offRowPart p y ⬝ᵥ offRowPart p y := by
    rw [dotProduct_splitProduct, hPz, mulVec_zero, dotProduct_zero, zero_add, sub_zero]
    exact hz
  have hlast : (slopeRow p (rowAt p (Fin.last (p : ℕ))) : Fin (k + (n + 1))) = Fin.last (k + n) :=
    Fin.ext (by simp [slopeRow, rowAt, rowCount_of_le hp]; omega)
  have ht : (slopeMatrix p 1 *ᵥ shearedMap D L δ y) (Fin.last (p : ℕ)) =
      axisEntry (meetLinear p D L δ) * slopeCoords p y (rowAt p (Fin.last (p : ℕ))) := by
    rw [slopeMatrix_mulVec, one_mulVec, Function.comp_apply]
    show shearedMap D L δ y (slopeRow p _) = _ * y (slopeRow p _)
    rw [hlast]
    exact apply_axisShift_last (isRowPositive_meetLinear h1 hδ).axisEntry_pos.ne' y
  rw [hGz, hS, ht, dotProduct_comp_rowAt hp, Function.comp_apply] at hle
  have hy : y ≠ 0 := fun e ↦ hx (by rw [e, map_zero])
  have key := hpos y hy <| by
    set s := slopeCoords p y
    set e := s (rowAt p (Fin.last (p : ℕ)))
    have h0 : e * e ≤ s ⬝ᵥ s :=
      Finset.single_le_sum (f := fun a ↦ s a * s a) (fun a _ ↦ mul_self_nonneg (s a))
        (Finset.mem_univ _)
    nlinarith [mul_le_mul_of_nonneg_right hC (sub_nonneg.2 h0),
      mul_le_mul_of_nonneg_right hc (mul_self_nonneg e)]
  rw [slopeCoords_shiftedSlope (fun w hw ↦ meetLinear_last_eq_zero hw δ)] at key
  rw [slopeMatrix_mulVec, show B *ᵥ shearedMap D L δ y =
    slopeCoords p (axisShift (meetLinear p D L δ) y) ∘ rowAt p from
      dualRows_meetEndFraming hp h1 δ y, dotProduct_comp_rowAt hp]
  exact key

end TangleGeneral.Higher

end
