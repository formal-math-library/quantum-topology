import Canon.TangleGeneral.Higher.Proofs.Birth.DualReadings
import Canon.TangleGeneral.Higher.Proofs.Meets.MeetMark
import Canon.TangleGeneral.Higher.Proofs.Meets.SlopeMatrixRows
import Canon.TangleGeneral.Higher.Proofs.Meets.TopSqueezedSign
import Canon.TangleGeneral.Higher.Proofs.Pairs.FlatMarks

/-!
# The values at the end of a move to a chosen map

The mark carried by a chosen map of a meet after its shear reads the lifts along a slope by the
product of the map plus the square of the slope times that of the coordinate along the axis.  This
product is split along the framing of the map and agrees with that of the map off the axis.  So a
move of framings which ends at it, over a source whose plane is the lift along that slope, has
exactly this mark as value at the end.

## Main definitions

* `TangleGeneral.Higher.meetValueProduct`: **the product read by the carried mark.**

## Main results

* `TangleGeneral.Higher.weightedDot_carriedMark`, `dotProduct_carriedMark`: its readings.
* `TangleGeneral.Higher.splitProduct_meetValueProduct`: the product is split.
* `TangleGeneral.Higher.DualEnds.valueAt_eq_carriedMark`: **the value at the end is the mark.**
-/

open Matrix HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Continuous (Plane)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 2)}

/-- **The product read on lifts along a slope by the carried mark**: that of the coordinates before
the map plus the square of the slope on the coordinate along the axis. -/
def meetValueProduct (F : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (L : (Fin (rowCount p) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)) (δ a : ℝ) :
    Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ :=
  meetEndProduct F L δ +
    a ^ 2 • vecMulVec (Pi.single (Fin.last (k + n)) 1) (Pi.single (Fin.last (k + n)) 1)

variable {F : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
  {L : (Fin (rowCount p) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)} {δ a : ℝ}

/-- Its values. -/
theorem dotProduct_meetValueProduct (x y : Fin (k + (n + 1)) → ℝ) :
    x ⬝ᵥ meetValueProduct F L δ a *ᵥ y = x ⬝ᵥ meetEndProduct F L δ *ᵥ y +
      a ^ 2 * (x (Fin.last (k + n)) * y (Fin.last (k + n))) := by
  rw [meetValueProduct, add_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, single_one_dotProduct,
    dotProduct_single_one, smul_eq_mul]

/-- **Off the axis it is that of the map.** -/
theorem dotProduct_meetValueProduct_of_last {x : Fin (k + (n + 1)) → ℝ}
    (hx : x (Fin.last (k + n)) = 0) :
    x ⬝ᵥ meetValueProduct F L δ a *ᵥ x = x ⬝ᵥ meetEndProduct F L δ *ᵥ x := by
  simp [dotProduct_meetValueProduct, hx]

/-- It is smooth in the parameter. -/
theorem contDiff_meetValueProduct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Fs : E → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    {Ls : E → (Fin (rowCount p) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)} {δs as : E → ℝ}
    (hG : ∀ b c, ContDiff ℝ ∞ fun u ↦ meetEndProduct (Fs u) (Ls u) (δs u) b c)
    (ha : ContDiff ℝ ∞ as) (b c : Fin (k + (n + 1))) :
    ContDiff ℝ ∞ fun u ↦ meetValueProduct (Fs u) (Ls u) (δs u) (as u) b c := by
  simp only [meetValueProduct, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact (hG b c).add ((ha.pow 2).mul contDiff_const)

/-- The lift of a map keeps the last time. -/
theorem horizontalLift_lastUnit (B : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    horizontalLift B (lastUnit k (n + 1)) = lastUnit k (n + 1) := by
  have h0 : horizontal k (n + 1) (lastUnit k (n + 1)) = 0 := by
    funext r
    simp [horizontal, lastUnit, Fin.castSucc_ne_last]
  refine funext (Fin.lastCases (horizontalLift_last _ _) fun r ↦ ?_)
  refine (horizontalLift_castSucc _ _ _).trans ?_
  rw [h0, map_zero]
  simp [lastUnit, Fin.castSucc_ne_last]

variable (h1 : ∀ z, z ≠ 0 → 0 < meetPairing (k := k) p 1 F L z) (hδ : 0 < δ)
include h1 hδ

/-- **It is an inner product.** -/
theorem posDef_meetValueProduct : (meetValueProduct F L δ a).PosDef :=
  (posDef_meetEndProduct h1 hδ).add_posSemidef
    ((posSemidef_vecMulVec_self_star _).smul (sq_nonneg a))

/-- Every vector is sheared and moved from one. -/
theorem exists_shearedMap_eq (x : Fin (k + (n + 1)) → ℝ) : ∃ y, shearedMap F L δ y = x :=
  ⟨(LinearMap.toMatrix' (shearedMap F L δ).toLinearMap)⁻¹ *ᵥ x, by
    rw [← ContinuousLinearMap.coe_coe, ← LinearMap.toMatrix'_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_det_shearedMap h1 hδ), one_mulVec]⟩

/-- The carried mark takes back the moved lifts. -/
theorem inv_horizontalLift_mulVec_slopeLift (y : Fin (k + (n + 1)) → ℝ) (c : ℝ) :
    let M := timesMatrix (timesEuclid (horizontalLift (shearedMap F L δ)))
    IsUnit M ∧ M⁻¹ *ᵥ (slopeLift (Fin.last (k + n)) c *ᵥ shearedMap F L δ y) =
      horizontalIncl k (n + 1) y +
        (c * shearedMap F L δ y (Fin.last (k + n))) • lastUnit k (n + 1) := by
  intro M
  have hu : IsUnit (shearedMap F L δ) := by
    have hbij : Function.Bijective (shearedMap F L δ) :=
      ⟨fun x y e ↦ (mulVec_injective_iff_isUnit.2
          ((isUnit_iff_isUnit_det _).2 (isUnit_det_shearedMap h1 hδ)))
          (by simpa using e), fun x ↦ exists_shearedMap_eq h1 hδ x⟩
    exact ContinuousLinearMap.isUnit_iff_bijective.2 hbij
  have hM : IsUnit M := isUnit_timesMatrix (isUnit_timesEuclid (isUnit_horizontalLift hu))
  refine ⟨hM, ?_⟩
  have e : slopeLift (Fin.last (k + n)) c *ᵥ shearedMap F L δ y = M *ᵥ
      (horizontalIncl k (n + 1) y +
        (c * shearedMap F L δ y (Fin.last (k + n))) • lastUnit k (n + 1)) := by
    rw [slopeLift_mulVec, mulVec_add, mulVec_smul, show M = _ from timesMatrix_timesEuclid _,
      LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe,
      horizontalLift_horizontalIncl]
    exact congrArg _ (congrArg _ (horizontalLift_lastUnit _).symm)
  refine (congrArg (M⁻¹ *ᵥ ·) e).trans ?_
  rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hM), one_mulVec]

variable {v : Mark k (n + 1)}

/-- **The carried mark reads on lifts along a slope the product of the slope.** -/
theorem weightedDot_carriedMark (hv₂ : v.2.1.1 = 1) (c : ℝ) (x x' : Fin (k + (n + 1)) → ℝ) :
    weightedDot ((markTwistAction k (n + 1)).act (timesEuclid (horizontalLift (shearedMap F L δ)))
        (shearRowMark p (meetLinear p F L δ) v)).2.1
        (slopeLift (Fin.last (k + n)) c *ᵥ x) (slopeLift (Fin.last (k + n)) c *ᵥ x') =
      x ⬝ᵥ meetValueProduct F L δ c *ᵥ x' := by
  obtain ⟨y, rfl⟩ := exists_shearedMap_eq h1 hδ x
  obtain ⟨y', rfl⟩ := exists_shearedMap_eq h1 hδ x'
  obtain ⟨hM, e⟩ := inv_horizontalLift_mulVec_slopeLift h1 hδ y c
  obtain ⟨-, e'⟩ := inv_horizontalLift_mulVec_slopeLift h1 hδ y' c
  show weightedDot (Mark.pushMatrix _ _).2.1 _ _ = _
  rw [Mark.pushMatrix, weightedDot_pushMatrix hM, e, e', dotProduct_meetValueProduct,
    dotProduct_meetEndProduct h1 hδ]
  simp only [weightedDot, shearRowMark, hv₂, one_mulVec]
  refine (Fin.sum_univ_castSucc (n := k + (n + 1)) _).trans ?_
  simp [horizontalIncl, lastUnit, Fin.castSucc_ne_last, dotProduct]
  ring

/-- **Its covectors up to the axis read on lifts the rows of the framing.** -/
theorem dotProduct_carriedMark (hp : (p : ℕ) ≤ n) (hv : ReadsRows p v)
    (hlast : ∀ b, b ≤ p → v.1 b ⬝ᵥ lastUnit k (n + 1) = 0) (c : ℝ) (b : Fin ((p : ℕ) + 1))
    (x : Fin (k + (n + 1)) → ℝ) :
    ((markTwistAction k (n + 1)).act (timesEuclid (horizontalLift (shearedMap F L δ)))
        (shearRowMark p (meetLinear p F L δ) v)).1 (b.castLE (Nat.succ_le_succ (by omega))) ⬝ᵥ
        (slopeLift (Fin.last (k + n)) c *ᵥ x) =
      (dualRows (slopeMatrix p 1) (meetEndFraming F L) *ᵥ x) b := by
  obtain ⟨y, rfl⟩ := exists_shearedMap_eq h1 hδ x
  obtain ⟨hM, e⟩ := inv_horizontalLift_mulVec_slopeLift h1 hδ y c
  set a : Fin (n + 2) := b.castLE (Nat.succ_le_succ (by omega)) with ha
  have hle : a ≤ p := Fin.le_def.2 (Nat.le_of_lt_succ b.2)
  have hrow : ∀ z, v.1 a ⬝ᵥ horizontalIncl k (n + 1) z = slopeCoords p z (rowAt p b) :=
    fun z ↦ hv a hle _ (by rw [val_slopeRow_rowAt hp]; simp [ha]; omega) z
  show (Mark.pushMatrix _ _).1 a ⬝ᵥ _ = _
  rw [Mark.pushMatrix, if_pos hM, ← dotProduct_mulVec, e, dotProduct_add, dotProduct_smul,
    dualRows_meetEndFraming hp h1]
  show _ = slopeCoords p (axisShift (meetLinear p F L δ) y) (rowAt p b)
  rcases eq_or_ne a p with hap | hap
  · have hsh : (shearRowMark p (meetLinear p F L δ) v).1 a = v.1 p ᵥ*
        LinearMap.toMatrix' (horizontalLift (axisShift (meetLinear p F L δ))).toLinearMap :=
      (congrArg _ hap).trans (Function.update_self _ _ _)
    rw [hsh, vecMul_horizontalLift_dotProduct, ← congrArg v.1 hap, hrow, ← dotProduct_mulVec,
      LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe, horizontalLift_lastUnit,
      hlast a hle, smul_zero, add_zero]
  · rw [shearRowMark_of_ne hap, hlast a hle, smul_zero, add_zero, hrow]
    refine (axisShift_apply_of_ne y fun hl ↦ hap (Fin.ext ?_)).symm
    have hv' := congrArg Fin.val hl
    rw [val_slopeRow_rowAt hp] at hv'
    simp [ha] at hv' ⊢
    omega

/-- **The product is split along the framing.** -/
theorem splitProduct_meetValueProduct (hp : (p : ℕ) ≤ n) :
    splitProduct (meetEndFraming F L) (dualRows (slopeMatrix p 1) (meetEndFraming F L))
      (meetValueProduct F L δ a) = meetValueProduct F L δ a := by
  set P := meetEndFraming F L * dualRows (slopeMatrix p 1) (meetEndFraming F L)
  have hperp : ∀ x x', (x - P *ᵥ x) ⬝ᵥ meetValueProduct F L δ a *ᵥ (P *ᵥ x') = 0 := fun x x' ↦ by
    obtain ⟨y, rfl⟩ := exists_shearedMap_eq h1 hδ x
    obtain ⟨y', rfl⟩ := exists_shearedMap_eq h1 hδ x'
    rw [dotProduct_meetValueProduct, sub_meetEndFraming_mulVec_last hp h1, zero_mul, mul_zero,
      add_zero]
    have hP : P *ᵥ shearedMap F L δ y' = shearedMap F L δ (rowPart p y') := by
      rw [show P *ᵥ shearedMap F L δ y' = shearedMap F L δ y' -
        (shearedMap F L δ y' - P *ᵥ shearedMap F L δ y') by abel,
        rest_meetEndFraming hp h1 δ y', ← map_sub]
      exact congrArg _ (funext fun r ↦ by
        simp only [Pi.sub_apply, offRowPart_apply, rowPart_apply]
        split_ifs <;> simp)
    rw [rest_meetEndFraming hp h1 δ y, hP, dotProduct_meetEndProduct h1 hδ, dotProduct]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp only [offRowPart_apply, rowPart_apply]
    split_ifs <;> simp
  refine Matrix.ext fun b c ↦ ?_
  have key : ∀ A : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ,
      A b c = Pi.single b 1 ⬝ᵥ A *ᵥ Pi.single c 1 := fun A ↦ by simp
  refine (key _).trans (Eq.trans ?_ (key _).symm)
  rw [dotProduct_splitProduct]
  set x : Fin (k + (n + 1)) → ℝ := Pi.single b 1
  set x' : Fin (k + (n + 1)) → ℝ := Pi.single c 1
  have h₁ := hperp x x'
  have h₂ := hperp x' x
  have hs : ∀ u w, u ⬝ᵥ meetValueProduct F L δ a *ᵥ w = w ⬝ᵥ meetValueProduct F L δ a *ᵥ u :=
    fun u w ↦ by
      rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
        show (meetValueProduct F L δ a)ᵀ = meetValueProduct F L δ a by
          simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using
            (posDef_meetValueProduct (a := a) h1 hδ).isHermitian]
  rw [hs] at h₂
  conv_rhs => rw [show x = P *ᵥ x + (x - P *ᵥ x) by abel,
    show x' = P *ᵥ x' + (x' - P *ᵥ x') by abel]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h₁, h₂, add_zero, zero_add]

variable {ι : Type*} [Fintype ι] {R₀ : ι → Matrix (Fin ((p : ℕ) + 1)) (Fin (k + (n + 1))) ℝ}
  {a₀ : ι} {l : ℕ} {D : DualEnds k (n + 1) (p : ℕ) l}

include h1 hδ in
/-- **The value at the end is the carried mark**, over a source plane along the slope, for a move
which ends at the product of the slope. -/
theorem DualEnds.valueAt_eq_carriedMark (hp : (p : ℕ) ≤ n)
    (hR : R₀ a₀ = slopeMatrix p 1) {τ : (Fin (l + 1) → ℝ) → ℝ} {u : Fin (l + 1) → ℝ}
    (hc : DualEnds.rowClock τ u = 1) (hframing : D.endFraming u = meetEndFraming F L)
    (hproduct : D.endProduct u = meetValueProduct F L δ a) (hv : ReadsRows p v)
    (hv₂ : v.2.1.1 = 1) (hlast : ∀ b, b ≤ p → v.1 b ⬝ᵥ lastUnit k (n + 1) = 0)
    {Q : Plane k (n + 2)}
    (hsrc : ∀ w, Q.1 w = 0 → ∃ x,
      euclidVectorL (k + (n + 1 + 1)) (slopeLift (Fin.last (k + n)) a *ᵥ x) = w)
    (w₀ : Mark k (n + 1)) :
    D.valueAt R₀ a₀ τ Q u w₀ ((markTwistAction k (n + 1)).act
        (timesEuclid (horizontalLift (shearedMap F L δ)))
        (shearRowMark p (meetLinear p F L δ) v)) =
      (markTwistAction k (n + 1)).act (timesEuclid (horizontalLift (shearedMap F L δ)))
        (shearRowMark p (meetLinear p F L δ) v) := by
  set T := D.fieldsAt τ R₀ a₀
  have hL : T.framing u = meetEndFraming F L := by
    show dualFramingPath _ _ _ = _
    rw [hc, dualFramingPath_one, hframing]
  have hB : T.rows u = dualRows (slopeMatrix p 1) (meetEndFraming F L) := by
    show rowsPath _ _ _ _ _ = _
    rw [hc, rowsPath_one, hR, hframing]
  have hq : T.product u = meetValueProduct F L δ a := by
    show (1 - DualEnds.rowClock τ u) • D.startProduct u +
      DualEnds.rowClock τ u • D.endProduct u = _
    rw [hc, sub_self, zero_smul, zero_add, one_smul, hproduct]
  have hlift : ∀ x, tangentMatrix Q *ᵥ x = x →
      x = slopeLift (Fin.last (k + n)) a *ᵥ horizontal k (n + 1) x := fun x hx ↦ by
    obtain ⟨y, hy⟩ := hsrc _ (apply_eq_zero_of_tangentMatrix_mulVec hx)
    have e : slopeLift (Fin.last (k + n)) a *ᵥ y = x := funext fun b ↦
      congrArg (fun w : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1 + 1))) ↦ w (Sum.inr b)) hy
    exact e.symm.trans
      (congrArg _ ((horizontal_slopeLift_mulVec _ a y).symm.trans (congrArg _ e)))
  refine IsDualEnds.valueAt_one hc (fun b hb x hx ↦ ?_) fun x y hx hy ↦ ?_
  · rw [show T.rows u = _ from hB]
    refine (congrArg _ (hlift x hx)).trans ?_
    exact dotProduct_carriedMark h1 hδ hp hv hlast a ⟨b, Nat.lt_succ_of_le hb⟩ _
  · rw [show T.splitForm u = meetValueProduct F L δ a by
      rw [DualFields.splitForm, hL, hB, hq, splitProduct_meetValueProduct h1 hδ hp]]
    exact (congrArg₂ _ (hlift x hx) (hlift y hy)).trans
      (weightedDot_carriedMark h1 hδ hv₂ a _ _)

end TangleGeneral.Higher

end
