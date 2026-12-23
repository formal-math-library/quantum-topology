import Canon.TangleGeneral.Higher.Proofs.Birth.BirthFrame
import Canon.TangleGeneral.Higher.Proofs.Meets.TopFieldsProducer
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMarkPath

/-!
# The marks at the end at the top axis

The rows of fields of straight frames at the top axis, read on horizontal coordinates, are
covectors of a mark.  With the product of a given mark grown along the axis for them it is a mark
in the class of the births at velocities over the planes, the paths of marks to it only move the
covectors after the product has grown, and on the lifts of the planes its product is the product
of the fields grown in the same way.

## Main definitions

* `TangleGeneral.Higher.topEndMark V B w`: **the mark at the end.**
* `TangleGeneral.Higher.topKilledVector V b D`: the vector killed by the rows with times.

## Main results

* `TangleGeneral.Higher.IsTopFields.isTopBirthMark_topEndMark`: **it is in the class.**
* `TangleGeneral.Higher.IsTopFields.weightedDot_topEndMark`: **its product on the lifts.**
* `TangleGeneral.Higher.topKilledVector_spec`: **the killed vector.**
-/

open Matrix CobordismGeneral
open CobordismGeneral.Generation (Coord)

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ}

/-- Vectors pair with horizontal ones by their horizontal coordinates. -/
theorem horizontalIncl_dotProduct {m : ℕ} (x : Fin (k + m) → ℝ) (v : Fin (k + (m + 1)) → ℝ) :
    horizontalIncl k m x ⬝ᵥ v = x ⬝ᵥ horizontal k m v := by
  refine (Fin.sum_univ_castSucc (n := k + m) fun i ↦ horizontalIncl k m x i * v i).trans ?_
  simp [horizontalIncl, horizontal, dotProduct]

/-- The coordinate along the axis is the last horizontal one. -/
theorem apply_axisDir_eq_horizontal_last (v : Fin (k + (n + 2)) → ℝ) :
    v (axisDir k (n + 1)) = horizontal k (n + 1) v (Fin.last (k + n)) :=
  congrArg v (Fin.ext (by simp [axisDir]))

/-- Without weights the scaled frame of a mark is the horizontal part. -/
theorem markFrame_apply_of_weights_eq_zero {w : Mark k (n + 1)} (hw : w.2.2 = 0)
    (V : Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ)) (τ : Coord (n + 2)) :
    markFrame w V τ = horizontal k (n + 1) (V τ) := by
  funext r
  simp [markFrame, horizontal, weightScale, hw]

/-- **The mark at the end**: rows on horizontal coordinates as covectors, with the product of a
mark grown along the axis for them. -/
def topEndMark (V : Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ))
    (B : Matrix (Fin (n + 2)) (Fin (k + (n + 1))) ℝ) (w : Mark k (n + 1)) : Mark k (n + 1) :=
  (fun c ↦ horizontalIncl k (n + 1) (B c),
    (topLiftMark V w (fun c ↦ horizontalIncl k (n + 1) (B c), w.2)).2)

/-- Its covectors read the rows. -/
theorem covectorValues_topEndMark_mulVec (V : Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ))
    (B : Matrix (Fin (n + 2)) (Fin (k + (n + 1))) ℝ) (w : Mark k (n + 1)) (τ : Coord (n + 2)) :
    covectorValues (topEndMark V B w) V *ᵥ τ = B *ᵥ horizontal k (n + 1) (V τ) := by
  funext c
  rw [covectorValues_mulVec]
  exact horizontalIncl_dotProduct _ _

/-- The vector killed by the rows with times, in the coordinates of velocities over the plane. -/
def topKilledVector (V : Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ)) (b : Bool)
    (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) : Coord (n + 2) :=
  leftInverse ((horizontal k (n + 1)).comp V) (topAxisVector b D)

/-- **It is killed**, for injective velocities over the plane and unchanged coordinates. -/
theorem topKilledVector_spec {V : Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ)} (b : Bool)
    {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} {w : Mark k (n + 1)}
    {L : (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)}
    (hD : Function.Injective D)
    (h1 : ∀ z, z ≠ 0 → 0 < meetPairing (k := k) (Fin.last (n + 1)) 1 D L z)
    (hV : Function.Injective fun τ ↦ horizontal k (n + 1) (V τ))
    (hline : ∃ τ, horizontal k (n + 1) (V τ) = topAxisVector b D) (hw : w.2.2 = 0) :
    topKilledVector V b D ≠ 0 ∧ ∀ a : Fin (n + 1),
      ((1 : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ) *ᵥ
        markFrame w V (topKilledVector V b D)) (Fin.natAdd k a) = 0 := by
  obtain ⟨τ, hτ⟩ := hline
  have e : topKilledVector V b D = τ := by
    rw [topKilledVector, ← hτ]
    exact leftInverse_apply (L := (horizontal k (n + 1)).comp V) hV τ
  refine ⟨fun h0 ↦ topAxisVector_ne_zero b hD h1 ?_, fun a ↦ ?_⟩
  · rw [← hτ, ← e, h0, map_zero, map_zero]
  · rw [e, one_mulVec, markFrame_apply_of_weights_eq_zero hw, hτ]
    have hq : rowCount (Fin.last (n + 1)) = n + 1 := by simp [rowCount]
    refine Eq.trans (congrArg (topAxisVector b D) (Fin.ext ?_))
      (congrFun (slopeCoords_topAxisVector b D) (Fin.cast hq.symm a))
    simp [slopeRow, rowCount]

namespace IsTopFields

variable {ι : Type*} [Fintype ι] {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  {F : TopFields k (n + 1) n l} (h : IsTopFields (fun a ↦ topSlopeMatrix (g a)) F)
  {u : Fin (l + 1) → ℝ} {V : Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ)}
  {w : Mark k (n + 1)}
  (hV : Function.Injective fun τ ↦ horizontal k (n + 1) (V τ))
  (hplane : ∀ τ, ∃ z, F.framing u *ᵥ z = horizontal k (n + 1) (V τ))
include h hV hplane

omit hV in
/-- The framing of the values of the covectors is the velocity. -/
theorem framing_covectorValues_topEndMark (τ : Coord (n + 2)) :
    F.framing u *ᵥ (covectorValues (topEndMark V (F.rows u) w) V *ᵥ τ) =
      horizontal k (n + 1) (V τ) := by
  obtain ⟨z, hz⟩ := hplane τ
  rw [covectorValues_topEndMark_mulVec, ← hz, mulVec_mulVec z (F.rows u), h.rows_framing,
    one_mulVec]

/-- The covectors are independent. -/
theorem isUnit_det_covectorValues_topEndMark :
    IsUnit (covectorValues (topEndMark V (F.rows u) w) V).det := by
  refine (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 fun τ τ' e ↦ hV ?_)
  show horizontal k (n + 1) (V τ) = horizontal k (n + 1) (V τ')
  rw [← h.framing_covectorValues_topEndMark hplane (w := w) τ,
    ← h.framing_covectorValues_topEndMark hplane (w := w) τ', e]

/-- The velocity of the last dual vector is over the last vector of the framing. -/
theorem horizontal_dual_topEndMark :
    horizontal k (n + 1) (V ((covectorValues (topEndMark V (F.rows u) w) V)⁻¹ *ᵥ
        Pi.single (Fin.last (n + 1)) 1)) = F.framing u *ᵥ Pi.single (Fin.last (n + 1)) 1 := by
  set Γ := covectorValues (topEndMark V (F.rows u) w) V
  have hΓ : Γ *ᵥ (Γ⁻¹ *ᵥ Pi.single (Fin.last (n + 1)) 1) = Pi.single (Fin.last (n + 1)) 1 := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (h.isUnit_det_covectorValues_topEndMark hV hplane),
      one_mulVec]
  rw [← h.framing_covectorValues_topEndMark hplane (w := w), hΓ]

omit hV hplane in
/-- The last vector of the framing rises along the axis. -/
theorem framing_last_axis_pos (hone : ∃ a, g a = 1) :
    0 < (F.framing u *ᵥ Pi.single (Fin.last (n + 1)) 1) (Fin.last (k + n)) := by
  obtain ⟨a, ha⟩ := hone
  have hp := h.pairing_pos u a (Pi.single (Fin.last (n + 1)) 1)
    (fun e ↦ by simpa using congrFun e (Fin.last (n + 1)))
    (Pi.single_eq_of_ne (by simp [Fin.ext_iff]) _)
  rw [dotProduct_single, mul_one, ha, show Fin.last (n + 1) = (Fin.last n).succ from
    (Fin.succ_last n).symm, topSlopeMatrix_mulVec_succ, one_mulVec] at hp
  exact hp

/-- **The mark at the end is in the class of the births.** -/
theorem isTopBirthMark_topEndMark (hone : ∃ a, g a = 1) (hw : w.2.2 = 0)
    (haxis : horizontal k (n + 1) (V (Pi.single (Fin.last (n + 1)) 1)) = F.axis u)
    (hunit : F.axis u (Fin.last (k + n)) = 1) :
    IsTopBirthMark g V (topEndMark V (F.rows u) w) := by
  have hD : ∀ τ, markFrame (topEndMark V (F.rows u) w) V τ = horizontal k (n + 1) (V τ) :=
    markFrame_apply_of_weights_eq_zero hw V
  refine ⟨⟨(h.isUnit_det_covectorValues_topEndMark hV hplane).ne_zero, fun i τ hτ hτ₀ ↦ ?_⟩,
    ?_, fun i ↦ ?_⟩
  · rw [hD, ← h.framing_covectorValues_topEndMark hplane (w := w) τ,
      ← topSlopeMatrix_mulVec_dotProduct (g i) _ hτ₀]
    refine h.pairing_pos u i _ (fun e ↦ hτ ?_) hτ₀
    refine mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
      (h.isUnit_det_covectorValues_topEndMark hV hplane)) (e.trans (mulVec_zero _).symm)
  · refine (weightedDot_liftProduct_pos w.2.1 ?_ ?_).1
    · refine (apply_axisDir_eq_horizontal_last _).trans ?_
      rw [haxis, hunit]
    · refine (h.framing_last_axis_pos (u := u) hone).trans_eq (Eq.trans ?_
        (apply_axisDir_eq_horizontal_last _).symm)
      exact congrFun (h.horizontal_dual_topEndMark hV hplane (w := w)).symm _
  · rw [hD, haxis, ← topSlopeMatrix_mulVec_succ, Fin.succ_last]
    exact h.axis_rise u i

/-- **Its product on the lifts of the plane along a slope** is the product of the fields, when
this is that of the mark there grown along the axis. -/
theorem weightedDot_topEndMark {ax : Fin (k + (n + 1))} (hax : ax = Fin.last (k + n)) {a : ℝ}
    (hlift : ∀ τ, V τ = slopeLift ax a *ᵥ horizontal k (n + 1) (V τ))
    (haxis : horizontal k (n + 1) (V (Pi.single (Fin.last (n + 1)) 1)) = F.axis u)
    {q : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
    (hq : ∀ x y, (∃ z, F.framing u *ᵥ z = x) → (∃ z, F.framing u *ᵥ z = y) →
      weightedDot w.2.1 (slopeLift ax a *ᵥ x) (slopeLift ax a *ᵥ y) = x ⬝ᵥ q *ᵥ y)
    (hprod : F.product u = q + diagonal (Pi.single (Fin.last (k + n))
      (liftFactor q (F.axis u) (F.framing u *ᵥ Pi.single (Fin.last (n + 1)) 1)
        (Fin.last (k + n)))))
    {x y : Fin (k + (n + 1)) → ℝ} (hx : ∃ z, F.framing u *ᵥ z = x)
    (hy : ∃ z, F.framing u *ᵥ z = y) :
    weightedDot (topEndMark V (F.rows u) w).2.1 (slopeLift ax a *ᵥ x)
        (slopeLift ax a *ᵥ y) = x ⬝ᵥ F.product u *ᵥ y := by
  have hS : ∀ z : Fin (k + (n + 1)) → ℝ,
      (slopeLift ax a *ᵥ z) (axisDir k (n + 1)) = z (Fin.last (k + n)) :=
    fun z ↦ by
      refine (apply_axisDir_eq_horizontal_last _).trans ?_
      rw [hax, slopeLift_mulVec, map_add, map_smul, horizontal_horizontalIncl, horizontal_lastUnit,
        smul_zero, add_zero]
  set v := V (Pi.single (Fin.last (n + 1)) 1) with hv
  set v' := V ((covectorValues (topEndMark V (F.rows u) w) V)⁻¹ *ᵥ
    Pi.single (Fin.last (n + 1)) 1) with hv'
  have e : liftFactor w.2.1.1 v v' (axisDir k (n + 1)) = liftFactor q (F.axis u)
      (F.framing u *ᵥ Pi.single (Fin.last (n + 1)) 1) (Fin.last (k + n)) := by
    have e₁ : v = slopeLift ax a *ᵥ F.axis u := by rw [hv, hlift, haxis]
    have e₂ : v' = slopeLift ax a *ᵥ
        (F.framing u *ᵥ Pi.single (Fin.last (n + 1)) 1) := by
      rw [hv', hlift, h.horizontal_dual_topEndMark hV hplane]
    have hv₀ : ∃ z, F.framing u *ᵥ z = F.axis u := h.axis_mem u
    have hv₁ : ∃ z, F.framing u *ᵥ z = F.framing u *ᵥ Pi.single (Fin.last (n + 1)) 1 := ⟨_, rfl⟩
    have hd : ∀ r : ℝ, ∃ z, F.framing u *ᵥ z =
        r • F.framing u *ᵥ Pi.single (Fin.last (n + 1)) 1 - F.axis u := fun r ↦ by
      obtain ⟨z, hz⟩ := hv₀
      exact ⟨r • Pi.single (Fin.last (n + 1)) 1 - z, by rw [mulVec_sub, mulVec_smul, hz]⟩
    rw [e₁, e₂, liftFactor, liftFactor, hS, ← hq _ _ hv₀ hv₁]
    rw [← mulVec_smul, ← mulVec_sub, ← hq _ _ (hd _) (hd _)]
    rfl
  show weightedDot (liftProduct v v' (axisDir k (n + 1)) w.2.1) _ _ = _
  refine (weightedDot_liftProduct _ _ _ _ _ _).trans ?_
  erw [hS, hS]
  rw [e, hq _ _ hx hy, hprod, add_mulVec, dotProduct_add]
  refine congrArg (_ + ·) ?_
  refine ((Finset.sum_eq_single (Fin.last (k + n))
    (fun b _ hb ↦ by simp [mulVec_diagonal, hb]) (by simp)).trans ?_).symm
  simp [mulVec_diagonal]

end IsTopFields

end TangleGeneral.Higher

end
