import Canon.TangleGeneral.Higher.Proofs.Classes.Middle
import Canon.TangleGeneral.Higher.Proofs.Meets.LabelShift
import Canon.TangleGeneral.Higher.Proofs.Meets.OldPath
import Canon.TangleGeneral.Higher.Proofs.Meets.ShiftedCone
import Canon.TangleGeneral.Higher.Proofs.Meets.SqueezePath
import Canon.TangleGeneral.Higher.Proofs.Pairs.FlatMarks

/-!
# The marks of the moved members of a meet

The squeezed map of a meet reads, up to diagonal factors, the coordinates sheared along the axis.
So the covector of the axis of a mark reading the rows is composed with that shear, the mark is
carried by the squeezed map and its weights follow the diagonal factors.  The covectors of the
mark below the axis are unchanged, so it is in the steps of the filtration up to that of the axis
where the unchanged mark is.

## Main definitions

* `TangleGeneral.Higher.shearRowMark p A v`: the mark with the sheared covector of the axis.
* `TangleGeneral.Higher.squeezeWeights p A`: the weights following the diagonal factors.
* `TangleGeneral.Higher.squeezeMark p A v`: **the mark of a moved member.**
* `TangleGeneral.Higher.startValues F hF`: values of functions of frames as natural values.
* `TangleGeneral.Higher.meetConeBound`: the bound of the cone of the standard cubic.

## Main results

* `TangleGeneral.Higher.squeezeMark_covector`, `weightedDot_squeezeMark`,
  `exp_squeezeWeights_mul`: what the mark reads on moved vectors.
* `TangleGeneral.Higher.good_filtrationCondition_shearRowMark_iff`: **the steps up to that of
  the axis do not see the shear.**
-/

open CategoryTheory Opposite Set Matrix Canon.Bordism HigherBord HigherTangle CobordismGeneral
open HigherCat (extSimplexTop)
open TangleGeneral.Generation (smoothPart)

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} (p : Fin (n + 2))

/-- **The bound of the cone near the rows for the standard cubic**: half of it bounds the second
derivative of the cubic at the abscissae of the boxes. -/
def meetConeBound : ℝ := 15

/-- **The mark with the covector of the axis composed with the shear.** -/
def shearRowMark (A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (v : Mark k (n + 1)) : Mark k (n + 1) :=
  (Function.update v.1 p
    (v.1 p ᵥ* LinearMap.toMatrix' (horizontalLift (axisShift A)).toLinearMap), v.2)

/-- The weights following the diagonal factors of the squeeze. -/
def squeezeWeights (A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    Fin (k + (n + 1 + 1)) → ℝ :=
  Fin.snoc (fun r ↦ -2 * Real.log (squeezeScale p A r)) 0

/-- **The mark of a member moved by the squeezed map**: the sheared mark carried by the map, the
weights following the diagonal factors. -/
def squeezeMark (A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (v : Mark k (n + 1)) : Mark k (n + 1) :=
  let m := (markTwistAction k (n + 1)).act (timesEuclid (horizontalLift (squeezeLinear p A)))
    (shearRowMark p A v)
  (m.1, m.2.1, m.2.2 + squeezeWeights p A)

variable {p} {A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} {δ : ℝ}
  {v : Mark k (n + 1)}

/-- Composition with the shear reads the sheared vector. -/
theorem vecMul_horizontalLift_dotProduct
    (B : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (u : Fin (k + (n + 1 + 1)) → ℝ) (y : Fin (k + (n + 1)) → ℝ) :
    (u ᵥ* LinearMap.toMatrix' (horizontalLift B).toLinearMap) ⬝ᵥ horizontalIncl k (n + 1) y =
      u ⬝ᵥ horizontalIncl k (n + 1) (B y) := by
  rw [← dotProduct_mulVec, LinearMap.toMatrix'_mulVec]
  refine congrArg _ (funext (Fin.lastCases ?_ fun r ↦ ?_))
  · exact (horizontalLift_last _ _).trans (by simp [horizontalIncl])
  · refine (horizontalLift_castSucc _ _ _).trans ?_
    rw [horizontal_horizontalIncl]
    simp [horizontalIncl]

/-- Below the axis the covectors are those of the mark. -/
theorem shearRowMark_of_ne {a : Fin (n + 2)} (ha : a ≠ p) :
    (shearRowMark p A v).1 a = v.1 a :=
  Function.update_of_ne ha _ _

/-- The earlier rows are not the axis. -/
theorem slopeRow_castSucc_ne_last (hp : (p : ℕ) ≤ n) (a : Fin (p : ℕ)) :
    (slopeRow p (rowAt p a.castSucc) : Fin (k + (n + 1))) ≠ Fin.last (k + n) := fun e ↦ by
  have h := congrArg Fin.val e
  have := a.isLt
  simp [slopeRow, rowAt, rowCount_of_le hp] at h
  omega

/-- The lift of the squeezed map is invertible, and it is a product with its matrix. -/
theorem squeezeMatrix_inv_mulVec (h : IsRowPositive p A δ) (y : Fin (k + (n + 1 + 1)) → ℝ) :
    IsUnit (LinearMap.toMatrix' (horizontalLift (squeezeLinear p A)).toLinearMap) ∧
      (LinearMap.toMatrix' (horizontalLift (squeezeLinear p A)).toLinearMap)⁻¹ *ᵥ
        horizontalLift (squeezeLinear p A) y = y := by
  have hM := isUnit_timesMatrix (isUnit_timesEuclid (isUnit_horizontalLift
    (squeezePath_one (p := p) A ▸ isUnit_squeezePath h 1)))
  rw [timesMatrix_timesEuclid] at hM
  refine ⟨hM, ?_⟩
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.toMatrix'_mulVec, mulVec_mulVec,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hM), one_mulVec]

/-- **The covectors of the mark of a moved member** read the moved vectors as those of the sheared
mark read the vectors. -/
theorem squeezeMark_covector (h : IsRowPositive p A δ) (a : Fin (n + 2))
    (y : Fin (k + (n + 1 + 1)) → ℝ) :
    (squeezeMark p A v).1 a ⬝ᵥ horizontalLift (squeezeLinear p A) y =
      (shearRowMark p A v).1 a ⬝ᵥ y := by
  obtain ⟨hM, e⟩ := squeezeMatrix_inv_mulVec h y
  simp only [squeezeMark, markTwistAction, Mark.pushMatrix, timesMatrix_timesEuclid]
  rw [if_pos (by simpa [timesMatrix_timesEuclid] using hM), ← dotProduct_mulVec, e]

/-- **Its product reads the moved vectors as the product reads the vectors.** -/
theorem weightedDot_squeezeMark (h : IsRowPositive p A δ) (y z : Fin (k + (n + 1 + 1)) → ℝ) :
    weightedDot (squeezeMark p A v).2.1 (horizontalLift (squeezeLinear p A) y)
        (horizontalLift (squeezeLinear p A) z) =
      weightedDot v.2.1 y z := by
  simp only [squeezeMark, markTwistAction, Mark.pushMatrix, shearRowMark, timesMatrix_timesEuclid,
    weightedDot_pushMatrix (squeezeMatrix_inv_mulVec h y).1, (squeezeMatrix_inv_mulVec h y).2,
    (squeezeMatrix_inv_mulVec h z).2]

/-- **The weights undo the diagonal factors.** -/
theorem exp_squeezeWeights_mul (h : IsRowPositive p A δ) (hv : v.2.2 = 0)
    (y : Fin (k + (n + 1)) → ℝ) (r : Fin (k + (n + 1))) :
    Real.exp ((squeezeMark p A v).2.2 r.castSucc / 2) * squeezeLinear p A y r =
      A (axisShift A y) r := by
  have hs := h.squeezeScale_pos r
  have e : (squeezeMark p A v).2.2 r.castSucc = -2 * Real.log (squeezeScale p A r) := by
    simp only [squeezeMark, markTwistAction, Mark.pushMatrix, shearRowMark, squeezeWeights,
      Fin.snoc_castSucc, hv, zero_add]
  rw [e, show -2 * Real.log (squeezeScale p A r) / 2 = -Real.log (squeezeScale p A r) by ring,
    Real.exp_neg, Real.exp_log hs, squeezeLinear_apply]
  field_simp

/-- **Steps up to that of the axis do not see the shear.** -/
theorem good_filtrationCondition_shearRowMark_iff
    {U : Set (Canon.Bordism.Ambient (k + (n + 1 + 1)))}
    {e : Canon.Bordism.Ambient (k + (n + 1 + 1))} {i : ℕ} (hi : i ≤ (p : ℕ) + 1) :
    (filtrationCondition k (n + 1) i).Good U e (shearRowMark p A v) ↔
      (filtrationCondition k (n + 1) i).Good U e v := by
  suffices key : ∀ w w' : Mark k (n + 1), w'.2 = w.2 →
      (∀ a : Fin (n + 2), a ≠ p → w'.1 a = w.1 a) → (filtrationCondition k (n + 1) i).Good U e w →
        (filtrationCondition k (n + 1) i).Good U e w' from
    ⟨key _ v rfl fun a ha ↦ (shearRowMark_of_ne ha).symm,
      key v _ rfl fun a ha ↦ shearRowMark_of_ne ha⟩
  intro w w' h₂ h₁ h f hf c hc hcrit
  obtain ⟨j, hj, hJ⟩ := h f (h₂ ▸ hf) c hc hcrit
  have hlow : ∀ a : Fin (n + 2), (a : ℕ) < (p : ℕ) → readLabels w' f a = readLabels w f a :=
    fun a ha ↦ by
      unfold readLabels
      simp only [h₁ a (fun e : a = p ↦ by simp [e] at ha)]
  refine ⟨j, hj, ?_⟩
  rcases hJ with ⟨i', hi', hk, P, hs, hpos, hli⟩ | ⟨i', hi', hb⟩
  · refine Or.inl ⟨i', hi', hk, P, isSplitting_of_hessian_eq
      (D' := criticalData c (readLabels w' f))
      (D := criticalData c (readLabels w f)) rfl hs, hpos, ?_⟩
    convert hli using 2 with a
    exact congrArg P (hlow _ (by have := a.isLt; simp; omega))
  · obtain ⟨hk, P, u, z, hs, hu, hu0, hker, hpos, hli, hz, hlab, hone, hc'⟩ := hb
    refine Or.inr ⟨i', hi', hk, P, u, z, isSplitting_of_hessian_eq
      (D' := criticalData c (readLabels w' f)) (D := criticalData c (readLabels w f)) rfl hs, hu,
      hu0, hker, hpos, ?_, hz, fun a ↦ ?_, ?_, hc'⟩
    · convert hli using 2 with a
      exact congrArg P (hlow _ (by have := a.isLt; simp; omega))
    · exact (congrArg (· ⬝ᵥ z) (hlow _ (by have := a.isLt; simp; omega))).trans (hlab a)
    · exact (congrArg (· ⬝ᵥ z) (hlow _ (by simp; omega))).trans hone

variable {V : Type} [TopologicalSpace V]
  {W : Set ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))}

/-- **The values of a function of the starting frames**, natural in the parameters. -/
def startValues (F : ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) → V)
    (hF : ContinuousOn F W) :
    (smoothPart (startDirOn (k := k) W) : SSet.{0}) ⟶
      ContinuousMap.yonedaPresheaf extSimplexTop V where
  app L := ↾fun x ↦ (⟨fun s ↦ F (startDir (smoothPoint x s).1),
    hF.comp_continuous (startDir.continuous.comp (continuous_subtype_val.comp
      (map_continuous (smoothPoint x)))) fun s ↦ (smoothPoint x s).2⟩ :
    C(ExtSimplex L.unop.len, V))
  naturality _ _ _ := rfl

end TangleGeneral.Higher
