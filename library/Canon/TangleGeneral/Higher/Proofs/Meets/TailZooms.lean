import Canon.TangleGeneral.Higher.Proofs.Birth.CoordinateZoomGraph
import Canon.TangleGeneral.Higher.Proofs.Meets.EndIntervals
import Canon.TangleGeneral.Higher.Proofs.Meets.EndStart
import Canon.TangleGeneral.Higher.Proofs.Meets.OldPath

/-!
# Scalings of the coordinates at the end of a leg

The exponentials of the halves of smooth weights, cubed at the last time for that of the axis,
scale the coordinates so that the horizontal weights vanish, and the factors of the squeeze of
parameters so that the weights follow these.  Both are natural factors, so scaling by them after a
reached deformation is reached, in the new middle of the part at the births without more.

## Main definitions

* `TangleGeneral.Higher.CoordinateFactors.ofFrames`: **the factors of the squeeze.**
* `TangleGeneral.Higher.CoordinateFactors.stageAfter`: the scaling after a deformation.

## Main results

* `TangleGeneral.Higher.scale_shearRowMark_eq_squeezeMark`: **the squeezed marks.**
* `TangleGeneral.Higher.CoordinateFactors.toSimplex_stageAfter_one`: the end.
* `TangleGeneral.Higher.scale_meetEndSizes`: the weights after them.
* `TangleGeneral.Higher.SimplexData.Stage.IsReached.stageAfter`: **it stays reached.**
-/

open CategoryTheory Opposite Set HigherBord HigherTangle
open CobordismGeneral (IsOpenCondition)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

section Frames

variable {k m : ℕ} {p : Fin (m + 2)} {ι : Type*} [Finite ι]
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  (hone : ∃ a, g a = 1) {Z : SSet} {S : SimplexData Z}
  (u : ∀ {L}, S.Data L → (meetFrameSet p g : SSet.{0}).obj L)
  (hcongr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → u D = u D')
  (hnat : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
    u (S.comap f D) = (meetFrameSet p g : SSet.{0}).map f (u D))

/-- **The factors of the squeeze of natural parameters.** -/
def CoordinateFactors.ofFrames : CoordinateFactors k (m + 1) S where
  factor D := meetEndSizes hone (u D)
  smooth D := contDiff_meetEndSizes hone (u D)
  pos D y i := meetEndSizes_pos hone (u D) y i
  congr h _ := by rw [hcongr h]
  natural f D s := by rw [hnat, meetEndSizes, meetEndSizes, meetValue_map]

/-- **After them the weights have followed the squeeze.** -/
theorem scale_meetEndSizes {L : SimplexCategoryᵒᵖ} (z : (meetFrameSet p g : SSet.{0}).obj L)
    (y : Fin (L.unop.len + 1) → ℝ) (μ : Mark k (m + 1)) :
    (μ.scale (meetEndSizes hone z y)).2.2 =
      μ.2.2 + squeezeWeights p (meetValue hone z y) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [Mark.scale, meetEndSizes, squeezeWeights]
  | cast r => simp [Mark.scale, meetEndSizes, squeezeWeights, sub_eq_add_neg]

/-- **The marks carried by the map after the shear become the squeezed ones.** -/
theorem scale_shearRowMark_eq_squeezeMark {L : SimplexCategoryᵒᵖ}
    (z : (meetFrameSet p g : SSet.{0}).obj L) (y : Fin (L.unop.len + 1) → ℝ) (v : Mark k (m + 1)) :
    let A := meetValue hone z y
    ((markTwistAction k (m + 1)).act (timesEuclid (horizontalLift (A.comp (axisShift A))))
        (shearRowMark p A v)).scale (meetEndSizes hone z y) = squeezeMark p A v := by
  intro A
  set c := meetEndSizes hone z y
  have hc : ∀ i, 0 < c i := meetEndSizes_pos hone z y
  set E := (markTwistAction k (m + 1)).act (timesEuclid (horizontalLift (A.comp (axisShift A))))
    (shearRowMark p A v)
  have hD : IsUnit (scaleCoords c) :=
    ⟨⟨scaleCoords c, scaleCoords fun i ↦ (c i)⁻¹,
      ContinuousLinearMap.ext fun u ↦ funext fun i ↦ by
        simp [mul_apply_eq_comp, (hc i).ne'],
      ContinuousLinearMap.ext fun u ↦ funext fun i ↦ by
        simp [mul_apply_eq_comp, (hc i).ne']⟩, rfl⟩
  have hS : IsUnit (horizontalLift (squeezeLinear p A)) :=
    isUnit_horizontalLift (isUnit_squeezeLinear_meetValue hone z y)
  have hmul : scaleCoords c * horizontalLift (A.comp (axisShift A)) =
      horizontalLift (squeezeLinear p A) := ContinuousLinearMap.ext fun u ↦ funext fun i ↦ by
    rw [mul_apply_eq_comp, scaleCoords_apply]
    induction i using Fin.lastCases with
    | last =>
      show c (Fin.last (k + (m + 1))) * horizontalLift _ u (Fin.last (k + (m + 1))) =
        horizontalLift _ u (Fin.last (k + (m + 1)))
      rw [horizontalLift_last, horizontalLift_last]
      simp [c, meetEndSizes]
    | cast r =>
      show c r.castSucc * horizontalLift _ u r.castSucc = horizontalLift _ u r.castSucc
      rw [horizontalLift_castSucc, horizontalLift_castSucc, squeezeLinear_apply]
      simp [c, A, meetEndSizes]
  have hB : IsUnit (horizontalLift (A.comp (axisShift A))) := by
    obtain ⟨D, hD⟩ := hD
    rw [← hD] at hmul
    exact (Units.isUnit_units_mul D _).1 (hmul ▸ hS)
  have he : timesMatrix (timesEuclid (scaleCoords c)) = Matrix.diagonal c := by
    rw [timesMatrix_timesEuclid]
    ext i j
    rcases eq_or_ne i j with rfl | hij <;> simp [LinearMap.toMatrix'_apply, *]
  have hact : (markTwistAction k (m + 1)).act (timesEuclid (scaleCoords c)) E =
      (markTwistAction k (m + 1)).act (timesEuclid (horizontalLift (squeezeLinear p A)))
        (shearRowMark p A v) := by
    rw [← hmul, ← timesEuclid_mul]
    exact (markTwistAction k (m + 1)).act_act _ _ (isUnit_timesEuclid hB)
      (isUnit_timesEuclid hD) _
  obtain ⟨e₁, e₂⟩ := scale_eq_pushMatrix hc he E
  refine Prod.ext (e₁.trans ((congrArg Prod.fst hact :))) (Prod.ext
    (e₂.trans ((congrArg (fun w : Mark k (m + 1) ↦ w.2.1) hact :))) ?_)
  exact (scale_meetEndSizes hone z y E).trans rfl

end Frames

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}

namespace CoordinateFactors

variable {Z : ((markedTangles π (Mark k n)).obj d).Subcomplex} {S : SimplexData (Z : SSet)}
  (C : CoordinateFactors k n S) (last : S.Stage)
  (hmem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    C.scaled (last.map 1 ≫ Z.ι) w D ∈ Z.obj L)

/-- The map to the end of a deformation gives its values. -/
theorem app_stageEnd {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    (last.map 1 ≫ Z.ι).app L (S.toSimplex D) = (S.toSimplex (last.deform (fun _ ↦ 1) D)).1 :=
  congrArg Subtype.val (last.deformed_eq rfl fun _ ↦ 1)

/-- **The scaling after a deformation.** -/
def stageAfter : S.Stage :=
  C.stage (last.map 1 ≫ Z.ι) hmem

/-- It starts at the end of the deformation. -/
theorem toSimplex_stageAfter_zero {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    S.toSimplex ((C.stageAfter last hmem).deform (fun _ ↦ 0) D) =
      S.toSimplex (last.deform (fun _ ↦ 1) D) :=
  Subtype.ext ((C.toSimplex_stage_zero _ D hmem).trans (app_stageEnd last D))

/-- **It ends at the scaled end of the deformation.** -/
theorem toSimplex_stageAfter_one {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    (S.toSimplex ((C.stageAfter last hmem).deform (fun _ ↦ 1) D)).1 =
      coordinateZoom (C.smooth D) (C.pos D) (S.toSimplex (last.deform (fun _ ↦ 1) D)).1 :=
  (C.toSimplex_stage_one _ D hmem).trans
    (congrArg (coordinateZoom (C.smooth D) (C.pos D)) (app_stageEnd last D))

end CoordinateFactors

/-- **Scaling after a reached deformation is reached.** -/
theorem SimplexData.Stage.IsReached.stageAfter
    {Z : ((markedTangles π (Mark k n)).obj d).Subcomplex} {S : SimplexData (Z : SSet)}
    {f₀ last : S.Stage} (hreach : SimplexData.Stage.IsReached f₀ last)
    (C : CoordinateFactors k n S)
    (hmem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      C.scaled (last.map 1 ≫ Z.ι) w D ∈ Z.obj L) :
    SimplexData.Stage.IsReached f₀ (C.stageAfter last hmem) :=
  hreach.step fun _ D ↦ (C.toSimplex_stageAfter_zero last hmem D).symm

/-- **In the new middle of the part at the births each scaling after a deformation is in the
part.** -/
theorem CoordinateFactors.scaled_mem_inf_newPart {j : ℕ} {p : Fin (n + 1)} {ι : Type*}
    {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {B : Sub (markedTangles π (Mark k n))}
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    (hQ : IsOpenCondition (IsPairClass g j)) (hn : 1 ≤ n)
    (hB : memberwiseSub (HasBirthFormNear p (IsPairClass g j)) (fun g _ h ↦ h.restrict g) ≤ B)
    {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
      ((markedTangles π (Mark k n)).obj K).obj L → Prop}
    {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
    (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
      (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
    (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
    (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
    {S : SimplexData ((birthPart π p (IsPairClass g j) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex) : SSet)}
    (C : CoordinateFactors k n S) (last : S.Stage) {L : SimplexCategoryᵒᵖ}
    (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) :
    let Z : ((markedTangles π (Mark k n)).obj d).Subcomplex :=
      birthPart π p (IsPairClass g j) B IsStarMember d ⊓ newPart h.mem_of_simplicial d
    C.scaled (last.map 1 ≫ Z.ι) w D ∈ Z.obj L :=
  coordinateZoom_mem_inf_newPart (C.contDiff_rampFactor w D) (C.rampFactor_pos w D) hπ hQ hn hB
    h hBP hall (last.deformed (S.toSimplex D) fun _ ↦ 1)

end TangleGeneral.Higher

end
