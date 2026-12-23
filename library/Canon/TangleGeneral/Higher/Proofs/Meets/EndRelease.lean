import Canon.TangleGeneral.Higher.Proofs.Birth.SharedAxisData
import Canon.TangleGeneral.Higher.Proofs.Birth.ReleaseKeep
import Canon.TangleGeneral.Higher.Proofs.Meets.EndFactorKeep
import Canon.TangleGeneral.Higher.Proofs.Meets.EndValue
import Canon.TangleGeneral.Higher.Proofs.Meets.StartEndData

/-!
# The data along the axes while the values at the ends of meets are released

At the time one a move of framings to a chosen map of a meet, whose values at the source points are
the carried marks, reads on the lifts along each slope the product of the end plus a multiple of
the square of the coordinate along the axis, and the rows.  So over intervals within four times the
entry in the direction of the axis its graphs have their data along the axes in the class at all
shares of the values.

## Main results

* `TangleGeneral.Higher.IsMeetEndAt.exists_hasMemberAxisData_released`: **the data at all shares.**
* `TangleGeneral.Higher.DualChoice.releasedGraph_mem`: **the release stays in the new part.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open CobordismGeneral.Generation (rowDir)
open TangleGeneral.Continuous
open TangleGeneral.Generation (newPart)
open TangleGeneral.Labels (LabelledSimplex baseMap pathStart)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 1 + 1)} {ι : Type} [Fintype ι]
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {a₀ : ι} (hp : (p : ℕ) ≤ m)
  (ha₀ : g a₀ = 1) {L : SimplexCategoryᵒᵖ} {D : DualEnds k (m + 1) (p : ℕ) L.unop.len}
  {z : (meetFrameSet p g : SSet.{0}).obj L} {s : ExtSimplex L.unop.len}
  {Y : Type} [TopologicalSpace Y] {π : C(Y, Plane k (m + 1 + 1))}
  {kk kk' : Fin (k + (m + 1 + 1)) → ℕ}
  {ρ : LabelledSimplex (r := 0) (e := k) (n := m + 1 + 1) (pathStart (markProj π (Mark k (m + 1))))
    kk' L.unop.len}
  {v : Mark k (m + 1)}

include hp in
/-- At the time one the rows and the split product are those of the framing and the slope. -/
private theorem IsMeetEndAt.fieldsAt_one (he : IsMeetEndAt ⟨a₀, ha₀⟩ D z s) {a : ℝ}
    (hproduct : D.endProduct s.1 = meetValueProduct (startDir (smoothPoint z s).1)
      (meetFraming (p := p) ⟨a₀, ha₀⟩ (startDir (smoothPoint z s).1))
      (meetMapFactor p ⟨a₀, ha₀⟩ (startDir (smoothPoint z s).1)) a)
    {τ : (Fin (L.unop.len + 1) → ℝ) → ℝ} (hc1 : DualEnds.rowClock τ s.1 = 1) :
    let T := D.fieldsAt τ (fun a ↦ slopeMatrix p (g a)) a₀
    T.rows s.1 = dualRows (slopeMatrix p 1) (meetEndFraming (startDir (smoothPoint z s).1)
      (meetFraming (p := p) ⟨a₀, ha₀⟩ (startDir (smoothPoint z s).1))) ∧
    T.splitForm s.1 = meetValueProduct (startDir (smoothPoint z s).1)
      (meetFraming (p := p) ⟨a₀, ha₀⟩ (startDir (smoothPoint z s).1))
      (meetMapFactor p ⟨a₀, ha₀⟩ (startDir (smoothPoint z s).1)) a := by
  intro T
  obtain ⟨hdual, hδ, -⟩ := meetMap_spec ⟨a₀, ha₀⟩ (smoothPoint z s).2
  have hB : T.rows s.1 = dualRows (slopeMatrix p 1) (meetEndFraming (startDir (smoothPoint z s).1)
      (meetFraming (p := p) ⟨a₀, ha₀⟩ (startDir (smoothPoint z s).1))) := by
    show rowsPath _ _ _ _ _ = _
    rw [hc1, rowsPath_one, he.framing]
    simp only [ha₀]
  have hL : T.framing s.1 = D.endFraming s.1 := by
    show dualFramingPath _ _ _ = _
    rw [hc1, dualFramingPath_one]
  have hq : T.product s.1 = D.endProduct s.1 := by
    show (1 - DualEnds.rowClock τ s.1) • D.startProduct s.1 +
      DualEnds.rowClock τ s.1 • D.endProduct s.1 = _
    rw [hc1, sub_self, zero_smul, zero_add, one_smul]
  refine ⟨hB, ?_⟩
  rw [DualFields.splitForm, hB, hL, hq, he.framing, hproduct]
  have h1 := ha₀ ▸ hdual a₀
  exact splitProduct_meetValueProduct h1 hδ hp

include hp in
/-- Within four times the entry the slopes allow the second derivatives at the time one. -/
private theorem IsMeetEndAt.isSlopeForm_released (he : IsMeetEndAt ⟨a₀, ha₀⟩ D z s)
    (h : IsDualEnds (fun a ↦ slopeMatrix p (g a)) a₀ D) {X : ℝ}
    (hX : |X| ≤ 4 * axisEntry (meetMap p ⟨a₀, ha₀⟩ (startDir (smoothPoint z s).1))) (b : ι) :
    let τ := StraightFrame.moveTime (fun _ : Fin (L.unop.len + 1) ↦ (1 : ℝ))
    let T := D.fieldsAt τ (fun a ↦ slopeMatrix p (g a)) a₀
    let τ₀ := StraightFrame.moveTime (fun _ : Fin (L.unop.len + 1) ↦ (0 : ℝ)) s.1
    let r := T.readSlopes (fun a ↦ slopeMatrix p (g a)) s.1 a₀ (Fin.last (p : ℕ))
    IsSlopeForm (T.readSlopes (fun a ↦ slopeMatrix p (g a)) s.1 b) (T.frame.rows s.1)
      (T.frame.formAt τ₀ s.1 + deriv (deriv fun Y ↦ T.frame.profileAt τ₀ Y s.1) X •
        vecMulVec r r) := by
  intro τ T τ₀ r
  have hτ : τ s.1 = 1 := by simp [τ, StraightFrame.moveTime, acrossScale_one]
  have hτ0 : τ₀ = 0 := by simp [τ₀, StraightFrame.moveTime, acrossScale_zero]
  have hc1 : DualEnds.rowClock τ s.1 = 1 := by
    rw [DualEnds.rowClock, hτ, pieceClock_one (show 0 ≤ 2 by norm_num)]
  have hf1 : DualEnds.formClock τ s.1 = 1 := by
    rw [DualEnds.formClock, hτ, pieceClock_one (show 1 ≤ 2 by norm_num)]
  have hprof : (fun Y ↦ T.frame.profileAt τ₀ Y s.1) = fun Y ↦ D.endProfile (Y, s.1) :=
    funext fun Y ↦ by
      rw [hτ0]
      simp [StraightFrame.profileAt, pieceClock_zero, T, DualFields.frame, DualEnds.fieldsAt,
        DualEnds.baseFields, hf1]
  have hform : T.frame.formAt τ₀ s.1 = D.endFactor s.1 • birthModelForm (D.endScale s.1)
      (T.readRows s.1) (dualRow (T.readRows s.1) (Fin.last (p : ℕ))) := by
    rw [hτ0]
    simp [StraightFrame.formAt, pieceClock_zero, straightPathForm, T, DualFields.frame,
      DualEnds.fieldsAt, DualEnds.baseFields, hf1]
  rw [hprof, hform]
  refine he.isSlopeForm_endModel hp ha₀ h hc1 ?_ b
  have hc := he.abs_deriv_deriv_endProfile_mul_le ha₀ hX
  simp only [meetConeBound]
  nlinarith [neg_abs_le (deriv (deriv fun Y ↦ D.endProfile (Y, s.1)) X),
    sq_nonneg (axisEntry (meetMap p ⟨a₀, ha₀⟩ (startDir (smoothPoint z s).1))), he.factor,
    (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

include hp in
/-- **The data along the axes at all shares of the values at the time one**, over intervals within
four times the entry in the direction of the axis. -/
theorem IsMeetEndAt.exists_hasMemberAxisData_released (he : IsMeetEndAt ⟨a₀, ha₀⟩ D z s)
    (h : IsDualEnds (fun a ↦ slopeMatrix p (g a)) a₀ D) {a : ℝ}
    (hproduct : D.endProduct s.1 = meetValueProduct (startDir (smoothPoint z s).1)
      (meetFraming (p := p) ⟨a₀, ha₀⟩ (startDir (smoothPoint z s).1))
      (meetMapFactor p ⟨a₀, ha₀⟩ (startDir (smoothPoint z s).1)) a)
    (hv : ReadsRows p v) (hv₂ : v.2.1.1 = 1) (hv₃ : v.2.2 = 0)
    (hlast : ∀ b, b ≤ p → v.1 b ⬝ᵥ lastUnit k (m + 1) = 0)
    {J : ∀ b, IntSimplex (kk b) L.unop.len}
    (hJ : IsPlanePlaced (D.timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ fun _ ↦ 1).centre
      (D.timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ fun _ ↦ 1).plane
      ((D.timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ fun _ ↦ 1).timedHeight (Fin.last (k + m))
        fun _ ↦ 0) J)
    (sh : C(ExtSimplex L.unop.len, unitInterval))
    (o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (m + 1 + 1)))))
    (ho : ∀ u, o u ∈ fibre ρ.M u)
    (hU : ∀ u : ExtSimplex L.unop.len, IsSourcePlane (D.plane u.1) (Fin.last (k + m))
      (pathStart (markProj π (Mark k (m + 1))) (ρ.label ⟨(o u, u), ho u⟩)))
    (hsrc : ∀ w, (pathStart (markProj π (Mark k (m + 1))) (ρ.label ⟨(o s, s), ho s⟩)).1 w = 0 ↔
      ∃ y, D.plane s.1 y = y ∧
        euclidVectorL (k + (m + 1 + 1)) (slopeLift (Fin.last (k + m)) a *ᵥ y) = w)
    (hvalue : (ρ.label ⟨(o s, s), ho s⟩).1.1.2 =
      (markTwistAction k (m + 1)).act (timesEuclid (horizontalLift
          (shearedMap (startDir (smoothPoint z s).1)
            (meetFraming (p := p) ⟨a₀, ha₀⟩ (startDir (smoothPoint z s).1))
            (meetMapFactor p ⟨a₀, ha₀⟩ (startDir (smoothPoint z s).1)))))
        (shearRowMark p (meetMap p ⟨a₀, ha₀⟩ (startDir (smoothPoint z s).1)) v))
    (hlo : -(4 * axisEntry (meetMap p ⟨a₀, ha₀⟩ (startDir (smoothPoint z s).1))) ≤
      (J (Fin.last (k + m)).castSucc).a 0 s)
    (hhi : (J (Fin.last (k + m)).castSucc).b (Fin.last _) s ≤
      4 * axisEntry (meetMap p ⟨a₀, ha₀⟩ (startDir (smoothPoint z s).1))) :
    ∃ dom φ G sh', IsBirthChart (l := 0) p
        (memberOverPoint (planeGraphSet
          (D.timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ fun _ ↦ 1).centre
          (D.timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ fun _ ↦ 1).plane
          ((D.timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ fun _ ↦ 1).timedHeight (Fin.last (k + m))
            fun _ ↦ 0) J) s) dom φ G sh' ∧
      HasMemberAxisData p (IsPairClass g (p : ℕ))
        (simplexMembers (planeGraphLabelled (h.isStraightFrame_timedFrame _).isPlaneField
          (h.isStraightFrame_timedFrame _).contDiff_centre
          ((h.isStraightFrame_timedFrame _).contDiff_timedHeight _ _) hJ
          (markTwistAction k (m + 1)) sh ρ (sectionPoints _ o ho) fun q ↦ hU q.1.2) s) dom φ G := by
  obtain ⟨hdual, hδ, -⟩ := meetMap_spec ⟨a₀, ha₀⟩ (smoothPoint z s).2
  have h1 := ha₀ ▸ hdual a₀
  have hc1 : DualEnds.rowClock (StraightFrame.moveTime fun _ : Fin (L.unop.len + 1) ↦ (1 : ℝ))
      s.1 = 1 := by
    simp [DualEnds.rowClock, StraightFrame.moveTime, acrossScale_one,
      pieceClock_one (show 0 ≤ 2 by norm_num)]
  obtain ⟨hB, hsplit⟩ := he.fieldsAt_one hp ha₀ hproduct hc1
  have hF := h.isDualFields_fieldsAt _ (DualEnds.contDiff_moveTime fun _ ↦ (1 : ℝ))
  have hR₀ : ∀ (b : Fin ((p : ℕ) + 1)) (r : Fin (k + (m + 1))), (p : ℕ) + 1 ≤ m + 1 + b →
      (r : ℕ) = k + (m + 1) + b - ((p : ℕ) + 1) → ∀ y, (slopeMatrix p (g a₀) *ᵥ y) b = y r :=
    fun b r _ hr y ↦ by
      rw [ha₀]
      exact slopeMatrix_one_mulVec hp b hr y
  refine (h.isStraightFrame_timedFrame _).exists_hasMemberAxisData_sharedGraph
    (a₀ := a₀) (g := g) (θ := fun _ ↦ 0) (p := p) rfl (Nat.succ_pos m) (by simp; omega)
    (fun b r hb hr x ↦ IsDualEnds.readSlopes_apply _ (hR₀ b r hb hr) s.1 x) rfl
    (DualEnds.rowProjection_readSlopes h (DualEnds.contDiff_moveTime _) hc1 _)
    (fun b x e _ ↦ ?_) hJ sh o ho hU hsrc (fun c ↦ ⟨c ^ 2 - a ^ 2, fun x x' _ _ ↦ ?_⟩)
    (fun c b x _ _ ↦ ?_) ?_ fun X hX ↦ ?_
  · rw [DualFields.readSlopes, ← mulVec_mulVec]
    refine (slopeMatrix_mulVec_rowDir hp (g b) e _).trans ?_
    simp [-mulVec_mulVec]
    rfl
  · rw [hvalue]
    refine (weightedDot_carriedMark h1 hδ hv₂ c x x').trans ?_
    show _ = orthoRead _ x ⬝ᵥ orthoRead _ x' + _
    rw [orthoRead_dotProduct (hF.posDef_splitForm s.1), hsplit, dotProduct_meetValueProduct,
      dotProduct_meetValueProduct]
    ring
  · rw [hvalue]
    refine (dotProduct_carriedMark h1 hδ hp hv hlast c b x).trans ?_
    show _ = ((_ * orthoBasis _) *ᵥ orthoRead _ x) b
    rw [← mulVec_mulVec, hB]
    exact congrArg (fun y ↦ (dualRows _ _ *ᵥ y) b)
      (orthoLift_orthoRead (hF.posDef_splitForm s.1) x).symm
  · rw [hvalue]
    exact hv₃
  · intro c _ b
    refine he.isSlopeForm_released hp ha₀ h ?_ b
    have hX' := mem_Ioo.2 (hX (axisDir k (m + 1)))
    dsimp only at hX'
    rw [(h.isStraightFrame_timedFrame _).axisPoint_axisDir (Nat.succ_pos m)
      (by simp; omega) a₀
      (fun c r hc hr ↦ IsDualEnds.readSlopes_apply _ (hR₀ c r hc hr) s.1)] at hX'
    rw [show axisDir k (m + 1) = (Fin.last (k + m)).castSucc from
      Fin.ext (by simp [axisDir])] at hX'
    exact abs_le.2 ⟨hlo.trans hX'.1.le, hX'.2.le.trans hhi⟩

section Chain

variable {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ} {i₀ : s}
  {d : (Fin (k + (m + 1 + 1)) → SimplexCategory)ᵒᵖ}
  {B : TangleGeneral.Local.Sub (markedTangles (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1)))}
  {P : ∀ {K : (Fin (k + (m + 1 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1))).obj K).obj L → Prop}
  {hP : (newMarking (baseMap 0 k (m + 1 + 1))
    (filtrationCondition k (m + 1) ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking (baseMap 0 k (m + 1 + 1))
      (filtrationCondition k (m + 1) ((p : ℕ) + 1)))
    (oneNewSub (baseMap 0 k (m + 1 + 1)) (middleCondition k (m + 1) ((p : ℕ) + 1)) hP))
  (hBP : ∀ {d L}
    (z : ((markedTangles (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1))).obj d).obj L),
      B.Mem z → P z)
  (hle : memberwiseSub (HasBirthFormNear p (IsPairClass (fun i : s ↦ g i) (p : ℕ)))
    (fun g _ h ↦ h.restrict g) ≤ B)
  (hall : B ≤ markedSub (filtrationCondition k (m + 1) ((p : ℕ) + 2)) (baseMap 0 k (m + 1 + 1)))
  {S : SimplexData ((birthPart (baseMap 0 k (m + 1 + 1)) p
      (IsPairClass (fun i : s ↦ g i) (p : ℕ)) B IsStarMember d ⊓
        newPart h.mem_of_simplicial d :
    ((markedTangles (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1))).obj d).Subcomplex) : SSet.{0})}
  (C : DualChoice S (Fin.last (k + m)) (fun i : s ↦ slopeMatrix p (g i)) i₀)
  (u : ∀ {L}, S.Data L → (meetFrameSet p (fun i : s ↦ g i) : SSet.{0}).obj L)
  (slot : ∀ {L}, S.Data L →
    (d.unop ⟶ HigherCat.cellIndex (k + (m + 1 + 1)) (k + (m + 1 + 1))))
  (hi₀ : g i₀ = 1)
  (congr₁ : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
    meetEndIntervals ⟨i₀, hi₀⟩ (u D) (slot D) = meetEndIntervals ⟨i₀, hi₀⟩ (u D') (slot D'))
  (natural₁ : ∀ {L L'} (φ : L ⟶ L') (D : S.Data L),
    meetEndIntervals ⟨i₀, hi₀⟩ (u (S.comap φ D)) (slot (S.comap φ D)) =
      fun a ↦ (meetEndIntervals ⟨i₀, hi₀⟩ (u D) (slot D) a).spatial φ.unop.toOrderHom)
  (hplaced : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    let E := (C.ends D).withEndFactor
      ((C.ends D).movedFactor (fun _ ↦ 6 * ((m : ℝ) + 2)) w)
    IsPlanePlaced (E.timedFrame (fun i : s ↦ slopeMatrix p (g i)) i₀ fun _ ↦ 1).centre
      (E.timedFrame (fun i : s ↦ slopeMatrix p (g i)) i₀ fun _ ↦ 1).plane
      ((E.timedFrame (fun i : s ↦ slopeMatrix p (g i)) i₀ fun _ ↦ 1).timedHeight
        (Fin.last (k + m)) fun _ ↦ 0) (meetEndIntervals ⟨i₀, hi₀⟩ (u D) (slot D)))
  (hlowered : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    dualGraph ((C.isDualEnds D).withMovedFactor contDiff_const (fun _ ↦ by positivity) w)
      C.action (hplaced w D) (C.source (fun _ ↦ 1) D) (C.point D) (C.point_mem _ D)
      (C.isSource _ D) ∈
        (birthPart (baseMap 0 k (m + 1 + 1)) p (IsPairClass (fun i : s ↦ g i) (p : ℕ)) B
            IsStarMember d ⊓ newPart h.mem_of_simplicial d :
          ((markedTangles (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1))).obj d).Subcomplex).obj L)

include hp hBP hle hall in
/-- **The release of moves to the chosen maps stays in the new part at the births**, when their
values at the source points are the carried marks and their products those of the slopes of the
source planes. -/
theorem DualChoice.releasedGraph_mem (hα : C.action = markTwistAction k (m + 1))
    (hv : ReadsRows p v) (hv₂ : v.2.1.1 = 1) (hv₃ : v.2.2 = 0)
    (hlast : ∀ b, b ≤ p → v.1 b ⬝ᵥ lastUnit k (m + 1) = 0) {L : SimplexCategoryᵒᵖ}
    (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    (he : ∀ x, IsMeetEndAt (⟨i₀, hi₀⟩ : ∃ i : s, g i = 1) (C.ends D) (u D) x)
    (hsrc : ∀ x : ExtSimplex L.unop.len, ∃ a : ℝ,
      (C.ends D).endProduct x.1 = meetValueProduct (startDir (smoothPoint (u D) x).1)
        (meetFraming (p := p) (⟨i₀, hi₀⟩ : ∃ i : s, g i = 1) (startDir (smoothPoint (u D) x).1))
        (meetMapFactor p (⟨i₀, hi₀⟩ : ∃ i : s, g i = 1) (startDir (smoothPoint (u D) x).1)) a ∧
      ∀ q, (pathStart (markProj (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1)))
          ((C.source (fun _ ↦ 1) D).label ⟨(C.point D x, x), C.point_mem _ D x⟩)).1 q = 0 ↔
        ∃ y, (C.ends D).plane x.1 y = y ∧ euclidVectorL (k + (m + 1 + 1))
          (slopeLift (Fin.last (k + m)) a *ᵥ y) = q)
    (hvalue : ∀ x : ExtSimplex L.unop.len,
      (sourceLabel (C.source (fun _ ↦ 1) D) (C.point D) (C.point_mem (fun _ ↦ 1) D) x).1.1.2 =
        (markTwistAction k (m + 1)).act (timesEuclid (horizontalLift
          ((meetValue ⟨i₀, hi₀⟩ (u D) x.1).comp (axisShift (meetValue ⟨i₀, hi₀⟩ (u D) x.1)))))
          (shearRowMark p (meetValue ⟨i₀, hi₀⟩ (u D) x.1) v)) :
    let Φ := C.loweredEnd ⟨i₀, hi₀⟩ u slot congr₁ natural₁ hplaced hlowered
    planeGraphLabelled (Φ.isPlaneField _ D) (Φ.contDiff_centre _ D) (Φ.contDiff_height _ D)
        (Φ.placed _ D) Φ.action (Φ.releasedShare w D) (Φ.source (fun _ ↦ 1) D)
        (sectionPoints _ (Φ.point D) (Φ.point_mem (fun _ ↦ 1) D))
        (fun q ↦ Φ.isSource (fun _ ↦ 1) D q.1.2) ∈
      (birthPart (baseMap 0 k (m + 1 + 1)) p (IsPairClass (fun i : s ↦ g i) (p : ℕ)) B
          IsStarMember d ⊓ newPart h.mem_of_simplicial d :
        ((markedTangles (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1))).obj d).Subcomplex).obj L := by
  intro Φ
  refine Φ.releaseMem_of_data h (fun _ ↦ toSubmodule_baseGrass) (Nat.succ_pos m)
    hBP hle hall D w fun x ↦ ?_
  obtain ⟨a, hproduct, hplanes⟩ := hsrc x
  obtain ⟨hlo, hhi⟩ := meetEndIntervals_axis_le (hone := ⟨i₀, hi₀⟩) (u D) (slot D) x
  have hf : 6 * ((m : ℝ) + 2) ≤
      (C.ends D).movedFactor (fun _ ↦ 6 * ((m : ℝ) + 2)) (fun _ ↦ 1) x.1 := by
    simp [DualEnds.movedFactor, TangleGeneral.Generation.vertexRamp_one]
  have key := ((he x).withEndFactor (f := (C.ends D).movedFactor (fun _ ↦ 6 * ((m : ℝ) + 2))
      fun _ ↦ 1) hf).exists_hasMemberAxisData_released (g := fun i : s ↦ g i) hp hi₀
    ((C.isDualEnds D).withMovedFactor contDiff_const (fun _ ↦ by positivity) _) hproduct hv hv₂
    hv₃ hlast (J := meetEndIntervals ⟨i₀, hi₀⟩ (u D) (slot D)) (hplaced _ D)
    (Φ.releasedShare w D) (C.point D) (C.point_mem _ D) (C.isSource _ D) hplanes
    (by
      have hx := hvalue x
      rw [meetValue_eq] at hx
      exact hx) hlo hhi
  show ∃ dom φ F sh', _ ∧ HasMemberAxisData p _ (simplexMembers (planeGraphLabelled _ _ _ _
    C.action _ _ _ _) x) dom φ F
  rw [hα]
  exact key

end Chain

end TangleGeneral.Higher

end
