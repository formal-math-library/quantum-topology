import Canon.TangleGeneral.Higher.Proofs.Birth.LegChoices
import Canon.TangleGeneral.Higher.Proofs.Birth.Param
import Canon.TangleGeneral.Higher.Proofs.ShearLabel

/-!
# Natural frames along turns with smooth starting planes

The frames along a turn are continuous, and their starts need not be smooth when the starting
planes are.  Near the start of these frames a smooth choice of horizontal vectors, projected to the
plane, is a frame of it, and the straight path of the changes of basis back to the identity carries
it along the turn.  Such choices are made naturally at all simplices, so the turns onto the rows
with smooth starting planes lift naturally to the parameters over the rows.

## Main definitions

* `TangleGeneral.Higher.rowTurnSet`: the turns onto the rows with smooth starting planes.
* `TangleGeneral.Higher.turnLift`: **their natural lifts.**

## Main results

* `TangleGeneral.Higher.plane_liftPath`: the planes of a lift are those of its turn.
-/

open CategoryTheory Opposite HigherBord HigherTangle HigherCat
open scoped unitInterval ContDiff InnerProductSpace

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- The frame along a turn at its start projects onto the starting plane. -/
theorem frames_apply_leftInverse (γ : CapTurn k n) (y : Fin (k + (n + 1)) → ℝ) :
    (CapTurn.frames γ).1 0 (leftInverse ((CapTurn.frames γ).1 0) y) =
      boxCoords _ ((1 - (γ.1 0).1) (euclidVectorL _ y)) := by
  set f := (CapTurn.frames γ).1 0
  have he : (γ.1 0).toSubmoduleᗮ =
      LinearMap.range ((euclidVectorL (k + (n + 1))).comp f).toLinearMap := by
    conv_lhs => rw [← congrArg (fun δ : CapTurn k n ↦ δ.1 0) (CapTurn.plane_frames γ)]
    rw [CapFrames.plane_apply, toSubmodule_normalPlaneOf, Submodule.orthogonal_orthogonal]
  set z := (1 - (γ.1 0).1) (euclidVectorL _ y) with hz
  have hidem : ∀ x, (γ.1 0).1 ((γ.1 0).1 x) = (γ.1 0).1 x := fun x ↦
    DFunLike.congr_fun (γ.1 0).2.1.isIdempotentElem.eq x
  obtain ⟨w, hw⟩ : z ∈ LinearMap.range ((euclidVectorL (k + (n + 1))).comp f).toLinearMap := by
    rw [← he, mem_orthogonal_toSubmodule_iff, hz]
    simp [hidem]
  have hfw : f w = boxCoords _ z := euclidVectorL_injective _
    (hw.trans (euclidVectorL_boxCoords z).symm)
  have hpair : pairing f (y - f w) = 0 := funext fun j ↦ by
    have h₁ : (γ.1 0).1 (euclidVectorL _ (f (Pi.single j 1))) = 0 :=
      (mem_orthogonal_toSubmodule_iff _).1 (he ▸ ⟨_, rfl⟩)
    have h₂ : euclidVectorL _ (y - f w) = (γ.1 0).1 (euclidVectorL _ y) := by
      rw [map_sub, hfw, euclidVectorL_boxCoords, hz]
      simp
    have h₀ : ⟪euclidVectorL _ (f (Pi.single j 1)), euclidVectorL _ (y - f w)⟫_ℝ = 0 := by
      rw [h₂, ← ContinuousLinearMap.adjoint_inner_left, (γ.1 0).2.1.isSelfAdjoint.adjoint_eq, h₁,
        inner_zero_left]
    rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_empty, zero_add] at h₀
    simp only [euclidVectorL_inr, RCLike.inner_apply, conj_trivial] at h₀
    simp only [pairing, ContinuousLinearMap.coe_pi', FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.zero_apply]
    exact (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _).trans h₀
  have hinv : leftInverse f y = w := by
    have h : leftInverse f (y - f w) = 0 := by
      rw [leftInverse, ContinuousLinearMap.comp_apply, hpair, map_zero]
    rwa [map_sub, leftInverse_apply ((CapTurn.frames γ).2.1 0), sub_eq_zero] at h
  rw [hinv]
  exact hfw

variable (k n) in
/-- The starting projection of a turn onto the rows. -/
def startProjection (p : Fin (n + 1)) : C(RowTurns k n p,
    EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))) :=
  ⟨fun γ ↦ (γ.1.1 0).1, continuous_subtype_val.comp ((continuous_eval_const 0).comp
    (continuous_subtype_val.comp continuous_subtype_val))⟩

variable (k n) in
/-- **The families of turns onto the rows with smooth starting planes.** -/
abbrev rowTurnSet (p : Fin (n + 1)) :
    SSet.Subcomplex (ContinuousMap.yonedaPresheaf extSimplexTop (RowTurns k n p) : SSet.{0}) :=
  Generation.smoothPart (startProjection k n p)

variable {p : Fin (n + 1)}

/-- The turn of a family at a parameter. -/
def turnPoint {L : SimplexCategoryᵒᵖ} (x : (rowTurnSet k n p : SSet.{0}).obj L) :
    C(ExtSimplex L.unop.len, RowTurns k n p) :=
  x.1

/-- The turns of a face are those at the mapped parameters. -/
theorem turnPoint_map {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L')
    (x : (rowTurnSet k n p : SSet.{0}).obj L) (s : ExtSimplex L'.unop.len) :
    turnPoint ((rowTurnSet k n p : SSet.{0}).map φ x) s =
      turnPoint x (ExtSimplex.map φ.unop.toOrderHom s) :=
  rfl

/-- The change of basis from the frame along a turn to horizontal vectors. -/
def startChange (γ : CapTurn k n) (v : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  (leftInverse ((CapTurn.frames γ).1 0)).comp ((horizontalIncl k n).comp v)

/-- It moves continuously. -/
theorem continuous_startChange :
    Continuous fun q : CapTurn k n × ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) ↦
      startChange q.1 q.2 := by
  have h : Continuous fun γ : CapTurn k n ↦ leftInverse ((CapTurn.frames γ).1 0) :=
    continuous_iff_continuousAt.2 fun γ ↦ ContinuousAt.comp (g := leftInverse)
      (f := fun γ : CapTurn k n ↦ (CapTurn.frames γ).1 0)
      (continuousAt_leftInverse ((CapTurn.frames γ).2.1 0))
      ((continuous_eval_const (0 : I)).comp
        (continuous_subtype_val.comp CapTurn.frames.continuous)).continuousAt
  exact (h.comp continuous_fst).clm_comp (continuous_const.clm_comp continuous_snd)

/-- Horizontal vectors near the start of the frames along a turn: their change of basis is near
the identity. -/
def IsNearStart (γ : CapTurn k n) (v : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) : Prop :=
  ‖startChange γ v - 1‖ < 1

/-- Being near the start is open. -/
theorem isOpen_setOf_isNearStart :
    IsOpen {q : CapTurn k n × ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) |
      IsNearStart q.1 q.2} :=
  isOpen_lt (continuous_norm.comp (continuous_startChange.sub continuous_const)) continuous_const

/-- The vectors near the start of one turn form a convex set. -/
theorem convex_setOf_isNearStart (γ : CapTurn k n) : Convex ℝ {v | IsNearStart γ v} := by
  intro v hv w hw a b ha hb hab
  have h : startChange γ (a • v + b • w) - 1 =
      a • (startChange γ v - 1) + b • (startChange γ w - 1) := by
    simp only [startChange, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul]
    obtain rfl : b = 1 - a := by linarith
    module
  refine mem_ball_zero_iff.1 ?_
  rw [h]
  exact (convex_ball 0 1) (mem_ball_zero_iff.2 hv) (mem_ball_zero_iff.2 hw) ha hb hab

/-- The start of the frames is near itself. -/
theorem isNearStart_startDir (γ : CapTurn k n) :
    IsNearStart γ (startDir (CapTurn.frames γ)) := by
  rw [IsNearStart, startChange, horizontalIncl_comp_startDir,
    show (leftInverse ((CapTurn.frames γ).1 0)).comp ((CapTurn.frames γ).1 0) = 1 from
      ContinuousLinearMap.ext fun v ↦ leftInverse_apply ((CapTurn.frames γ).2.1 0) v]
  simp

/-- The changes of basis from the start to vectors near it, straight back to the identity. -/
def backChange (q : CapTurn k n × ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))) (t : I) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  1 + (1 - (t : ℝ)) • (startChange q.1 q.2 - 1)

/-- They move continuously. -/
theorem continuous_backChange :
    Continuous fun q : (CapTurn k n × ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))) × I ↦
      backChange q.1 q.2 :=
  continuous_const.add ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
    ((continuous_startChange.comp continuous_fst).sub continuous_const))

/-- They are injective. -/
theorem injective_backChange {q : CapTurn k n × ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))}
    (hq : IsNearStart q.1 q.2) (t : I) : Function.Injective (backChange q t) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ norm_le_zero_iff.1 ?_
  set D := startChange q.1 q.2 - 1
  have hD : ‖D‖ < 1 := hq
  have e : v = -((1 - (t : ℝ)) • D v) := eq_neg_of_add_eq_zero_left hv
  have hle : ‖v‖ ≤ ‖D‖ * ‖v‖ := by
    conv_lhs => rw [e, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [t.2.1])).trans (D.le_opNorm v)
  nlinarith [norm_nonneg v]

/-- At the start they are the changes of basis to the vectors. -/
theorem backChange_zero (q : CapTurn k n × ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))) :
    backChange q 0 = startChange q.1 q.2 := by
  simp [backChange]

/-- At the end they are the identity. -/
theorem backChange_one (q : CapTurn k n × ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))) :
    backChange q 1 = 1 := by
  simp [backChange]

variable (k n) in
/-- The turns with vectors near the starts of their frames. -/
abbrev NearPairs : Type :=
  {q : CapTurn k n × ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) // IsNearStart q.1 q.2}

/-- The frames along a turn after the changes of basis move continuously. -/
theorem continuous_nearFrame : Continuous fun q : NearPairs k n × I ↦
    ((CapTurn.frames q.1.1.1).1 q.2).comp (backChange q.1.1 q.2) := by
  have h₁ : Continuous fun q : CapTurn k n × I ↦ (CapTurn.frames q.1).1 q.2 :=
    ((continuous_subtype_val.comp CapTurn.frames.continuous).comp continuous_fst).eval
      continuous_snd
  have h₂ : Continuous fun q : NearPairs k n × I ↦ (q.1.1, q.2) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  exact (h₁.comp (f := fun q : NearPairs k n × I ↦ (q.1.1.1, q.2))
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      continuous_snd)).clm_comp (continuous_backChange.comp h₂)

/-- The frames along the turns after the changes of basis, as paths. -/
def nearPairFrames :
    C(NearPairs k n, C(I, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))) :=
  (⟨_, continuous_nearFrame⟩ :
    C(NearPairs k n × I, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))).curry

/-- Their values. -/
theorem nearPairFrames_apply (q : NearPairs k n) (t : I) :
    nearPairFrames q t = ((CapTurn.frames q.1.1).1 t).comp (backChange q.1 t) :=
  ContinuousMap.curry_apply _ q t

/-- They are paths of frames of a cap. -/
theorem nearPairFrames_spec (q : NearPairs k n) :
    (∀ t, Function.Injective (nearPairFrames q t)) ∧
      (∀ v, nearPairFrames q 0 v (Fin.last (k + n)) = 0) ∧ nearPairFrames q 1 = lastFrame k n := by
  simp only [nearPairFrames_apply, backChange_one, (CapTurn.frames q.1.1).2.2.2]
  exact ⟨fun t ↦ ((CapTurn.frames q.1.1).2.1 t).comp (injective_backChange q.2 t),
    fun v ↦ (CapTurn.frames q.1.1).2.2.1 _, ContinuousLinearMap.ext fun _ ↦ rfl⟩

/-- **The lift of a turn by vectors near its start.** -/
def nearPaths : C(NearPairs k n, CapFrames k n) :=
  ⟨fun q ↦ ⟨nearPairFrames q, nearPairFrames_spec q⟩, nearPairFrames.continuous.subtype_mk _⟩

/-- The frames of the lift. -/
theorem nearPaths_apply (q : NearPairs k n) (t : I) :
    (nearPaths q).1 t = ((CapTurn.frames q.1.1).1 t).comp (backChange q.1 t) :=
  nearPairFrames_apply q t

/-- The start of the lift is that of the frames after a change of basis. -/
theorem startDir_nearPaths_eq_comp (q : NearPairs k n) :
    startDir (nearPaths q) = (startDir (CapTurn.frames q.1.1)).comp (backChange q.1 0) :=
  ContinuousLinearMap.ext fun v ↦
    congrArg (horizontal k n) (DFunLike.congr_fun (nearPaths_apply q 0) v)

/-- The starts of the lifts are the vectors projected to the planes. -/
theorem startDir_nearPaths (q : NearPairs k n) :
    startDir (nearPaths q) = (horizontal k n).comp ((boxCoords _).comp
      (((1 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) →L[ℝ] _) - (q.1.1.1 0).1).comp
        ((euclidVectorL _).comp ((horizontalIncl k n).comp q.1.2)))) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [startDir_nearPaths_eq_comp, backChange_zero]
  exact congrArg (horizontal k n) (frames_apply_leftInverse q.1.1 _)

/-- A set of frames which changes of basis keep holds the start of a lift with that of the frames
along the turn. -/
theorem startDir_nearPaths_mem_iff {V : Set ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))}
    (hV : ∀ L (C : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)), Function.Injective C →
      (L.comp C ∈ V ↔ L ∈ V)) (q : NearPairs k n) :
    startDir (nearPaths q) ∈ V ↔ startDir (CapTurn.frames q.1.1) ∈ V := by
  rw [startDir_nearPaths_eq_comp, hV _ _ (injective_backChange q.2 0)]

/-- The lifts have the planes of the turns. -/
theorem plane_nearPaths (q : NearPairs k n) : CapFrames.plane (nearPaths q) = q.1.1 := by
  refine Eq.trans ?_ (CapTurn.plane_frames _)
  refine Subtype.ext (ContinuousMap.ext fun t ↦ ?_)
  rw [CapFrames.plane_apply, CapFrames.plane_apply]
  refine Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff (normalPlaneOf _).2.1
    (normalPlaneOf _).2.1).2 ?_)
  refine (toSubmodule_normalPlaneOf _).trans (Eq.trans ?_ (toSubmodule_normalPlaneOf _).symm)
  simp only [nearPaths_apply]
  congr 1
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact ⟨backChange q.1 t v, rfl⟩
  · rintro _ ⟨w, rfl⟩
    obtain ⟨v, rfl⟩ := (LinearMap.injective_iff_surjective
      (f := (backChange q.1 t).toLinearMap)).1 (injective_backChange q.2 t) w
    exact ⟨v, rfl⟩

/-- The turns of a family move continuously. -/
theorem continuous_turnPoint_val {L : SimplexCategoryᵒᵖ}
    (x : (rowTurnSet k n p : SSet.{0}).obj L) : Continuous fun s ↦ (turnPoint x s).1 :=
  continuous_subtype_val.comp (turnPoint x).continuous

/-- The vectors near the starts along a family are open. -/
theorem isOpen_setOf_isNearStart_turnPoint {L : SimplexCategoryᵒᵖ}
    (x : (rowTurnSet k n p : SSet.{0}).obj L) :
    IsOpen {q : ExtSimplex L.unop.len × ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) |
      IsNearStart (turnPoint x q.1).1 q.2} := by
  have hc : Continuous fun q : ExtSimplex L.unop.len ×
      ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) ↦ ((turnPoint x q.1).1, q.2) :=
    ((continuous_turnPoint_val x).comp continuous_fst).prodMk continuous_snd
  have h := IsOpen.preimage hc isOpen_setOf_isNearStart
  simpa only [Set.preimage_setOf_eq] using h

variable (k n p) in
/-- Horizontal vectors near the start of the frames along a turn. -/
def liftMargins : SmoothMargins (rowTurnSet k n p : SSet.{0})
    ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) where
  Allows _ x s v := IsNearStart (turnPoint x s).1 v
  map_iff _ _ φ x s v := by rw [turnPoint_map]
  isOpen _ x := isOpen_setOf_isNearStart_turnPoint x
  convex _ x s := convex_setOf_isNearStart (turnPoint x s).1
  exists_allows _ x s := ⟨_, isNearStart_startDir (turnPoint x s).1⟩

variable {L L' : SimplexCategoryᵒᵖ} (x : (rowTurnSet k n p : SSet.{0}).obj L)

/-- The turns of a family with the chosen vectors. -/
def liftPair : C(ExtSimplex L.unop.len, NearPairs k n) :=
  ⟨fun s ↦ ⟨((turnPoint x s).1, (liftMargins k n p).choice x s),
      (liftMargins k n p).allows_choice x s⟩,
    ((continuous_turnPoint_val x).prodMk (by
      obtain ⟨G, hG, hG'⟩ := (liftMargins k n p).isSmooth_choice x
      exact (hG.continuous.comp continuous_subtype_val).congr hG')).subtype_mk _⟩

/-- Over a face they are those at the mapped parameters. -/
theorem liftPair_map (φ : L ⟶ L') (s : ExtSimplex L'.unop.len) :
    liftPair ((rowTurnSet k n p : SSet.{0}).map φ x) s =
      liftPair x (ExtSimplex.map φ.unop.toOrderHom s) :=
  Subtype.ext (Prod.ext (congrArg Subtype.val (turnPoint_map φ x s))
    ((liftMargins k n p).choice_map φ x s))

/-- Their values. -/
theorem liftPair_val (s : ExtSimplex L.unop.len) :
    (liftPair x s).1 = ((turnPoint x s).1, (liftMargins k n p).choice x s) :=
  rfl

/-- They are paths of frames. -/
def liftPath : C(ExtSimplex L.unop.len, CapFrames k n) :=
  nearPaths.comp (liftPair x)

/-- The lift at a parameter. -/
theorem liftPath_apply (s : ExtSimplex L.unop.len) : liftPath x s = nearPaths (liftPair x s) :=
  ContinuousMap.comp_apply nearPaths (liftPair x) s

/-- The starts of the lifts are the chosen vectors projected to the planes. -/
theorem startDir_liftPath (s : ExtSimplex L.unop.len) :
    startDir (liftPath x s) = (horizontal k n).comp ((boxCoords _).comp
      (((1 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) →L[ℝ] _) -
          startProjection k n p (turnPoint x s)).comp
        ((euclidVectorL _).comp
          ((horizontalIncl k n).comp ((liftMargins k n p).choice x s))))) := by
  rw [liftPath_apply, startDir_nearPaths, liftPair_val]
  rfl

/-- The starts are onto the rows. -/
theorem isOntoRows_liftPath (s : ExtSimplex L.unop.len) :
    IsOntoRows p (startDir (liftPath x s)) := by
  rw [liftPath_apply]
  refine (startDir_nearPaths_mem_iff (V := {L | IsOntoRows p L})
    (fun _ _ hC ↦ isOntoRows_comp_iff hC) (liftPair x s)).2 ?_
  rw [liftPair_val]
  exact (turnPoint x s).2

/-- The lifts have the planes of the turns. -/
theorem plane_liftPath (s : ExtSimplex L.unop.len) :
    CapFrames.plane (liftPath x s) = (turnPoint x s).1 := by
  rw [liftPath_apply, plane_nearPaths, liftPair_val]

/-- The paths of the lifts over a face are those at the mapped parameters. -/
theorem liftPath_map (φ : L ⟶ L') (s : ExtSimplex L'.unop.len) :
    liftPath ((rowTurnSet k n p : SSet.{0}).map φ x) s =
      liftPath x (ExtSimplex.map φ.unop.toOrderHom s) := by
  rw [liftPath_apply, liftPath_apply, liftPair_map]

variable (k n p) in
/-- **The natural lifts of the turns with smooth starting planes.** -/
def turnLift : (rowTurnSet k n p : SSet.{0}) ⟶ (rowFrameSet k n p : SSet.{0}) where
  app L := ↾fun x ↦ ⟨(⟨fun s ↦ ⟨liftPath x s, isOntoRows_liftPath x s⟩,
      (liftPath x).continuous.subtype_mk _⟩ : C(ExtSimplex L.unop.len, RowFrames k n p)), by
    obtain ⟨V, hV, hV'⟩ := (liftMargins k n p).isSmooth_choice x
    obtain ⟨P, hP, hP'⟩ := x.2
    have h₁ : ContDiff ℝ ∞ fun y ↦
        (euclidVectorL (k + (n + 1))).comp ((horizontalIncl k n).comp (V y)) :=
      contDiff_const.clm_comp (contDiff_const.clm_comp hV)
    have h₂ : ContDiff ℝ ∞ fun y ↦
        ((1 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) →L[ℝ] _) - P y).comp
          ((euclidVectorL (k + (n + 1))).comp ((horizontalIncl k n).comp (V y))) :=
      (contDiff_const.sub hP).clm_comp h₁
    have h₃ : ContDiff ℝ ∞ fun y ↦ (horizontal k n).comp ((boxCoords _).comp
        (((1 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) →L[ℝ] _) - P y).comp
          ((euclidVectorL (k + (n + 1))).comp ((horizontalIncl k n).comp (V y))))) :=
      contDiff_const.clm_comp (contDiff_const.clm_comp h₂)
    exact ⟨_, h₃, fun s ↦ by
          simp only [hP', hV']
          exact (startDir_liftPath x s).symm⟩⟩
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext <| ContinuousMap.ext
    fun s ↦ Subtype.ext <| liftPath_map x φ s

end TangleGeneral.Higher

end
