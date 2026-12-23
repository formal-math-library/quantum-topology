import Canon.Topology.Stratified.VariFraming.Fibration
import Canon.Models.MooreScalePath

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialCategory

namespace VectInj.Framed.FibrationSanity

open VectInj.Framed

/-- At the object `(1, -id)`, the lift of `f = 2 • id` has frame `v ↦ f(-v) = -2 v`: its value at
the unit vector is `-2`. -/
theorem liftFrame_neg_two_smul :
    liftFrame ⟨1, ContinuousLinearEquiv.neg ℝ⟩ 1 le_rfl
        ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
        (fun x y hxy => by simpa using hxy)
        (EuclideanSpace.single (0 : Fin 1) 1) (0 : Fin 1) = -2 := by
  change (2 : ℝ) * (-(pad 1 1 (EuclideanSpace.single (0 : Fin 1) 1) (0 : Fin 1))) = -2
  rw [pad_apply, dif_pos (show ((0 : Fin 1) : ℕ) < 1 from Nat.one_pos)]
  simp

/-- The lifted frame is not the given map `2 • id` (which would give `2`). -/
theorem liftFrame_neg_two_smul_ne :
    liftFrame ⟨1, ContinuousLinearEquiv.neg ℝ⟩ 1 le_rfl
        ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
        (fun x y hxy => by simpa using hxy)
        (EuclideanSpace.single (0 : Fin 1) 1) (0 : Fin 1) ≠ 2 := by
  rw [liftFrame_neg_two_smul]
  norm_num

/-- The straight morphism from `(1, -id)` to the lifted object ends at `2 • id`. -/
theorem base_liftFrame_neg_two_smul :
    base ⟨1, ContinuousLinearEquiv.neg ℝ⟩ ⟨1, liftFrame ⟨1, ContinuousLinearEquiv.neg ℝ⟩ 1 le_rfl
        ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
        (fun x y hxy => by simpa using hxy)⟩ =
      (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
  base_liftFrame _ 1 le_rfl le_rfl _ _

/-- The frame change of `(1, id)` by `-1` as an isomorphism of `π₀` of the model, and its image in
`π₀ Vectinj` (the class of `-id` on `ℝ¹`) lifts along the endpoint functor. -/
theorem exists_lift_neg :
    let a : Framed := unitTop.obj ⟨1⟩
    let E : toHo a ≅ toHo (reframe a (ContinuousLinearEquiv.neg ℝ)) :=
      { hom := cls (straight a (reframe a (ContinuousLinearEquiv.neg ℝ)) le_rfl)
        inv := cls (straight (reframe a (ContinuousLinearEquiv.neg ℝ)) a le_rfl)
        hom_inv_id := (cls_comp _ _).trans ((congrArg cls
          (isIso_straight_reframe a (ContinuousLinearEquiv.neg ℝ)).1).trans (cls_id _).symm)
        inv_hom_id := (cls_comp _ _).trans ((congrArg cls
          (isIso_straight_reframe a (ContinuousLinearEquiv.neg ℝ)).2).trans (cls_id _).symm) }
    let F := (EnrichedFunctor.transport TopCat.toSSet endpointTop).homotopyCategoryMap
    ∃ (a' : HomotopyCategory Simplicial) (e' : toHo a ≅ a') (h : F.obj a' = F.obj (toHo
      (reframe a (ContinuousLinearEquiv.neg ℝ)))),
      F.map e'.hom ≫ eqToHom h = (F.mapIso E).hom :=
  isIsofibration_homotopyCategoryMap_endpoint _ _ _

/-- The same in the `[1]` form: the frame change of `(1, id)` by `-1`, inside the model of `[1]`,
lifts along its endpoint functor. -/
theorem exists_lift_neg_atMost :
    let a : AtMost 1 := ⟨unitTop.obj ⟨1⟩, le_rfl⟩
    let b : AtMost 1 := ⟨reframe a.1 (ContinuousLinearEquiv.neg ℝ), le_rfl⟩
    let E : toHoAtMost a ≅ toHoAtMost b :=
      { hom := clsAtMost a b (straight a.1 b.1 le_rfl)
        inv := clsAtMost b a (straight b.1 a.1 le_rfl)
        hom_inv_id := (clsAtMost_comp _ _ _ _ _).trans ((congrArg _
          (isIso_straight_reframe a.1 (ContinuousLinearEquiv.neg ℝ)).1).trans
            (clsAtMost_id _).symm)
        inv_hom_id := (clsAtMost_comp _ _ _ _ _).trans ((congrArg _
          (isIso_straight_reframe a.1 (ContinuousLinearEquiv.neg ℝ)).2).trans
            (clsAtMost_id _).symm) }
    let F := (EnrichedFunctor.transport TopCat.toSSet (endpointAtMostTop 1)).homotopyCategoryMap
    ∃ (a' : HomotopyCategory (TransportEnrichment TopCat.toSSet.{0} (AtMost 1)))
      (e' : toHoAtMost a ≅ a') (h : F.obj a' = F.obj (toHoAtMost b)),
      F.map e'.hom ≫ eqToHom h = (F.mapIso E).hom :=
  isIsofibration_homotopyCategoryMap_endpointAtMost 1 _ _ _

/-- The functor of the tangential structure `tangential` (the model over `Vectinj`) is an
isofibration on `π₀`. -/
theorem isIsofibration_tangential :
    tangential.toVectInj.homotopyCategoryMap.IsIsofibration :=
  isIsofibration_homotopyCategoryMap_endpoint

/-- `ℤ≥0 → Framed` is not a fibration of simplicial categories: the isomorphism
`(1, id) ≅ (1, -id)` of `π₀` of the model would lift to an object `k` of `ℤ≥0` with
`(k, id) = (1, -id)`; the frames differ at the unit vector (`1` or `0` against `-1`). -/
theorem not_isDwyerKanFibration_unit :
    ¬ (EnrichedFunctor.transport TopCat.toSSet unitTop).IsDwyerKanFibration := by
  intro h
  let a : Framed := unitTop.obj ⟨1⟩
  let E : toHo a ≅ toHo (reframe a (ContinuousLinearEquiv.neg ℝ)) :=
    { hom := cls (straight a (reframe a (ContinuousLinearEquiv.neg ℝ)) le_rfl)
      inv := cls (straight (reframe a (ContinuousLinearEquiv.neg ℝ)) a le_rfl)
      hom_inv_id := (cls_comp _ _).trans ((congrArg cls
        (isIso_straight_reframe a (ContinuousLinearEquiv.neg ℝ)).1).trans (cls_id _).symm)
      inv_hom_id := (cls_comp _ _).trans ((congrArg cls
        (isIso_straight_reframe a (ContinuousLinearEquiv.neg ℝ)).2).trans (cls_id _).symm) }
  obtain ⟨k, -, hk, -⟩ := h.isIsofibration
    (show HomotopyCategory NatPoset.Simplicial from (⟨1⟩ : NatPoset)) _ E
  have key := congrArg (fun c : Framed => if h0 : 0 < c.dim then
    c.frame (EuclideanSpace.single ⟨0, h0⟩ 1) ⟨0, h0⟩ else 0) hk
  change (if h0 : 0 < NatPoset.val k then
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (NatPoset.val k))))
        (EuclideanSpace.single ⟨0, h0⟩ 1) ⟨0, h0⟩ else 0) =
    (if h0 : 0 < 1 then ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1))).trans
        (ContinuousLinearEquiv.neg ℝ)) (EuclideanSpace.single ⟨0, h0⟩ 1) ⟨0, h0⟩ else 0) at key
  rw [dif_pos Nat.one_pos] at key
  split_ifs at key <;> norm_num at key

/-- `ℤ≥0 → Framed` is a Dwyer–Kan equivalence and not a fibration: the two classes differ. -/
theorem isDwyerKanEquivalence_and_not_isDwyerKanFibration_unit :
    (EnrichedFunctor.transport TopCat.toSSet unitTop).IsDwyerKanEquivalence ∧
      ¬ (EnrichedFunctor.transport TopCat.toSSet unitTop).IsDwyerKanFibration :=
  ⟨isDwyerKanEquivalence_unit, not_isDwyerKanFibration_unit⟩

section Lifting

open unitInterval MooreLiftData
open scoped NNReal

/-- The segment of the path `s ↦ s` in `ℝ` up to time `1/2`, read at time `1`: it has stopped at
`1/2` (a segment that ran on would read `1`). -/
theorem segment_val_half :
    ((segment (⟨Subtype.val, continuous_subtype_val⟩ : C(I, ℝ))
      ⟨1 / 2, by norm_num, by norm_num⟩).1.2 1 : ℝ) = 1 / 2 := by
  change min ((1 : ℝ≥0) : ℝ) (1 / 2) = 1 / 2
  norm_num

/-- The end-point evaluation at the straight morphism `(1, id) → (1, -id)` is `-id`: its value at
the unit vector is `-1`. -/
theorem endpointMap_straight_reframe_neg :
    (endpointMap (unitTop.obj ⟨1⟩) (reframe (unitTop.obj ⟨1⟩) (ContinuousLinearEquiv.neg ℝ))
      (straight _ _ le_rfl)).1 (EuclideanSpace.single (0 : Fin 1) 1) (0 : Fin 1) = -1 := by
  change (endpoint (straight (unitTop.obj ⟨1⟩)
    (reframe (unitTop.obj ⟨1⟩) (ContinuousLinearEquiv.neg ℝ)) le_rfl)).1 _ _ = _
  rw [endpoint_straight_reframe]
  change -(EuclideanSpace.single (0 : Fin 1) (1 : ℝ) (0 : Fin 1)) = -1
  simp

/-- The lift at time `1/2` of the path `s ↦ (1 + s) • id` from the identity of `(1, id)` ends at
`(3/2) • id`. -/
theorem endpoint_extend_scalePath :
    (endpoint (extend (a := unitTop.obj ⟨1⟩) (b := unitTop.obj ⟨1⟩)
      ⟨(idPath _, scalePath), endpoint_idPath_eq_scalePath_zero⟩
      ⟨1 / 2, by norm_num, by norm_num⟩)).1 (EuclideanSpace.single (0 : Fin 1) 1) (0 : Fin 1) =
        3 / 2 := by
  rw [endpoint_extend]
  change ((1 + 1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 3 / 2
  norm_num

/-- The lift at time `1/2` has length `1/2`: the identity has length `0`. -/
theorem extend_scalePath_length :
    ((extend (a := unitTop.obj ⟨1⟩) (b := unitTop.obj ⟨1⟩)
      ⟨(idPath _, scalePath), endpoint_idPath_eq_scalePath_zero⟩
      ⟨1 / 2, by norm_num, by norm_num⟩).1.1.1 : ℝ) = 1 / 2 := by
  rw [extend_length]
  change ((0 : ℝ≥0) : ℝ) + 1 / 2 = 1 / 2
  norm_num

/-- The lifting function's clause `p ∘ λ(e, f) = f`, read at time `1/2` for the path
`s ↦ (1 + s) • id`: the lifted morphism lies over `(3/2) • id`. -/
theorem endpointLiftingFunction_lift_half :
    (endpointMap _ _ ((endpointLiftingFunction (unitTop.obj ⟨1⟩) (unitTop.obj ⟨1⟩)).lift
      ⟨(idPath _, scalePath), endpoint_idPath_eq_scalePath_zero⟩
      ⟨1 / 2, by norm_num, by norm_num⟩)).1 (EuclideanSpace.single (0 : Fin 1) 1) (0 : Fin 1) =
        3 / 2 := by
  have h := congrArg (fun g : C(I, Inj 1 1) => (g ⟨1 / 2, by norm_num, by norm_num⟩).1
    (EuclideanSpace.single (0 : Fin 1) 1) (0 : Fin 1))
    ((endpointLiftingFunction (unitTop.obj ⟨1⟩) (unitTop.obj ⟨1⟩)).comp_lift
      ⟨(idPath _, scalePath), endpoint_idPath_eq_scalePath_zero⟩)
  refine h.trans ?_
  change ((1 + 1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 3 / 2
  norm_num

/-- At time `0` the lift is the morphism it started from, the identity of `(1, id)`. -/
theorem endpointLiftingFunction_lift_zero :
    (endpointLiftingFunction (unitTop.obj ⟨1⟩) (unitTop.obj ⟨1⟩)).lift
      ⟨(idPath _, scalePath), endpoint_idPath_eq_scalePath_zero⟩ 0 = idPath _ :=
  (endpointLiftingFunction _ _).lift_zero _

end Lifting

end VectInj.Framed.FibrationSanity
