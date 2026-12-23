import Canon.Topology.Stratified.VariFraming.DwyerKan
import Canon.Models.EuclideanStrictFraming
import Canon.Models.MooreModelData
import Canon.Models.OneLoopScale

namespace VectInj.Framed.DwyerKanSanity

open CategoryTheory MonoidalCategory Simplicial Opposite TopologicalSpace MooreModelData
open scoped unitInterval

/-- Along the `2`-simplex `0 ↦ 0, 1 ↦ 1, 2 ↦ 1` of `Δ[1]` the time of `(1/2, 1/4, 1/4)` is the sum
`1/4 + 1/4 = 1/2` of the coordinates sent to `1` (not the coordinate `z 1 = 1/4`). -/
theorem toSSetEdgeTime_z₂ : (TopCat.toSSetEdgeTime ![0, 1, 1] z₂ : ℝ) = 1 / 2 := by
  simp [TopCat.toSSetEdgeTime, FunOnFinite.linearMap_apply_apply, coe_z₂, Finset.sum_filter,
    Fin.sum_univ_three]
  norm_num

/-- Non-example of a mis-reading: the time is not the barycentric coordinate `z 1` of the
simplex (here `1/4`), but the mass pushed to the vertex `1`. -/
theorem toSSetEdgeTime_z₂_ne : (TopCat.toSSetEdgeTime ![0, 1, 1] z₂ : ℝ) ≠ z₂ 1 := by
  rw [toSSetEdgeTime_z₂, coe_z₂]
  norm_num

/-- On the constant edge at `3` of `Sing ℝ` paired with the edge `0 → 1` of `Δ[1]`, the singular
homotopy of the straight-line contraction is the path `z ↦ (1 - z₁) · 3`: at the barycentre it is
`3/2`, strictly between the two ends `3` and `0`. -/
theorem toSSetHomotopy_lineContraction_mid :
    TopCat.toSSetObjEquiv (TopCat.of ℝ) (op ⦋1⦌)
      ((TopCat.toSSetHomotopy (X := TopCat.of ℝ) (Y := TopCat.of ℝ) lineContraction).h.app
        (op ⦋1⦌) (constThree, edge01)) mid = 3 / 2 := by
  change (1 - (TopCat.toSSetEdgeTime (SSet.stdSimplex.objEquiv edge01).toOrderHom mid : ℝ)) *
    (3 : ℝ) = 3 / 2
  have h :
      (TopCat.toSSetEdgeTime (SSet.stdSimplex.objEquiv edge01).toOrderHom mid : ℝ) = 1 / 2 := by
    simp [TopCat.toSSetEdgeTime, edge01, coe_mid]
  rw [h]
  norm_num

/-- `Sing ℝ → Sing (point)` is a weak equivalence of simplicial sets (`ℝ` is not a point). -/
theorem isWeakEquivalence_sing_real :
    SSet.IsWeakEquivalence (TopCat.toSSet.map
      (TopCat.ofHom (X := TopCat.of ℝ) (Y := TopCat.of Unit) realHEquivUnit.toFun)) :=
  TopCat.isWeakEquivalence_toSSet_map (X := TopCat.of ℝ) (Y := TopCat.of Unit) realHEquivUnit

/-- The criterion by a homotopy inverse, applied directly: `Sing ℝ → Sing (point)` with inverse
the singular map of the point `0`, the composite on `Sing ℝ` homotopic to the identity by the
singular homotopy of the straight-line contraction. -/
theorem isWeakEquivalence_sing_real' :
    SSet.IsWeakEquivalence (TopCat.toSSet.map
      (TopCat.ofHom (X := TopCat.of ℝ) (Y := TopCat.of Unit) (ContinuousMap.const ℝ ()))) := by
  refine SSet.isWeakEquivalence_of_homotopyInverse
    (TopCat.toSSet.map (TopCat.ofHom (X := TopCat.of Unit) (Y := TopCat.of ℝ)
      (ContinuousMap.const Unit (0 : ℝ)))) ?_ ?_
  · have H := TopCat.toSSetHomotopy (X := TopCat.of ℝ) (Y := TopCat.of ℝ) lineContraction.symm
    rw [← Functor.map_comp, ← TopCat.ofHom_comp]
    rw [TopCat.ofHom_id, CategoryTheory.Functor.map_id] at H
    exact ⟨H⟩
  · have H := TopCat.toSSetHomotopy (X := TopCat.of Unit) (Y := TopCat.of Unit)
      (ContinuousMap.Homotopy.refl (ContinuousMap.id Unit))
    rw [← Functor.map_comp, ← TopCat.ofHom_comp,
      show (ContinuousMap.const ℝ ()).comp (ContinuousMap.const Unit (0 : ℝ)) =
        ContinuousMap.id Unit from ContinuousMap.ext fun _ => rfl]
    rw [TopCat.ofHom_id, CategoryTheory.Functor.map_id] at H
    rw [TopCat.ofHom_id, CategoryTheory.Functor.map_id]
    exact ⟨H⟩

/-- The image `(1, id) → (2, id)` of `1 ≤ 2` under the homotopy equivalence of hom-spaces ends at
the inclusion `ℝ¹ ↪ ℝ²`: it sends `e₀ · 5` to `(5, 0)`. -/
theorem unitHomotopyEquiv_endpoint :
    (endpoint ((unitHomotopyEquiv ⟨1⟩ ⟨2⟩).toFun ⟨(), by norm_num⟩)).1
        (EuclideanSpace.single (0 : Fin 1) 5) (0 : Fin 2) = 5 ∧
      (endpoint ((unitHomotopyEquiv ⟨1⟩ ⟨2⟩).toFun ⟨(), by norm_num⟩)).1
        (EuclideanSpace.single (0 : Fin 1) 5) (1 : Fin 2) = 0 := by
  change (NatPoset.inclusion (by norm_num : 1 ≤ 2)).1 (EuclideanSpace.single 0 5) 0 = 5 ∧
    (NatPoset.inclusion (by norm_num : 1 ≤ 2)).1 (EuclideanSpace.single 0 5) 1 = 0
  simp [NatPoset.inclusion_apply]

/-- The hom-space `(1, id) → (2, id)` of the model is not a point: the straight morphism (length
`0`) and the constant path of length `1` at the same inclusion are two different morphisms. So the
weak equivalence below is not an isomorphism. -/
theorem homSpace_one_two_nontrivial :
    ∃ γ δ : HomSpace (unitTop.obj ⟨1⟩) (unitTop.obj ⟨2⟩), γ ≠ δ := by
  refine ⟨straight _ _ (show 1 ≤ 2 by norm_num),
    ⟨⟨(1, ContinuousMap.const _ ⟨base (unitTop.obj ⟨1⟩) (unitTop.obj ⟨2⟩),
        base_injective_of_le (show 1 ≤ 2 by norm_num)⟩), fun _ _ => rfl⟩, rfl⟩, fun h => ?_⟩
  have := congrArg (fun γ : HomSpace _ _ => (γ.1.1.1 : ℝ)) h
  rw [show ((straight (unitTop.obj ⟨1⟩) (unitTop.obj ⟨2⟩)
      (show 1 ≤ 2 by norm_num)).1.1.1 : ℝ) = 0 from congrArg _ (straight_length _ _ _)] at this
  norm_num at this

/-- The mapping-space clause at `1 ≤ 2`: `Sing` of the point `1 → 2` of `ℤ≥0` maps by a weak
equivalence to `Sing` of the (contractible, not trivial) hom-space `(1, id) → (2, id)`. -/
theorem isWeakEquivalence_unit_map_one_two :
    SSet.IsWeakEquivalence ((EnrichedFunctor.transport TopCat.toSSet unitTop).map
      (⟨1⟩ : NatPoset.Simplicial) ⟨2⟩) :=
  isWeakEquivalence_unit_map _ _

/-- Degenerate: the mapping-space clause at `2 > 1`, where both hom-spaces are empty. -/
theorem isWeakEquivalence_unit_map_two_one :
    SSet.IsWeakEquivalence ((EnrichedFunctor.transport TopCat.toSSet unitTop).map
      (⟨2⟩ : NatPoset.Simplicial) ⟨1⟩) :=
  isWeakEquivalence_unit_map _ _

/-- By the Dwyer–Kan equivalence, the object `(1, -id)` of the model (`ℝ¹` framed by the
reflection) is, in `π₀`, isomorphic to the image of some `n ∈ ℤ≥0`. -/
theorem essImage_reflection :
    (EnrichedFunctor.transport TopCat.toSSet unitTop).homotopyCategoryMap.essImage
      (toHo ⟨1, ContinuousLinearEquiv.neg ℝ⟩) :=
  isDwyerKanEquivalence_unit.essSurj.mem_essImage _

/-- By the Dwyer–Kan equivalence, the map of mapping spaces at `1 ≤ 3` is a weak equivalence. -/
theorem isWeakEquivalence_one_three :
    SSet.IsWeakEquivalence ((EnrichedFunctor.transport TopCat.toSSet unitTop).map
      (⟨1⟩ : NatPoset.Simplicial) ⟨3⟩) :=
  isDwyerKanEquivalence_unit.isWeakEquivalence _ _

/-- The lift along the model of the strict vari-framing of `ε` itself: its lifted functor is
`ℤ≥0 → Framed`. -/
theorem liftOfStrict_framing_functor :
    (liftOfStrict EuclideanStrictFraming.framing).functor =
      EnrichedFunctor.transport TopCat.toSSet unitTop := rfl

/-- The lifted functor of the strict vari-framing of `ε` is a Dwyer–Kan equivalence onto the
model: a lift of a framed `T` along the model, not an arbitrary functor to it. -/
theorem isDwyerKanEquivalence_liftOfStrict_framing :
    (liftOfStrict EuclideanStrictFraming.framing).functor.IsDwyerKanEquivalence := by
  rw [liftOfStrict_framing_functor]
  exact isDwyerKanEquivalence_unit

/-- Example and non-example side by side: `ε : ℤ≥0 → Vectinj` lifts along the model, the identity
functor of `Vectinj` does not (monodromy `-1`). A lift along the model is
not automatic for every tangent functor. -/
theorem nonempty_lift_euclidean_isEmpty_lift_id :
    Nonempty (TangentialStructure.Lift tangential NatPoset.euclidean) ∧
      IsEmpty (TangentialStructure.Lift tangential
        (EnrichedFunctor.id SSet.{0} VectInj.Simplicial)) :=
  ⟨⟨liftOfStrict EuclideanStrictFraming.framing⟩, isEmpty_lift_id⟩

/-- The core of the non-example at a named path: the straight morphism (length `0`) at the
identity of `ℝ¹` (framed by the identity) does not end at an `e` with `b ∘ e = -b` for the
injection `b = 2 • id`; indeed no morphism of the model does. -/
theorem not_comp_endpoint_eq_neg_two :
    ¬ ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).comp
        (endpoint (straight (unitTop.obj ⟨1⟩) (unitTop.obj ⟨1⟩) le_rfl)).1 =
      -((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) := fun h =>
  false_of_comp_endpoint_eq_neg _ (b := (2 : ℝ) • ContinuousLinearMap.id ℝ _)
    (fun x y hxy => smul_right_injective _ (two_ne_zero (α := ℝ))
      (show (2 : ℝ) • x = (2 : ℝ) • y from hxy)) le_rfl h

/-- The free category on one loop with `loop ↦ 2 • id` on `ℝ¹` has no strict vari-framing:
naturality of `φ : ε_T ≅ T` at the loop (a vertex of the hom) forces `φ = 2 • φ` for the injective
component `φ` (the dimension bundle sends the loop to the identity). -/
theorem isEmpty_strictVariFraming_scale :
    IsEmpty (Stratified.StrictVariFraming OneLoopModel.scale) := by
  refine ⟨fun φ => ?_⟩
  let X : TransportEnrichment TopCat.toSSet.{0} OneLoopModel.OneLoop := OneLoopModel.OneLoop.mk
  let T := OneLoopModel.scale
  let z : stdSimplex ℝ (Fin 1) := default
  let w : (X ⟶[SSet.{0}] X).obj (op ⦋0⦌) :=
    (TopCat.toSSetObjEquiv (TopCat.of ℕ) (op ⦋0⦌)).symm (ContinuousMap.const _ (1 : ℕ))
  let b := TopCat.toSSetObjEquiv _ (op ⦋0⦌) ((φ.hom.app X).app _ PUnit.unit) z
  have h := congrArg (fun (g : 𝟙_ SSet.{0} ⊗ (X ⟶[SSet.{0}] X) ⟶
      ((Stratified.dimensionBundle T).obj X ⟶[SSet.{0}] T.obj X)) =>
      (TopCat.toSSetObjEquiv _ (op ⦋0⦌) (g.app (op ⦋0⦌) (PUnit.unit, w)) z).1)
    (φ.hom.naturality X X)
  have hL := toSSetObjEquiv_tensorHom_eComp ((Stratified.dimensionBundle T).map X X)
    (φ.hom.app X) (op ⦋0⦌) (w, PUnit.unit) z
  have hR := toSSetObjEquiv_tensorHom_eComp (φ.hom.app X) (T.map X X) (op ⦋0⦌) (PUnit.unit, w) z
  have he : (TopCat.toSSetObjEquiv _ (op ⦋0⦌)
      (((Stratified.dimensionBundle T).map X X).app _ w) z).1 = ContinuousLinearMap.id ℝ _ := by
    ext v j
    exact dif_pos j.2
  have hs : (TopCat.toSSetObjEquiv _ (op ⦋0⦌) ((T.map X X).app _ w) z).1 =
      (2 : ℝ) ^ 1 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := rfl
  have key : b.1.comp (TopCat.toSSetObjEquiv _ (op ⦋0⦌)
      (((Stratified.dimensionBundle T).map X X).app _ w) z).1 =
      (TopCat.toSSetObjEquiv _ (op ⦋0⦌) ((T.map X X).app _ w) z).1.comp b.1 :=
    hL.symm.trans (h.trans hR)
  rw [he, hs] at key
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have e : b.1 v = (2 : ℝ) • b.1 v := by
    have := congrArg (fun f => f v) key
    rw [pow_one] at this
    exact this
  have hb : b.1 v = b.1 0 := by
    rw [map_zero]
    have : (1 : ℝ) • b.1 v = (2 : ℝ) • b.1 v := by rw [one_smul]; exact e
    have h2 : ((2 : ℝ) - 1) • b.1 v = 0 := by rw [sub_smul, ← this, sub_self]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  exact ((PiLp.single_eq_zero_iff 2 (0 : Fin 1)).not.mpr one_ne_zero) (b.2 hb)

/-- The free category on one loop with
`loop ↦ 2 • id` lifts along the Moore-path model (`2` lies in the identity component of `GL₁`),
yet has no strict vari-framing: lifts along the model are strictly wider than strict framings. -/
theorem nonempty_lift_scale_isEmpty_strict :
    Nonempty (TangentialStructure.Lift tangential OneLoopModel.scale) ∧
      IsEmpty (Stratified.StrictVariFraming OneLoopModel.scale) :=
  ⟨⟨OneLoopModel.scaleLift⟩, isEmpty_strictVariFraming_scale⟩

/-- The lift of the one-loop `scale` sends the loop to a path ending at `2 • id` (a value: `e₀ ↦
2 e₀`), while `liftOfStrict` can give no lift of it. -/
theorem scaleLift_loop_endpoint :
    (endpoint OneLoopModel.loopPath).1 (EuclideanSpace.single (0 : Fin 1) 1) (0 : Fin 1) = 2 := by
  rw [show (endpoint OneLoopModel.loopPath).1 (EuclideanSpace.single (0 : Fin 1) 1) =
    ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
      (EuclideanSpace.single (0 : Fin 1) 1) from
    congrArg (fun f => f (EuclideanSpace.single (0 : Fin 1) 1)) OneLoopModel.endpoint_loopPath]
  simp

/-- The lifted functor of the strict vari-framing of `ε` sends `2 ∈ ℤ≥0` to `ℝ²` with the identity
frame, not to a point of dimension `0`. -/
theorem liftOfStrict_framing_obj_two :
    ((liftOfStrict EuclideanStrictFraming.framing).functor.obj (⟨2⟩ : NatPoset.Simplicial) :
      Framed).dim = 2 := rfl

/-- In `[2]` the hom-space `1 → 2` is a point and `2 → 1` is empty: the order of `ℤ≥0`, not its
reverse. -/
theorem atMost_two_homs :
    Nonempty ((⟨⟨1⟩, by norm_num⟩ : NatPoset.AtMost 2) ⟶[TopCat.{0}] ⟨⟨2⟩, le_rfl⟩) ∧
      IsEmpty ((⟨⟨2⟩, le_rfl⟩ : NatPoset.AtMost 2) ⟶[TopCat.{0}] ⟨⟨1⟩, by norm_num⟩) :=
  ⟨⟨(⟨(), by norm_num⟩ : {_u : Unit // 1 ≤ 2})⟩, ⟨fun h => absurd h.2 (by norm_num)⟩⟩

/-- `[2] → AtMost 2` sends `1 ≤ 2` to a morphism ending at the inclusion `ℝ¹ ↪ ℝ²`,
`e₀ · 5 ↦ (5, 0)`. -/
theorem unitAtMostTop_map_endpoint :
    (endpoint (((unitAtMostTop 2).map (⟨⟨1⟩, by norm_num⟩ : NatPoset.AtMost 2)
        ⟨⟨2⟩, le_rfl⟩).hom ⟨(), by norm_num⟩)).1
        (EuclideanSpace.single (0 : Fin 1) 5) (0 : Fin 2) = 5 ∧
      (endpoint (((unitAtMostTop 2).map (⟨⟨1⟩, by norm_num⟩ : NatPoset.AtMost 2)
        ⟨⟨2⟩, le_rfl⟩).hom ⟨(), by norm_num⟩)).1
        (EuclideanSpace.single (0 : Fin 1) 5) (1 : Fin 2) = 0 := by
  change (NatPoset.inclusion (by norm_num : 1 ≤ 2)).1 (EuclideanSpace.single 0 5) 0 = 5 ∧
    (NatPoset.inclusion (by norm_num : 1 ≤ 2)).1 (EuclideanSpace.single 0 5) 1 = 0
  simp [NatPoset.inclusion_apply]

/-- The `[2]` form of the Dwyer–Kan equivalence, used: the object `(2, -id)` of the model of `[2]`
(`ℝ²` framed by the point reflection) is, in `π₀`, isomorphic to an image of `[2]`. -/
theorem essImage_reflection_atMost :
    (EnrichedFunctor.transport TopCat.toSSet (unitAtMostTop 2)).homotopyCategoryMap.essImage
      (toHoAtMost reflTwo) :=
  (isDwyerKanEquivalence_unitAtMost 2).essSurj.mem_essImage _

/-- The `[2]` form of the mapping-space clause at `1 ≤ 2`. -/
theorem isWeakEquivalence_unitAtMost_one_two :
    SSet.IsWeakEquivalence ((EnrichedFunctor.transport TopCat.toSSet (unitAtMostTop 2)).map
      (⟨⟨1⟩, by norm_num⟩ : NatPoset.AtMost 2) ⟨⟨2⟩, le_rfl⟩) :=
  (isDwyerKanEquivalence_unitAtMost 2).isWeakEquivalence _ _

/-- The image `(2, id)` of `2 ∈ [2]` in the model of `[2]`. -/
noncomputable def unitTwo : AtMost 2 := (unitAtMostTop 2).obj ⟨⟨2⟩, le_rfl⟩

/-- In `π₀` of the model of `[2]`, the classes of the straight morphisms `(2, id) → (2, -id)` and
back compose to the identity. -/
theorem clsAtMost_straight_straight :
    clsAtMost unitTwo reflTwo (straight unitTwo.1 reflTwo.1 le_rfl) ≫
      clsAtMost reflTwo unitTwo (straight reflTwo.1 unitTwo.1 le_rfl) = 𝟙 _ :=
  (clsAtMost_comp _ _ _ _ _).trans
    ((congrArg _ (compFun_straight_straight (a := unitTwo.1) (b := reflTwo.1) rfl)).trans
      (clsAtMost_id _).symm)

/-- The isomorphism `(2, id) ≅ (2, -id)` of `π₀` given by `isoUnitAtMost` is the class of a
morphism ending at the reflection `-id` of `ℝ²`: it sends `e₀ · 5` to `-5 e₀`. -/
theorem isoUnitAtMost_reflection :
    (isoUnitAtMost reflTwo).hom =
        clsAtMost unitTwo reflTwo (straight unitTwo.1 reflTwo.1 le_rfl) ∧
      (endpoint (straight unitTwo.1 reflTwo.1 le_rfl)).1
        (EuclideanSpace.single (0 : Fin 2) 5) (0 : Fin 2) = -5 := by
  refine ⟨rfl, ?_⟩
  change (ContinuousLinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (pad 2 2 (EuclideanSpace.single (0 : Fin 2) 5)) (0 : Fin 2) = -5
  rw [pad_self]
  simp

/-- The lift along the model of `[2]` of the strict vari-framing of display (2) itself: its lifted
functor is a Dwyer–Kan equivalence (it is `[2] → AtMost 2`). -/
theorem isDwyerKanEquivalence_liftOfStrictAtMost_bounded :
    (liftOfStrictAtMost (EuclideanStrictFraming.boundedFraming 2) 2
      (EuclideanStrictFraming.bounded_obj_dim_le 2)).functor.IsDwyerKanEquivalence :=
  isDwyerKanEquivalence_unitAtMost 2

/-- The lift along the model of `[2]` sends the top object `2 ∈ [2]` to `ℝ²`, within the bound. -/
theorem liftOfStrictAtMost_bounded_obj_two :
    ((liftOfStrictAtMost (EuclideanStrictFraming.boundedFraming 2) 2
      (EuclideanStrictFraming.bounded_obj_dim_le 2)).functor.obj
        (⟨⟨2⟩, le_rfl⟩ : EuclideanStrictFraming.Bounded 2) : AtMost 2).1.dim = 2 := rfl

end VectInj.Framed.DwyerKanSanity
