import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PairExtension
import Canon.TangleGeneral.Values.Proofs.Adjoin.Cells
import Canon.TangleGeneral.Values.Proofs.Bridge.Extension
import Canon.TangleGeneral.Values.Proofs.Bridge.ShapeSummand
import Canon.TangleGeneral.Values.Proofs.ClassTransfer.Bridge
import Canon.TangleGeneral.Values.Proofs.Seam.BaseChange
import Canon.TangleGeneral.Values.Proofs.Seam.BaseChange.PairShapes
import Canon.TangleGeneral.Values.Proofs.Seam.Completion

/-!
# Old data with a unit extend uniquely in a plane

Maps out of the old data of a cancelling pair with the long box, over old data with a unit, extend
uniquely to the whole configuration.  For a labelled target this is known.  It passes to shapes
along restriction at one label, to a complete plane along the inclusion as a summand of the model
of its adjoined object, and to a plane along a seam into a complete one.

## Main results

* `TangleGeneral.Values.extendsOver_pair_atLabels`: shapes in the value of a labelled target at
  one label.
* `TangleGeneral.Values.extendsOver_pair_of_complete`: complete planes.
* `TangleGeneral.Values.IsSeam.extendsOver_pair`: planes with a seam into a complete one.
* `TangleGeneral.Values.extendsOver_pair`: every plane.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.Local (pairIndex pairOld pairLong pairRegion pairOld_le_long pairLong_le)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- **Shapes in the value at one label.**  Over unit data, maps out of the shape of the old data
with the long box extend uniquely to that of the configuration. -/
theorem extendsOver_pair_atLabels {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C) :
    Local.ExtendsOver (atLabels 1 2 ⋙ CobordismLow.Local.model C)
      (Local.classesOver _ (shapeMap pairOld_le_long) (unitClasses (isPlane_atLabels_model hC)))
      (shapeMap pairLong_le) := by
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hM := CobordismLow.Local.isInjectivelyFibrant_model hT
  have hwe := fun s : Faces pairIndex ↦
    isWeakEquivalence_shapeRestrict hM (isWeakEquivalence_toUnit_model_zero hT) s
  refine extendsOver_of_weakEquivalence hM (isPlane_atLabels_model hC).fibrant
    (precomp_shapeRestrict pairLong_le _).symm (hwe _) (hwe _) ?_
  refine (CobordismLow.Local.extendsOver_pairLong hC).mono fun c hc ↦ ?_
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
  rw [Set.mem_preimage, SSet.mapπ₀_mk, Local.mk_mem_classesOver, ← NatTrans.comp_app_apply,
    ← precomp_shapeRestrict, NatTrans.comp_app_apply, mk_mem_unitClasses_iff] at hc
  exact CobordismLow.Local.mk_mem_classesOver.2
    ⟨_, rfl, (isUnitData_shapeRestrict_iff _ _ _).1 hc⟩

/-- The vertices of the configuration lie in the data with the long box. -/
theorem pairLong_mem_of_vertex {f : op pairIndex ⟶ op (zeroIndex 2)}
    (hf : labelledFace f ∈ pairRegion) : labelledFace f ∈ pairLong :=
  mem_pairLong_of_card_eq_one hf
    (Finset.card_eq_one.2 ⟨_, Finset.image_singleton _ (0 : Fin 1)⟩)

/-- An extension property holds when it holds whenever the components are inhabited. -/
theorem extendsOver_of_nonempty {J : Type} [SmallCategory J] {Z X X' : J ⥤ SSet.{0}} {α : X ⟶ X'}
    {T : Set (SSet.π₀ (mapSpace X Z))}
    (h : ∀ v : (mapSpace X Z) _⦋0⦌, SSet.π₀.mk v ∈ T → Local.ExtendsOver Z T α) :
    Local.ExtendsOver Z T α := by
  intro A B i _ u v e hv
  by_cases hB : Nonempty (B _⦋0⦌)
  · exact h _ (hv hB.some) i u v e hv
  · have : ∀ l, IsEmpty (B.obj l) := fun l ↦
      ⟨fun b ↦ hB ⟨B.map (SimplexCategory.const ⦋0⦌ l.unop 0).op b⟩⟩
    refine ⟨{ app := fun l ↦ ↾fun b ↦ ((this l).false b).elim
              naturality := fun l _ _ ↦
                ConcreteCategory.hom_ext _ _ fun b ↦ ((this l).false b).elim },
      SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ((this l).false (i.app l a)).elim,
      SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun b ↦ ((this l).false b).elim⟩

variable {Y : Local.Diagram 2}

/-- **Complete planes.**  Over unit data, maps out of the shape of the old data with the long box
extend uniquely to that of the configuration. -/
theorem extendsOver_pair_of_complete (hY : IsPlane Y) (hc : IsCompleteNFoldSegal Y) :
    Local.ExtendsOver Y (Local.classesOver Y (shapeMap pairOld_le_long) (unitClasses hY))
      (shapeMap pairLong_le) := by
  refine extendsOver_of_nonempty fun v _ ↦ ?_
  let f : op pairIndex ⟶ op (zeroIndex 2) := Quiver.Hom.op fun i ↦
    SimplexCategory.const ⦋0⦌ (pairIndex i) 0
  have hf : labelledFace f ∈ pairRegion := by
    have no : ∀ {b : Finset (Fin 3)}, b.card = 2 → ¬ b ⊆ (labelledFace f).1 1 := fun hb hsub ↦ by
      have := (Finset.card_le_card hsub).trans Finset.card_image_le
      simp at this
      omega
    exact ⟨⟨⟨fun e ↦ no (by decide) e.2.2, fun e ↦ no (by decide) e.2.2⟩,
      fun e ↦ no (by decide) e.2.2⟩, fun e ↦ no (by decide) e.2.2⟩
  let x : NUpleSimplicialSpace.Obj Y := faceValue v f
    (pairLong_mem_of_vertex hf)
  have hC := isSymmetricMonoidalComplete_adjoined hc x
  let η : Y ⟶ atLabels 1 2 ⋙ CobordismLow.Local.model (adjoined Y) := adjoinedModelMap Y
  refine (extendsOver_of_cartesian hY.fibrant (isPlane_atLabels_model hC).fibrant
    (mapSpace_precomp_postcomp _ η).symm (isWeakEquivalence_gap_shape (S := ownClasses Y)
      (fun _ _ g c ↦ mapπ₀_mem_ownClasses_iff g c) (isPlane_atLabels_model hC).fibrant hY.fibrant η
      (fun _ _ ↦ Canon.mapπ₀_mem_range _ _)
      (isWeakEquivalence_componentsLift_adjoinedModelMap hc x) pairLong_le fun _ hf ↦
        pairLong_mem_of_vertex hf)
    (extendsOver_pair_atLabels hC)).mono fun c hc ↦ ?_
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
  rw [Local.mk_mem_classesOver, mk_mem_unitClasses_iff] at hc
  rw [Set.mem_preimage, SSet.mapπ₀_mk, Local.mk_mem_classesOver, ← NatTrans.comp_app_apply,
    ← mapSpace_precomp_postcomp, NatTrans.comp_app_apply, mk_mem_unitClasses_iff]
  exact hc.postcomp η _

/-- **Planes with a seam into a complete one.**  Over unit data, maps out of the shape of the old
data with the long box extend uniquely to that of the configuration. -/
theorem IsSeam.extendsOver_pair {Z : Local.Diagram 2} {c : Y ⟶ Z} (hc : IsSeam c)
    (hY : IsPlane Y) (hZ : Canon.IsInjectivelyFibrant Z) (hZc : IsCompleteNFoldSegal Z) :
    Local.ExtendsOver Y (Local.classesOver Y (shapeMap pairOld_le_long) (unitClasses hY))
      (shapeMap pairLong_le) := by
  have hZp : IsPlane Z := ⟨hZ, hZc.1, hZc.2.2 1⟩
  refine (hc.extendsOver_shapeMap hY hZ hZc.1 pairLong_le (fun _ hG h ↦
    mem_pairLong_of_card_eq_one hG h)
      (extendsOver_pair_of_complete hZp hZc)).mono fun d hd ↦ ?_
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective d
  rw [Local.mk_mem_classesOver, mk_mem_unitClasses_iff] at hd
  rw [Set.mem_preimage, SSet.mapπ₀_mk, Local.mk_mem_classesOver, ← NatTrans.comp_app_apply,
    ← mapSpace_precomp_postcomp, NatTrans.comp_app_apply, mk_mem_unitClasses_iff]
  exact hd.postcomp c hZp

/-- **Old data with a unit extend uniquely.**  In every plane, over unit data, maps out of the
shape of the old data with the long box extend uniquely to that of the configuration. -/
theorem extendsOver_pair (hY : IsPlane Y) :
    Local.ExtendsOver Y (Local.classesOver Y (shapeMap pairOld_le_long) (unitClasses hY))
      (shapeMap pairLong_le) :=
  let ⟨_, _, hZ, hZc, hc, _⟩ := exists_seam hY
  hc.extendsOver_pair hY hZ hZc

end TangleGeneral.Values
