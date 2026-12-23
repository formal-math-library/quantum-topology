import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.TopLabels
import Canon.PrTensor.Presentation.Proofs.Model4.Cut.FusionCode
import Canon.PrTensor.Presentation.Proofs.Model4.Cut.FusionPlanes
import Canon.PrTensor.Presentation.Proofs.Model4.Cut.SubCells

/-!
# The cut of the cells of `BrFus`

In the diagram of strings of Morita grids the cells of `BrTens` lie among the fusion strings
exactly when they are cells of `BrFus`, so cell data of `BrTens` restrict to `BrFus`.

## Main results

* `BraidedDualizability.BrTensModel.isFusion_onePlane_iff`, `isFusion_bimodPlane_iff`,
  `isCompact_centeredPlaneHom_iff`.
* `BraidedDualizability.BrTensModel.isCutBy_topLabels`: the cut matches `BrFus`.
-/

universe u

open CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.BrTensModel

open Canon TensModel Canon.Bridge.PrTensorCells Cut PrTensor.SubBrTens.IsBrFus

attribute [local instance] Cardinal.fact_isRegular_aleph0 Collage.monoidal
  Collage.monoidalPreadditive Collage.monoidalLinear

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}

/-- The code of an object of `BrFus` is fusion. -/
theorem isFusion_brCode (hA : IsObj A) :
    IsFusion k (TensorCat.code (tens A.toTensCat)).Obj :=
  (isFusion_code_iff (tens A.toTensCat)).2 ((Closure.isObj_iff A).1 hA)

/-- The code of a central algebra is multifusion exactly when it is a 1-morphism of `BrFus`. -/
theorem isMultifusion_code_algebra_iff (C : PrTensor.CentralAlg A B) :
    IsMultifusion k (TensorCat.code (tens C.toTensCat)).Obj ↔ IsOne C :=
  (isMultifusion_code_iff (tens C.toTensCat)).trans (Closure.isOne_iff C).symm

/-- The code of a centered bimodule category is finite semisimple exactly when it is a 2-morphism
of `BrFus`. -/
theorem isFinSemisimple_code_bimod_iff (M : PrTensor.CenteredBimod C D) :
    IsFinSemisimple k (TensorCatBimodule.code (bimod M.toBimodCatB)).Obj ↔ IsTwo M :=
  (isFinSemisimple_code_iff _ (bimod M.toBimodCatB)).trans
    ⟨fun h ↦ Closure.isFiniteSemisimple_of_ind h,
      fun h ↦ Closure.exists_isIndFiniteSemisimple h⟩

/-- The plane of a central algebra between objects of `BrFus` is fusion exactly when it is a
1-morphism of `BrFus`. -/
theorem isFusion_onePlane_iff (hA : IsObj A) (hB : IsObj B) :
    (onePlane C).IsFusion ↔ IsOne C := by
  rw [← isMultifusion_code_algebra_iff]
  refine ((centralCollage C).isFusion_toPlane_iff (isFusion_brCode hA)
    (isFusion_brCode hB)).trans ⟨fun h ↦ (multifusionAt_point_iff _ 0).1 (h.2 0), fun h ↦
      ⟨fun _ _ _ ↦ h.isFinSemisimple, fun p ↦ (multifusionAt_point_iff _ p).2 h⟩⟩

/-- The plane of a centered bimodule category between 1-morphisms of `BrFus` is fusion exactly
when it is a 2-morphism of `BrFus`. -/
theorem isFusion_bimodPlane_iff (hA : IsObj A) (hB : IsObj B) (hC : IsOne C) (hD : IsOne D)
    (M : PrTensor.CenteredBimod C D) : (bimodPlane M).IsFusion ↔ IsTwo M := by
  rw [← isFinSemisimple_code_bimod_iff]
  have hC' : MultifusionAt (Collage.point (TensorCat.code (tens C.toTensCat))) 0 :=
    (multifusionAt_point_iff _ 0).2 ((isMultifusion_code_algebra_iff C).2 hC)
  have hD' : MultifusionAt (Collage.point (TensorCat.code (tens D.toTensCat))) 0 :=
    (multifusionAt_point_iff _ 0).2 ((isMultifusion_code_algebra_iff D).2 hD)
  refine ((centeredCollage M).isFusion_toPlane_iff (isFusion_brCode hA)
    (isFusion_brCode hB)).trans ⟨fun h ↦ h.1 0 1 (Fin.zero_le _), fun h ↦ ⟨?_, ?_⟩⟩
  · intro p q g
    fin_cases p <;> fin_cases q <;> (try exact absurd g (by decide))
    exacts [hC'.isFinSemisimple, h, hD'.isFinSemisimple]
  · intro p
    fin_cases p
    exacts [hC', hD']

/-- The morphism of planes of a centered functor preserves compact objects exactly when the
functor is a 3-morphism of `BrFus`. -/
theorem isCompact_centeredPlaneHom_iff {M N : PrTensor.CenteredBimod C D} (f : M ⟶ N) :
    ((centeredPlaneHomFunctor M N).obj f).IsCompact ↔ IsThree f := by
  have e : IsCompactPreserving
      ((TensorCatBimodule.codeEquivalence (bimod M.toBimodCatB)).functor ⋙
        f.toHom.toBimoduleFunctor.toFunctor ⋙
          (TensorCatBimodule.codeEquivalence (bimod N.toBimodCatB)).inverse) ↔ IsThree f := by
    refine ⟨fun h X hX ↦ ?_, fun h X hX ↦
      isCompactPreserving_of_isEquivalence
        (TensorCatBimodule.codeEquivalence (bimod N.toBimodCatB)).inverse _
        (h _ (isCompactPreserving_of_isEquivalence
          (TensorCatBimodule.codeEquivalence (bimod M.toBimodCatB)).functor X hX))⟩
    let EM := TensorCatBimodule.codeEquivalence (bimod M.toBimodCatB)
    let EN := TensorCatBimodule.codeEquivalence (bimod N.toBimodCatB)
    have h₁ := isCompactPreserving_of_isEquivalence EN.functor _
      (h _ (isCompactPreserving_of_isEquivalence EM.inverse X hX))
    have : IsCardinalPresentable ((EN.inverse ⋙ EN.functor).obj
        (f.toHom.toBimoduleFunctor.toFunctor.1 ((EM.inverse ⋙ EM.functor).obj X)))
        Cardinal.aleph0.{u} := h₁
    exact isCardinalPresentable_of_iso
      (EN.counitIso.app _ ≪≫ f.toHom.toBimoduleFunctor.toFunctor.mapIso (EM.counitIso.app X))
      Cardinal.aleph0.{u}
  refine ⟨fun h ↦ e.1 (h 0 1 (Fin.zero_le 1) 0 1 (Fin.zero_le 1)), fun h i j hij p q g ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide))
  · exact fun _ hX ↦ hX
  · fin_cases p <;> fin_cases q <;> (try exact absurd g (by decide))
    exacts [fun _ hX ↦ hX, e.2 h, fun _ hX ↦ hX]
  · exact fun _ hX ↦ hX

/-- The fusion strings of Morita grids are local in both directions. -/
theorem isGridLocal_fusion [CharZero k] :
    (GridCondition.fusionProperty (moritaGridCondition k)).IsGridLocal :=
  GridCondition.isGridLocal_fusionProperty fun h ↦ h.1

/-- A cell of `BrTens` between cells of `BrFus` lies among the fusion strings exactly when it is a
cell of `BrFus`. -/
theorem isCutBy_topLabels {S : PrTensor.SubBrTens k} (hS : S.IsBrFus) :
    (topLabels k).IsCutBy S (GridCondition.fusionProperty (moritaGridCondition k)) := by
  obtain ⟨_, hobj, hone, htwo, hthree⟩ := hS
  have grid : ∀ {P Q : Type} [Preorder P] [Preorder Q] (U : Plane k P Q) (hU : U.IsMorita),
      GridCondition.IsFusionString
          (GridCondition.constString (R := Fin 1) (moritaGridCondition.ofPlane U hU)) ↔
        U.IsFusion := fun U hU ↦
    (GridCondition.isFusionString_constString_iff _).trans (GridData.isFusion_ofPlane_iff hU)
  refine ⟨fun X ↦ ?_, fun {X Y} C ↦ ?_, fun {X Y C D} M ↦ ?_, fun {X Y C D M N} F ↦ ?_⟩
  · exact ((grid _ _).trans (isFusion_objPlane_iff X.1 (Fin 1))).trans (hobj X.1).symm
  · exact ((grid _ _).trans (isFusion_onePlane_iff ((hobj _).1 X.2) ((hobj _).1 Y.2))).trans
      (hone C.1).symm
  · exact ((grid _ _).trans (isFusion_bimodPlane_iff ((hobj _).1 X.2) ((hobj _).1 Y.2)
      ((hone _).1 C.2) ((hone _).1 D.2) M.1)).trans (htwo M.1).symm
  · have hM := (isFusion_bimodPlane_iff ((hobj _).1 X.2) ((hobj _).1 Y.2) ((hone _).1 C.2)
      ((hone _).1 D.2) M.1).2 ((htwo _).1 M.2)
    have hN := (isFusion_bimodPlane_iff ((hobj _).1 X.2) ((hobj _).1 Y.2) ((hone _).1 C.2)
      ((hone _).1 D.2) N.1).2 ((htwo _).1 N.2)
    refine ((GridCondition.isFusionString_homString_iff _).trans ?_).trans (hthree F.1).symm
    refine ⟨fun h ↦ (isCompact_centeredPlaneHom_iff F.1).1 ((GridHom.isCompact_ofPlaneHom_iff
      (isMorita_bimodPlane _) (isMorita_bimodPlane _) hM hN _).1 h.2.2), fun h ↦ ⟨?_, ?_, ?_⟩⟩
    · exact (GridData.isFusion_ofPlane_iff (isMorita_bimodPlane _)).2 hM
    · exact (GridData.isFusion_ofPlane_iff (isMorita_bimodPlane _)).2 hN
    · exact (GridHom.isCompact_ofPlaneHom_iff (isMorita_bimodPlane _) (isMorita_bimodPlane _)
        hM hN _).2 ((isCompact_centeredPlaneHom_iff F.1).2 h)

end BraidedDualizability.BrTensModel
