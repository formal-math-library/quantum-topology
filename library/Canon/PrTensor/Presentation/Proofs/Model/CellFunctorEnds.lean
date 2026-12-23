import Canon.PrTensor.Presentation.Proofs.Model.CellFunctor

/-!
# Strings of bimodule functors are trivial at both ends

Over either point of the edge the string of a bimodule functor is the degenerate string of the
tensor category there, and the morphism of strings of a transformation is an identity there and at
both vertices.

## Main results

* `BraidedDualizability.TensModel.TensorCatBimodule.moritaFunctor_fixesEnds`: transformations fix
  all ends.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

open Canon LevelCondition

variable {k : Type u} [Field k]

namespace TensorCatBimodule

variable {S T : Canon.TensorCat.{u, u, u + 1} k} {M N : Canon.TensorCatBimodule S T}

/-- The source of the diagram of a bimodule category. -/
theorem moritaLevel_pullback_source :
    (moritaLevel M).pullback (ColourMap.id 1) (SimplexCategory.δ 1).toOrderHom =
      moritaCondition.ofCollage (TensorCat.collage S) (TensorCat.isMoritaDiagram_collage S) :=
  Subtype.ext ((LevelData.pullback_id_ofCollage (collage M) _).trans
    (congrArg LevelData.ofCollage (collage_source M)))

/-- The target of the diagram of a bimodule category. -/
theorem moritaLevel_pullback_target :
    (moritaLevel M).pullback (ColourMap.id 1) (SimplexCategory.δ 0).toOrderHom =
      moritaCondition.ofCollage (TensorCat.collage T) (TensorCat.isMoritaDiagram_collage T) :=
  Subtype.ext ((LevelData.pullback_id_ofCollage (collage M) _).trans
    (congrArg LevelData.ofCollage (collage_target M)))

/-- The morphism of a bimodule functor is the identity over the source. -/
theorem heq_pullback_source (F : BimHom k S.carrier T.carrier M.carrier N.carrier) :
    HEq ((LevelHom.ofCollageHom ((collageMap M N).obj F)).pullback (ColourMap.id 1)
        (SimplexCategory.δ 1).toOrderHom)
      (LevelHom.id (LevelData.ofCollage (TensorCat.collage S))) :=
  (LevelHom.pullback_ofCollageHom _ _).trans
    ((LevelHom.heq_ofCollageHom (collage_source M) (collage_source N)
      (collageMap_source M N F)).trans
      (heq_of_eq (LevelHom.ofCollageHom_id _)))

/-- The morphism of a bimodule functor is the identity over the target. -/
theorem heq_pullback_target (F : BimHom k S.carrier T.carrier M.carrier N.carrier) :
    HEq ((LevelHom.ofCollageHom ((collageMap M N).obj F)).pullback (ColourMap.id 1)
        (SimplexCategory.δ 0).toOrderHom)
      (LevelHom.id (LevelData.ofCollage (TensorCat.collage T))) :=
  (LevelHom.pullback_ofCollageHom _ _).trans
    ((LevelHom.heq_ofCollageHom (collage_target M) (collage_target N)
      (collageMap_target M N F)).trans
      (heq_of_eq (LevelHom.ofCollageHom_id _)))

variable (M N)

/-- The string of a bimodule functor over the source of the edge is degenerate. -/
theorem moritaFunctor_left (F : BimHom k S.carrier T.carrier M.carrier N.carrier) :
    ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 1).obj ((moritaFunctor M N).obj F) =
      ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj (TensorCat.moritaObj S) :=
  (restrictStrings_homString (C := moritaCondition k) (L := (moritaLevel M))
    (L' := (moritaLevel N)) (LevelHom.ofCollageHom ((collageMap M N).obj F)) (ColourMap.id 1)
    (SimplexCategory.δ 1).toOrderHom).trans ((homString_congr moritaLevel_pullback_source
      moritaLevel_pullback_source (heq_pullback_source F)).trans
        ((homString_id _).trans (restrB_constString _ (SimplexCategory.σ 0)).symm))

/-- The string of a bimodule functor over the target of the edge is degenerate. -/
theorem moritaFunctor_right (F : BimHom k S.carrier T.carrier M.carrier N.carrier) :
    ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 1).obj ((moritaFunctor M N).obj F) =
      ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj (TensorCat.moritaObj T) :=
  (restrictStrings_homString (C := moritaCondition k) (L := (moritaLevel M))
    (L' := (moritaLevel N)) (LevelHom.ofCollageHom ((collageMap M N).obj F)) (ColourMap.id 1)
    (SimplexCategory.δ 0).toOrderHom).trans ((homString_congr moritaLevel_pullback_target
      moritaLevel_pullback_target (heq_pullback_target F)).trans
        ((homString_id _).trans (restrB_constString _ (SimplexCategory.σ 0)).symm))

/-- The icon of a transformation has identity components over the two points of the edge. -/
theorem cellApp_collageMap {F G : BimHom k S.carrier T.carrier M.carrier N.carrier}
    (η : F ⟶ G) (U : Fin 1 → Bool) (i : Fin ((⦋1⦌ : SimplexCategory).len + 1)) (h : i ≤ i)
    (X : ((LevelData.ofCollage (collage M)).collage U).Cell i i h) :
    HEq (LevelHom.Icon.cellApp (LevelHom.ofCollageHomFunctor.map ((collageMap M N).map η)) U h X)
      (𝟙 ((((LevelHom.ofCollageHom ((collageMap M N).obj F)).hom U).app i i h).obj X)) := by
  revert X
  change ∀ X, HEq (((UnitVect.colourIcon ((collageMap M N).map η) (U 0)).app i i h).app X)
    (𝟙 (((UnitVect.colourHom ((collageMap M N).obj F) (U 0)).app i i h).obj X))
  cases U 0
  · exact fun X ↦ HEq.rfl
  · intro X
    fin_cases i <;> exact HEq.rfl

/-- The icon of a transformation fixes all ends. -/
theorem moritaFunctor_fixesEnds
    {F G : BimHom k S.carrier T.carrier M.carrier N.carrier} (η : F ⟶ G) :
    BrTensModel.Universe.TensorMoritaDiagram.FixesEnds (P := moritaStrings k)
      ((moritaFunctor M N).map η) := by
  intro i
  fin_cases i <;> refine ⟨?_, ?_⟩
  · refine heq_stringIncl_map (C := moritaCondition k) _
      ((moritaFunctor_right M N F).trans (moritaFunctor_right M N G).symm) ?_
    intro β γ h U a b hab X
    fin_cases β <;> fin_cases γ <;> (try exact absurd h (by decide))
    · exact HEq.rfl
    · fin_cases a; fin_cases b
      exact cellApp_collageMap M N η U _ _ X
    · exact HEq.rfl
  · refine heq_stringIncl_map (C := moritaCondition k) _
      ((moritaFunctor_target M N F).trans (moritaFunctor_target M N G).symm) ?_
    intro β γ h U a b hab X
    fin_cases β; fin_cases γ
    exact HEq.rfl
  · refine heq_stringIncl_map (C := moritaCondition k) _
      ((moritaFunctor_left M N F).trans (moritaFunctor_left M N G).symm) ?_
    intro β γ h U a b hab X
    fin_cases β <;> fin_cases γ <;> (try exact absurd h (by decide))
    · exact HEq.rfl
    · fin_cases a; fin_cases b
      exact cellApp_collageMap M N η U _ _ X
    · exact HEq.rfl
  · refine heq_stringIncl_map (C := moritaCondition k) _
      ((moritaFunctor_source M N F).trans (moritaFunctor_source M N G).symm) ?_
    intro β γ h U a b hab X
    fin_cases β; fin_cases γ
    exact HEq.rfl

end TensorCatBimodule

end BraidedDualizability.TensModel

end
