import Canon.PrTensor.Presentation.Proofs.Model.CellFunctorEnds
import Canon.PrTensor.Presentation.Proofs.Model.CollageComposition
import Canon.PrTensor.Presentation.Proofs.Model.ShortStrings

/-!
# Composites of cocontinuous bimodule functors as strings

Two composable cocontinuous bimodule functors give a string of length two whose faces are their
strings and that of their composite, and which is degenerate at the two tensor categories.
Horizontal composites of transformations are morphisms of these strings.

## Main definitions

* `BraidedDualizability.TensModel.TensorCatBimodule.moritaComp`: the string of a composite.

## Main results

* `BraidedDualizability.TensModel.TensorCatBimodule.moritaComp_faces`: its faces.
* `BraidedDualizability.TensModel.TensorCatBimodule.exists_moritaWhisker`: horizontal composition.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite
open Canon

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

open LevelCondition

variable {k : Type u} [Field k]

namespace TensorCatBimodule

variable {S T : Canon.TensorCat.{u, u, u + 1} k}
  (M N R : Canon.TensorCatBimodule S T)

/-- The triangle of composition of two bimodule functors. -/
def moritaComp (F : BimHom k S.carrier T.carrier M.carrier N.carrier)
    (G : BimHom k S.carrier T.carrier N.carrier R.carrier) :
    (moritaStrings k).cat 1 1 2 :=
  triangleString (C := moritaCondition k) (L₀ := moritaLevel M) (L₁ := moritaLevel N)
    (L₂ := moritaLevel R) (LevelHom.ofCollageHomComp (collageMapComp M N R F G))

variable {M N R}

/-- The comparison of composites has identity cells at both ends. -/
theorem heq_cellApp_moritaComp_self
    (F : BimHom k S.carrier T.carrier M.carrier N.carrier)
    (G : BimHom k S.carrier T.carrier N.carrier R.carrier) (i : Fin (1 + 1))
    (U : Fin 1 → Bool) (X : ((moritaLevel M).1.collage U).Cell i i le_rfl) :
    HEq (LevelHom.Icon.cellApp (LevelHom.ofCollageHomComp (collageMapComp M N R F G)).hom U
        (le_refl i) X)
      (𝟙 (((((LevelHom.ofCollageHom ((collageMap M N).obj F)).comp
        (LevelHom.ofCollageHom ((collageMap N R).obj G))).hom U).app i i le_rfl).obj X)) := by
  refine LevelHom.heq_cellApp_ofCollageHomComp (collageMapComp M N R F G) (le_refl i) (fun Y ↦ ?_)
    U X
  fin_cases i
  · exact heq_of_eq (congrArg (fun η ↦ η.app Y) (collageMapComp_source F G))
  · exact heq_of_eq (congrArg (fun η ↦ η.app Y) (collageMapComp_target F G))

variable (M N R)

/-- At the source the triangle of composition is degenerate. -/
theorem moritaComp_source (F : BimHom k S.carrier T.carrier M.carrier N.carrier)
    (G : BimHom k S.carrier T.carrier N.carrier R.carrier) :
    ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 2).obj (moritaComp M N R F G) =
      ((moritaStrings k).restrB 1 0 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).obj
        (TensorCat.moritaObj S) :=
  (restrA_obj (C := moritaCondition k) (a := 1) (a' := 0) (b := 2) _ _).trans
    ((restrictStrings_triangleString_eq_constString (C := moritaCondition k) (L₀ := moritaLevel M)
      (L₁ := moritaLevel N) (L₂ := moritaLevel R) (ColourMap.id 1)
      (SimplexCategory.δ 1).toOrderHom (moritaLevel_pullback_source (M := M))
      (moritaLevel_pullback_source (M := N)) (moritaLevel_pullback_source (M := R))
      (heq_pullback_source F) (heq_pullback_source G) (heq_pullback_source (F.comp G))
      (LevelHom.ofCollageHomComp (collageMapComp M N R F G)) fun U i j h X ↦ by
        obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        obtain rfl : j = 0 := Fin.fin_one_eq_zero j
        exact heq_cellApp_moritaComp_self F G _ _ X).trans
      (restrB_constString (C := moritaCondition k) (a := 0) (b := 0) (b' := 2) _ _).symm)

/-- At the target the triangle of composition is degenerate. -/
theorem moritaComp_target (F : BimHom k S.carrier T.carrier M.carrier N.carrier)
    (G : BimHom k S.carrier T.carrier N.carrier R.carrier) :
    ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 2).obj (moritaComp M N R F G) =
      ((moritaStrings k).restrB 1 0 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).obj
        (TensorCat.moritaObj T) :=
  (restrA_obj (C := moritaCondition k) (a := 1) (a' := 0) (b := 2) _ _).trans
    ((restrictStrings_triangleString_eq_constString (C := moritaCondition k) (L₀ := moritaLevel M)
      (L₁ := moritaLevel N) (L₂ := moritaLevel R) (ColourMap.id 1)
      (SimplexCategory.δ 0).toOrderHom (moritaLevel_pullback_target (M := M))
      (moritaLevel_pullback_target (M := N)) (moritaLevel_pullback_target (M := R))
      (heq_pullback_target F) (heq_pullback_target G) (heq_pullback_target (F.comp G))
      (LevelHom.ofCollageHomComp (collageMapComp M N R F G)) fun U i j h X ↦ by
        obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        obtain rfl : j = 0 := Fin.fin_one_eq_zero j
        exact heq_cellApp_moritaComp_self F G _ _ X).trans
      (restrB_constString (C := moritaCondition k) (a := 0) (b := 0) (b' := 2) _ _).symm)

/-- The faces of the triangle of composition. -/
theorem moritaComp_faces (F : BimHom k S.carrier T.carrier M.carrier N.carrier)
    (G : BimHom k S.carrier T.carrier N.carrier R.carrier) :
    ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 2)).obj (moritaComp M N R F G) =
        (moritaFunctor M N).obj F ∧
      ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 0)).obj (moritaComp M N R F G) =
        (moritaFunctor N R).obj G ∧
      ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 1)).obj (moritaComp M N R F G) =
        (moritaFunctor M R).obj (F.comp G) ∧
      ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 2).obj (moritaComp M N R F G) =
        ((moritaStrings k).restrB 1 0 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).obj
          (TensorCat.moritaObj S) ∧
      ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 2).obj (moritaComp M N R F G) =
        ((moritaStrings k).restrB 1 0 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).obj
          (TensorCat.moritaObj T) :=
  ⟨triangleString_face_two (C := moritaCondition k) (L₀ := moritaLevel M) (L₁ := moritaLevel N)
      (L₂ := moritaLevel R) (LevelHom.ofCollageHomComp (collageMapComp M N R F G)),
    triangleString_face_zero (C := moritaCondition k) (L₀ := moritaLevel M) (L₁ := moritaLevel N)
      (L₂ := moritaLevel R) (LevelHom.ofCollageHomComp (collageMapComp M N R F G)),
    triangleString_face_one (C := moritaCondition k) (L₀ := moritaLevel M) (L₁ := moritaLevel N)
      (L₂ := moritaLevel R) (LevelHom.ofCollageHomComp (collageMapComp M N R F G)),
    moritaComp_source M N R F G, moritaComp_target M N R F G⟩

/-- Transformations compose horizontally along a bimodule category. -/
theorem exists_moritaWhisker
    {F F' : BimHom k S.carrier T.carrier M.carrier N.carrier}
    {G G' : BimHom k S.carrier T.carrier N.carrier R.carrier} (η : F ⟶ F') (θ : G ⟶ G')
    (ζ : F.comp G ⟶ F'.comp G')
    (hζ : ∀ m : M.carrier, ζ.hom.toNatTrans.app m =
      G.obj.toFunctor.map (η.hom.toNatTrans.app m) ≫
        θ.hom.toNatTrans.app (F'.obj.toFunctor.obj m)) :
    ∃ u : moritaComp M N R F G ⟶ moritaComp M N R F' G',
      HEq (((moritaStrings k).restrB 1 1 (SimplexCategory.δ 2)).map u)
          ((moritaFunctor M N).map η) ∧
        HEq (((moritaStrings k).restrB 1 1 (SimplexCategory.δ 0)).map u)
          ((moritaFunctor N R).map θ) ∧
        HEq (((moritaStrings k).restrB 1 1 (SimplexCategory.δ 1)).map u)
          ((moritaFunctor M R).map ζ) :=
  have w := LevelHom.ofCollageHomComp_naturality (collageMapComp M N R F G)
    (collageMapComp M N R F' G') (collageMapComp_naturality η θ ζ hζ)
  have hη := isIsoDiag_collageMap M N η
  have hθ := isIsoDiag_collageMap N R θ
  ⟨triangleStringMap (C := moritaCondition k) _ _ _ w hη hθ,
    triangleStringMap_face_two (C := moritaCondition k) _ _ _ w hη hθ,
    triangleStringMap_face_zero (C := moritaCondition k) _ _ _ w hη hθ,
    triangleStringMap_face_one (C := moritaCondition k) _ _ _ w hη hθ
      (isIsoDiag_collageMap M R ζ)⟩

end TensorCatBimodule

end BraidedDualizability.TensModel

end
