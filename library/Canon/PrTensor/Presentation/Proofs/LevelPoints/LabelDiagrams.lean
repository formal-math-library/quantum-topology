import Canon.Lemmas.PrTensor.Proofs.LineCells.BimoduleHoms
import Canon.Lemmas.PrTensor.Proofs.NormalStrings.CellData
import Canon.PrTensor.Presentation.Proofs.LevelPoints.CellDiagrams
import Canon.PrTensor.Presentation.Proofs.Model.DataCells
import Canon.PrTensor.Presentation.Proofs.Model.ExactCells

/-!
# The diagrams of the cells of presentable tensor categories

The points of presentable tensor categories and of their bimodule categories have as diagrams of
values those of their level diagrams.  The point of a cocontinuous bimodule functor has the
transformation of its morphism of level diagrams, and that of a bimodule transformation the
modification of its icon.

## Main results

* `BraidedDualizability.TensModel.cellDiagram_obj`, `cellDiagram_bimodule`: the diagrams of the
  values of tensor categories and bimodule categories.
* `BraidedDualizability.TensModel.curry_cellDiagram_functor`, `curry_cellDiagram_transformation`:
  those of bimodule functors and transformations.
-/

universe w

noncomputable section

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat PrTensor
open CartesianMonoidalCategory (fst)
open Published2.DuskinNerve

namespace BraidedDualizability.TensModel

open BrTensModel.Universe ComparisonTheorems.TCPresentation
open ComparisonTheorems.TCPresentation.Points (chainPlaces)

variable {k : Type w} [Field k]

section Strings

variable {m : ℕ} {P : Type} [Preorder P] {W : Fin 2 → LevelData k m P} {J : Type*} [Category J]

/-- The string of length one of a morphism of level diagrams is normal. -/
theorem isNormal_ofHom (F : LevelHom (W 0) (W 1)) :
    (LevelString.core W).IsNormal (LevelString.ofHom F) := fun β => by
  fin_cases β
  exacts [⟨rfl, rfl⟩, ⟨rfl, rfl⟩]

/-- The strings of length one of morphisms of level diagrams with icons that have invertible
diagonal components. -/
def LevelString.ofHoms (F : J ⥤ LevelHom (W 0) (W 1))
    (hF : ∀ {i j : J} (u : i ⟶ j), LevelHom.IsIsoDiag (F.map u)) : J ⥤ LevelString W where
  obj i := ofHom (F.obj i)
  map u := ofHomMap (F.map u) (hF u)
  map_id i := by
    refine Eq.trans ?_ (ofHomMap_id (F.obj i))
    congr 1
    exact F.map_id i
  map_comp u v := by
    refine Eq.trans ?_ (ofHomMap_comp _ _ (hF u) (hF v))
    congr 1
    exact F.map_comp u v

end Strings

section Cells

open Canon.Bridge.PrTensorCells TensorCatBimodule

variable {C D : TensCat k} {M N : BimodCatB C D}

/-- The diagram of the values of a chain of bimodule transformations. -/
theorem curry_cellDiagram_of_chain {J : Fin 1 → SimplexCategory}
    {z : ((normalStrings k).stringSpace.obj (Canon.SegalGamma.mk 1,
      op ((Canon.MultiSimplex.cons 2).obj (⦋1⦌, (Canon.MultiSimplex.cons 1).obj (⦋1⦌, J))))) _⦋0⦌}
    (G : Fin ((J 0).len + 1) ⥤ (M ⟶ N))
    (h : G ⋙ (moritaCellData k).functor M N = stringChain z) :
    curry (cellDiagram (vertexPoint z)) =
      arrowDiagram (Chains.ofChain (l := J 0) (G ⋙ toBimHomFunctor M N ⋙
        PrTensor.moritaHom (bimod M) (bimod N) ⋙
          levelTrans (chainPlaces 1) (moritaLevel (bimod M)).1 (moritaLevel (bimod N)).1)) := by
  let V : Fin 2 → (moritaCondition k).Obj 1 (Fin (1 + 1)) :=
    ![moritaLevel (bimod M), moritaLevel (bimod N)]
  let X := LevelString.ofHoms (W := fun β => (V β).1)
    (G ⋙ toBimHomFunctor M N ⋙ PrTensor.moritaHom (bimod M) (bimod N))
    fun u => isIsoDiag_collageMap _ _ _
  have hX : ∀ i, (LevelString.core _).IsNormal (X.obj i) := fun _ => isNormal_ofHom _
  exact (congrArg curry (cellDiagram_vertexPoint
    (K := (Canon.MultiSimplex.cons 2).obj (⦋1⦌, (Canon.MultiSimplex.cons 1).obj (⦋1⦌, J)))
      (V := V) (X := X) h hX)).trans (curry_valuesOver _ (chainPlaces 1) _)

/-- The diagram of the values of a presentable tensor category. -/
theorem cellDiagram_obj (C : TensCat k) :
    cellDiagram (vertexPoint ((normalStringCellData k).cells.anchor.obj C).1) =
      Chains.constDiagram ⦋0⦌ ((levelDiagram (chainPlaces 0)
        (LevelData.ofCollage (TensorCat.collage (tens C)))).as.comap (fst _ _)) := by
  let L : (moritaCondition k).Obj 1 (Fin (0 + 1)) := moritaCondition.ofCollage
    (TensorCat.collage (tens C)) (TensorCat.isMoritaDiagram_collage (tens C))
  let X : Fin (0 + 1) ⥤ (moritaCondition k).StringsWith fun _ : Fin (0 + 1) => L :=
    (Functor.const _).obj (LevelString.const L.1)
  exact (cellDiagram_vertexPoint (K := Canon.MultiSimplex.zero 3) (X := X) rfl
    fun _ _ => ⟨rfl, rfl⟩).trans (valuesOver_eq_const _ _ _)

/-- The diagram of the values of a presentable bimodule category. -/
theorem cellDiagram_bimodule (M : BimodCatB C D) :
    cellDiagram (vertexPoint ((normalStringCellData k).cells.anchor.bimodule M).1.1) =
      Chains.constDiagram ⦋0⦌
        ((levelDiagram (chainPlaces 1) (moritaLevel (bimod M)).1).as.comap (fst _ _)) := by
  let L := moritaLevel (bimod M)
  let X : Fin (0 + 1) ⥤ (moritaCondition k).StringsWith fun _ : Fin (0 + 1) => L :=
    (Functor.const _).obj (LevelString.const L.1)
  exact (cellDiagram_vertexPoint
    (K := (Canon.MultiSimplex.cons 2).obj (⦋1⦌, Canon.MultiSimplex.zero 2)) (X := X) rfl
      fun _ _ => ⟨rfl, rfl⟩).trans (valuesOver_eq_const _ _ _)

/-- The diagram of the values of a cocontinuous bimodule functor. -/
theorem curry_cellDiagram_functor (F : M ⟶ N) :
    curry (cellDiagram (vertexPoint
        ((normalStringCellData k).cells.anchor.functor F).1.1.1)) =
      arrowDiagram (Chains.ofChain (l := ⦋0⦌) ((Functor.const _).obj
        ((levelTrans (chainPlaces 1) (moritaLevel (bimod M)).1 (moritaLevel (bimod N)).1).obj
          ((PrTensor.moritaHom (bimod M) (bimod N)).obj (toBimHom F))))) :=
  (curry_cellDiagram_of_chain (J := Canon.MultiSimplex.zero 1) ((Functor.const _).obj F)
    (const_comp_eq F ((moritaCellData k).functor M N))).trans
      (congrArg (fun Z => arrowDiagram (Chains.ofChain (l := ⦋0⦌) Z)) (const_comp_eq F _))

/-- The diagram of the values of a bimodule transformation. -/
theorem curry_cellDiagram_transformation {F G : M ⟶ N} (t : F ⟶ G) :
    curry (cellDiagram (vertexPoint
        ((normalStringCellData k).cells.anchor.transformation t).1.1.1.1)) =
      arrowDiagram (Chains.ofChain (l := ⦋1⦌) (ComposableArrows.mk₁
        ((levelTrans (chainPlaces 1) (moritaLevel (bimod M)).1 (moritaLevel (bimod N)).1).map
          ((PrTensor.moritaHom (bimod M) (bimod N)).map (toBimHomTransformation t))))) :=
  (curry_cellDiagram_of_chain
    (J := (Canon.MultiSimplex.cons 0).obj (⦋1⦌, Canon.MultiSimplex.zero 0)) (ComposableArrows.mk₁ t)
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)).trans
        (congrArg (fun Z => arrowDiagram (Chains.ofChain (l := ⦋1⦌) Z))
          (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))

end Cells

end BraidedDualizability.TensModel
