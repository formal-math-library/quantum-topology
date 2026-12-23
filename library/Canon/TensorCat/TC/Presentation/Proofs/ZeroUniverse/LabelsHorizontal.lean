/-
Horizontal composition of bimodule transformations in a model of the Morita 3-category.
-/
import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.CellTriangles
import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.LabelsHigher
import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.ModelComposites

/-!
# Horizontal composition of 3-morphisms of a model

Strict triangles of the space of morphisms between two objects of a model, and cells between
them, show that composition of the labels of bimodule functors is composition of functors and
that horizontal composition of the labels of transformations is horizontal composition of
transformations, naturally in the sense of `TensorCat.TCPresentation.IsNaturalComposite`.

* `isNaturalComposite_map_triangles`: images of triangles and cells between
  them under a map into a complete space;
* `isNaturalComposite_horizontal`: horizontal composition.
-/


noncomputable section

universe u

open CategoryTheory Simplicial Opposite

namespace FusionFieldTheory.ZeroUniverse

open HigherCat HigherCat.Bridge

open NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (Hom Simplices cell faceMap mapCell₁)

-- The faces of a triangle are compared at the numerals, which takes more heartbeats.
set_option maxHeartbeats 800000 in
/-- Along a map into a complete 2-fold space, strict triangles with given faces and cells between
them with given outer faces and, up to a path, a given remaining face give a natural composite of
the images. The dimensions are numerals, so that its uses at a model are compared term by term. -/
theorem isNaturalComposite_map_triangles {A Y : NUpleSimplicialSpace.{u} 2}
    {x y z : A.Obj} (φ : A ⟶ Y) (hY : IsCompleteNFoldSegal Y)
    {T : Type*} {S : T → T → Type*} (F : T → (Hom x y).Object) (G : T → (Hom y z).Object)
    (K : T → (Hom x z).Object) (σ : T → Simplices A 2)
    (hσ : ∀ τ, Canon.MultiSimplicialSpace.IsComposite (F τ) (G τ) (K τ) (σ τ))
    (Fm : ∀ {τ τ' : T}, S τ τ' → (Hom (F τ) (F τ')).Object)
    (Gm : ∀ {τ τ' : T}, S τ τ' → (Hom (G τ) (G τ')).Object)
    (Km : ∀ {τ τ' : T}, S τ τ' → (Hom (K τ) (K τ')).Object)
    (hs : ∀ {τ τ' : T} (s : S τ τ'),
      ∃ (ω : (Hom (σ τ) (σ τ')).Object) (w : (Hom (K τ) (K τ')).Object),
        mapCell₁ (faceMap A 2) ω.1 = cell (Fm s) ∧ mapCell₁ (faceMap A 0) ω.1 = cell (Gm s) ∧
          mapCell₁ (faceMap A 1) ω.1 = cell w ∧ SSet.π₀.mk w = SSet.π₀.mk (Km s)) :
    TensorCat.TCPresentation.IsNaturalComposite
      (Y.compFirst (objMap φ x) (objMap φ y) (objMap φ z))
      (Y.compSecond (objMap φ x) (objMap φ y) (objMap φ z))
      (Y.compComposite (objMap φ x) (objMap φ y) (objMap φ z))
      (fun τ => objMap (homToMap φ x y) (F τ)) (fun τ => objMap (homToMap φ y z) (G τ))
      (fun τ => objMap (homToMap φ x z) (K τ))
      (fun {τ τ'} (s : S τ τ') => objMap (homToMap (homToMap φ x y) (F τ) (F τ')) (Fm s))
      (fun {τ τ'} (s : S τ τ') => objMap (homToMap (homToMap φ y z) (G τ) (G τ')) (Gm s))
      (fun {τ τ'} (s : S τ τ') => objMap (homToMap (homToMap φ x z) (K τ) (K τ')) (Km s)) := by
  refine ⟨_, isNaturalCompositeAt_of_triangles (p := triTo x y z ≫ compSpaceMap φ x y z) ?_ ?_ ?_
    (isCompleteNFoldSegal_homSpace hY _ _) (isCompleteNFoldSegal_homSpace hY _ _)
    (isCompleteNFoldSegal_homSpace hY _ _) σ hσ fun {τ τ'} s => ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (triTo x y z ≫ ·)
      (compSpaceMap_comp_compFirst φ x y z)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (triTo_comp_compFirst x y z)).trans (Category.assoc _ _ _))))
  · exact (Category.assoc _ _ _).trans ((congrArg (triTo x y z ≫ ·)
      (compSpaceMap_comp_compSecond φ x y z)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (triTo_comp_compSecond x y z)).trans (Category.assoc _ _ _))))
  · exact (Category.assoc _ _ _).trans ((congrArg (triTo x y z ≫ ·)
      (compSpaceMap_comp_compComposite φ x y z)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (triTo_comp_compComposite x y z)).trans (Category.assoc _ _ _))))
  · obtain ⟨ω, w, h₂, h₀, h₁, hw⟩ := hs s
    exact ⟨ω, _, _, w, h₂, h₀, h₁, IsEquivalentObj.refl _ _, IsEquivalentObj.refl _ _,
      (isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace
        (isCompleteNFoldSegal_homSpace hY _ _) _ _) _ _).2
        (congrArg (SSet.mapπ₀ ((homToMap (homToMap φ x z) _ _).app (op (zeroIndex 0)))) hw)⟩

end FusionFieldTheory.ZeroUniverse

namespace FusionFieldTheory.ZeroUniverse

open Canon Canon.TensorMoritaModel

open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open TensorCat.FinBimodCat (toOtherFunctor toOtherTransformation)
open scoped CategoryTheory.Bicategory

variable {k : Type} [Field k] (T : TensorMoritaModel k)

/-- Composition of the labels of bimodule functors is composition of functors, and horizontal
composition of the labels of transformations is horizontal composition of transformations,
naturally. -/
theorem isNaturalComposite_horizontal {C D : TensorCat.FinTensorCat.{0, 0, 1} k}
    (M N Q : TensorCat.FinBimodCat k C D) :
    TensorCat.TCPresentation.IsNaturalComposite
      ((TensorCat.oneHom ((ofGammaSpace T.category.space).obj (1 : ℕ)) _ _).compFirst
        (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule N.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule Q.toOther)))
      ((TensorCat.oneHom ((ofGammaSpace T.category.space).obj (1 : ℕ)) _ _).compSecond
        (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule N.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule Q.toOther)))
      ((TensorCat.oneHom ((ofGammaSpace T.category.space).obj (1 : ℕ)) _ _).compComposite
        (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule N.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule Q.toOther)))
      (T := (M ⟶ N) × (N ⟶ Q)) (S := fun p q => (p.1 ⟶ q.1) × (p.2 ⟶ q.2))
      (fun p => objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor p.1)))
      (fun p => objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor p.2)))
      (fun p => objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor (p.1 ≫ p.2))))
      (fun s => objMap (homTo₃ _ _ _) (T.cells.transformation (toOtherTransformation s.1)))
      (fun s => objMap (homTo₃ _ _ _) (T.cells.transformation (toOtherTransformation s.2)))
      (fun {p q} s => objMap (homTo₃ _ _ _)
        (T.cells.transformation (toOtherTransformation ((s.1 ▷ p.2) ≫ (q.1 ◁ s.2))))) := by
  obtain ⟨t, ht⟩ := exists_functorSimplices T M N Q
  have key := isNaturalComposite_map_triangles
    (S := fun p q : (M ⟶ N) × (N ⟶ Q) => (p.1 ⟶ q.1) × (p.2 ⟶ q.2))
    (homTo ((ofGammaSpace T.category.space).obj (1 : ℕ)) (T.cells.obj C.toOther)
      (T.cells.obj D.toOther))
    (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_one T) _ _)
    (fun p : (M ⟶ N) × (N ⟶ Q) => T.cells.functor (toOtherFunctor p.1))
    (fun p => T.cells.functor (toOtherFunctor p.2))
    (fun p => T.cells.functor (toOtherFunctor (p.1 ≫ p.2))) (fun p => t p.1 p.2)
    (fun p => (ht p.1 p.2).1)
    (fun s => T.cells.transformation (toOtherTransformation s.1))
    (fun s => T.cells.transformation (toOtherTransformation s.2))
    (fun {p q} s => T.cells.transformation
      (toOtherTransformation ((s.1 ▷ p.2) ≫ (q.1 ◁ s.2))))
    (fun {p _q} s => (ht p.1 p.2).2 s.1 s.2)
  -- comparing argument by argument; a single definitional check runs out of heartbeats
  convert key using 1

end FusionFieldTheory.ZeroUniverse

end
