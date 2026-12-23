import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.CellDoubleTriangles
import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.CellTriangles
import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.LabelsHigher
import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.ModelComposites

/-!
# Composition along objects of a model

The labels of finite bimodule categories, bimodule functors and bimodule transformations in a
model of the Morita 3-category compose along objects by relative Deligne tensor products,
naturally, as `TensorCat.TCPresentation` asks: one family of strict triangles of the model serves
all composites, in all three dimensions.

* `isNaturalComposite_composition`
-/


noncomputable section

open CategoryTheory Simplicial Opposite

namespace FusionFieldTheory.ZeroUniverse

open Canon Canon.TensorMoritaModel

open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open TensorCat.FinBimodCat (toOtherFunctor toOtherTransformation)
open TensorCat.TCPresentation (homSpaceArrow)
open TensorCat (FinTensorCat FinBimodCat)

variable {k : Type} [Field k] (T : TensorMoritaModel k)

/-- Composition along objects of the labels of bimodule categories, of bimodule functors and of
bimodule transformations is given by the relative Deligne tensor product, naturally, through one
family of witnesses: those of a diagram induced on two composites are arrows between theirs. -/
theorem isNaturalComposite_composition (B C D : FinTensorCat.{0, 0, 1} k) :
    ∃ t : (Σ (M : FinBimodCat k B C) (N : FinBimodCat k C D) (P : FinBimodCat k B D),
        FinBimodCat.Composite M N P) →
        (compSpace ((ofGammaSpace T.category.space).obj (1 : ℕ)) (T.cells.obj B.toOther)
          (T.cells.obj C.toOther) (T.cells.obj D.toOther)).Obj,
      TensorCat.TCPresentation.IsNaturalCompositeAt
        (compFirst ((ofGammaSpace T.category.space).obj (1 : ℕ)) (T.cells.obj B.toOther)
          (T.cells.obj C.toOther) (T.cells.obj D.toOther))
        (compSecond ((ofGammaSpace T.category.space).obj (1 : ℕ)) (T.cells.obj B.toOther)
          (T.cells.obj C.toOther) (T.cells.obj D.toOther))
        (compComposite ((ofGammaSpace T.category.space).obj (1 : ℕ)) (T.cells.obj B.toOther)
          (T.cells.obj C.toOther) (T.cells.obj D.toOther))
        (T := Σ (M : FinBimodCat k B C) (N : FinBimodCat k C D) (P : FinBimodCat k B D),
          FinBimodCat.Composite M N P)
        (S := fun τ τ' => {s : (τ.1 ⟶ τ'.1) × (τ.2.1 ⟶ τ'.2.1) × (τ.2.2.1 ⟶ τ'.2.2.1) //
          τ.2.2.2.IsInduced τ'.2.2.2 s.1 s.2.1 s.2.2})
        (fun τ => objMap (homTo _ _ _) (T.cells.bimodule τ.1.toOther))
        (fun τ => objMap (homTo _ _ _) (T.cells.bimodule τ.2.1.toOther))
        (fun τ => objMap (homTo _ _ _) (T.cells.bimodule τ.2.2.1.toOther))
        (fun s => objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor s.1.1)))
        (fun s => objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor s.1.2.1)))
        (fun s => objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor s.1.2.2))) t ∧
      ∀ {M M' : FinBimodCat k B C} {N N' : FinBimodCat k C D} {P P' : FinBimodCat k B D}
        {c : FinBimodCat.Composite M N P} {c' : FinBimodCat.Composite M' N' P'} {J : Type 1}
        [Category.{1} J] {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')} {Φ₃ : J ⥤ (P ⟶ P')},
        TensorCat.SubThreeCat.IsInducedDiagram c c' Φ₁ Φ₂ Φ₃ →
          TensorCat.TCPresentation.IsNaturalComposite
            (homSpaceArrow _ (t ⟨M, N, P, c⟩) (t ⟨M', N', P', c'⟩) ≫
              (curryMap (compFirst ((ofGammaSpace T.category.space).obj (1 : ℕ))
                (T.cells.obj B.toOther) (T.cells.obj C.toOther) (T.cells.obj D.toOther))).app
                  (op ⦋1⦌))
            (homSpaceArrow _ (t ⟨M, N, P, c⟩) (t ⟨M', N', P', c'⟩) ≫
              (curryMap (compSecond ((ofGammaSpace T.category.space).obj (1 : ℕ))
                (T.cells.obj B.toOther) (T.cells.obj C.toOther) (T.cells.obj D.toOther))).app
                  (op ⦋1⦌))
            (homSpaceArrow _ (t ⟨M, N, P, c⟩) (t ⟨M', N', P', c'⟩) ≫
              (curryMap (compComposite ((ofGammaSpace T.category.space).obj (1 : ℕ))
                (T.cells.obj B.toOther) (T.cells.obj C.toOther) (T.cells.obj D.toOther))).app
                  (op ⦋1⦌))
            (T := J) (S := fun i j => i ⟶ j)
            (fun j => objMap (homSpaceArrow
                (((ofGammaSpace T.category.space).obj (1 : ℕ)).homSpace _ _) _ _)
              (objMap (m := 1) (homTo₂ _ _ _)
                (T.cells.functor (toOtherFunctor (Φ₁.obj j)))))
            (fun j => objMap (homSpaceArrow
                (((ofGammaSpace T.category.space).obj (1 : ℕ)).homSpace _ _) _ _)
              (objMap (m := 1) (homTo₂ _ _ _)
                (T.cells.functor (toOtherFunctor (Φ₂.obj j)))))
            (fun j => objMap (homSpaceArrow
                (((ofGammaSpace T.category.space).obj (1 : ℕ)).homSpace _ _) _ _)
              (objMap (m := 1) (homTo₂ _ _ _)
                (T.cells.functor (toOtherFunctor (Φ₃.obj j)))))
            (fun s => objMap (homSpaceMap (homSpaceArrow
                (((ofGammaSpace T.category.space).obj (1 : ℕ)).homSpace _ _) _ _) _ _)
              (objMap (m := 0) (homTo₃ _ _ _)
                (T.cells.transformation (toOtherTransformation (Φ₁.map s)))))
            (fun s => objMap (homSpaceMap (homSpaceArrow
                (((ofGammaSpace T.category.space).obj (1 : ℕ)).homSpace _ _) _ _) _ _)
              (objMap (m := 0) (homTo₃ _ _ _)
                (T.cells.transformation (toOtherTransformation (Φ₂.map s)))))
            (fun s => objMap (homSpaceMap (homSpaceArrow
                (((ofGammaSpace T.category.space).obj (1 : ℕ)).homSpace _ _) _ _) _ _)
              (objMap (m := 0) (homTo₃ _ _ _)
                (T.cells.transformation (toOtherTransformation (Φ₃.map s))))) := by
  obtain ⟨t, ht⟩ := exists_compositeSimplices T
  have h := fun x y => isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_one T) x y
  have hr : ∀ {x y : ((ofGammaSpace T.category.space).obj (1 : ℕ)).Obj}
      {a b : (((ofGammaSpace T.category.space).obj (1 : ℕ)).homSpace x y).Obj}
      (v : ((((ofGammaSpace T.category.space).obj (1 : ℕ)).homSpace x y).homSpace a b).Obj),
      IsEquivalentObj _ v v := fun v =>
    (isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace (h _ _) _ _) _ _).2 rfl
  refine ⟨_, isNaturalCompositeAt_of_triangles (triTo_comp_compFirst _ _ _)
    (triTo_comp_compSecond _ _ _)
    (triTo_comp_compComposite _ _ _) (h _ _) (h _ _) (h _ _)
    (fun τ => t τ.2.2.2) (fun τ => (ht τ.2.2.2).1) fun {τ τ'} s => ?_, ?_⟩
  · obtain ⟨u, h₂, h₀, h₁⟩ := ((ht τ.2.2.2).2 τ'.2.2.2).1 s.2
    exact ⟨u, _, _, _, h₂, h₀, h₁, hr _, hr _, hr _⟩
  · intro M M' N N' P P' c c' J _ Φ₁ Φ₂ Φ₃ hd
    have H1 := (ht c).2 c'
    have H := H1.2 hd
    obtain ⟨u, hu, hω⟩ := H
    have key := isNaturalComposite_curry_of_cells (isCompleteNFoldSegal_one T) (ht c).1 (ht c').1
      (S := fun i j : J => i ⟶ j)
      (fun j => T.cells.functor (toOtherFunctor (Φ₁.obj j)))
      (fun j => T.cells.functor (toOtherFunctor (Φ₂.obj j)))
      (fun j => T.cells.functor (toOtherFunctor (Φ₃.obj j)))
      (fun s => T.cells.transformation (toOtherTransformation (Φ₁.map s)))
      (fun s => T.cells.transformation (toOtherTransformation (Φ₂.map s)))
      (fun s => T.cells.transformation (toOtherTransformation (Φ₃.map s))) u hu hω
    dsimp only
    with_reducible_and_instances exact key

end FusionFieldTheory.ZeroUniverse

end
