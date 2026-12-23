import Canon.PrTensor.Presentation.Proofs.Model.Bridge.Cells
import Canon.PrTensor.Presentation.Proofs.Model.Relations

/-!
# Composition along an object in the terms of the model

A presentation of a composite of bimodule categories is a balanced Deligne–Kelly product with
compatible outer actions, and isomorphisms exhibiting an induced bimodule functor, or a diagram
of them, give horizontal composites and horizontal transformations.

## Main definitions

* `BraidedDualizability.TensModel.toHorizontalComposite`: an induced bimodule functor.

## Main results

* `BraidedDualizability.TensModel.isHorizontalTransformation_of_comp_eq`: a transformation induced
  through the comparisons is a horizontal one.
-/

universe u

noncomputable section

open CategoryTheory MonoidalCategory Canon.Bridge.PrTensorCells
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

namespace BraidedDualizability.TensModel

attribute [local instance] bimoduleCategory

variable {k : Type u} [Field k] {A B C : PrTensor.TensCat k}
  {M M' : PrTensor.BimodCatB A B} {N N' : PrTensor.BimodCatB B C}
  {P P' : PrTensor.BimodCatB A C} (c : PrTensor.BimodCatB.Composite M N P)
  (c' : PrTensor.BimodCatB.Composite M' N' P')

variable {F F₁ : M ⟶ M'} {G G₁ : N ⟶ N'} {H H₁ : P ⟶ P'}

/-- Isomorphisms that exhibit a bimodule functor as induced on composites exhibit it as a
horizontal composite. -/
def toHorizontalComposite
    (e : ∀ (m : M.carrier) (n : N.carrier),
      H.toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (F.toBimoduleFunctor.toFunctor.obj m)).obj
          (G.toBimoduleFunctor.toFunctor.obj n))
    (h : TensorCat.IsInducedFunctorIso c.functor c'.functor F.toBimoduleFunctor
      G.toBimoduleFunctor H.toBimoduleFunctor e) :
    HorizontalComposite (C := tens A) (D := tens B) (E := tens C) (M := bimod M) (M' := bimod M')
      (N := bimod N) (N' := bimod N') (P := bimod P) (P' := bimod P') (bimodComposite c)
      (bimodComposite c') (toBimHom F).obj (toBimHom G).obj (toBimHom H).obj where
  source_universal := isBalancedDeligneKellyProduct_bimodComposite c
  target_universal := isBalancedDeligneKellyProduct_bimodComposite c'
  iso := e
  naturality_left {m m' : M.carrier} (f : m ⟶ m') (n : N.carrier) := by
    have q := h.1 f (𝟙 n)
    simp only [CategoryTheory.Functor.map_id, Category.comp_id] at q
    exact q
  naturality_right (m : M.carrier) {n n' : N.carrier} (g : n ⟶ n') := by
    have q := h.1 (𝟙 m) g
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at q
    exact q
  balance (m : M.carrier) (d : B.carrier) (n : N.carrier) := by
    change H.toBimoduleFunctor.toFunctor.map (c.functor.balancing m d n).hom ≫
        (e m (d ⊙ₗ n)).hom =
      (e (m ⊙ᵣ d) n).hom ≫
        (c'.functor.functor.map (δᵣ F.toBimoduleFunctor.toFunctor m d)).app
            (G.toBimoduleFunctor.toFunctor.obj n) ≫
          (c'.functor.balancing (F.toBimoduleFunctor.toFunctor.obj m) d
              (G.toBimoduleFunctor.toFunctor.obj n)).hom ≫
            (c'.functor.functor.obj (F.toBimoduleFunctor.toFunctor.obj m)).map
              (μₗ G.toBimoduleFunctor.toFunctor d n)
    rw [← reassoc_of% (h.2.1 m d n)]
    simp [← Functor.map_comp]
  leftAction (a : A.carrier) (m : M.carrier) (n : N.carrier) := by
    change μₗ H.toBimoduleFunctor.toFunctor a ((c.functor.functor.obj m).obj n) ≫
        H.toBimoduleFunctor.toFunctor.map (μₗ (c.functor.functor.flip.obj n) a m) ≫
          (e (a ⊙ₗ m) n).hom =
      a ⊴ₗ (e m n).hom ≫
        μₗ (c'.functor.functor.flip.obj (G.toBimoduleFunctor.toFunctor.obj n)) a
            (F.toBimoduleFunctor.toFunctor.obj m) ≫
          (c'.functor.functor.map (μₗ F.toBimoduleFunctor.toFunctor a m)).app
            (G.toBimoduleFunctor.toFunctor.obj n)
    have hn := h.2.2.1 a m n
    calc _ = (μₗ H.toBimoduleFunctor.toFunctor a ((c.functor.functor.obj m).obj n) ≫
            H.toBimoduleFunctor.toFunctor.map (μₗ (c.functor.functor.flip.obj n) a m)) ≫
          ((e (a ⊙ₗ m) n).hom ≫
            (c'.functor.functor.map (δₗ F.toBimoduleFunctor.toFunctor a m)).app
                (G.toBimoduleFunctor.toFunctor.obj n) ≫
              δₗ (c'.functor.functor.flip.obj (G.toBimoduleFunctor.toFunctor.obj n)) a
                (F.toBimoduleFunctor.toFunctor.obj m)) ≫
          μₗ (c'.functor.functor.flip.obj (G.toBimoduleFunctor.toFunctor.obj n)) a
              (F.toBimoduleFunctor.toFunctor.obj m) ≫
            (c'.functor.functor.map (μₗ F.toBimoduleFunctor.toFunctor a m)).app
              (G.toBimoduleFunctor.toFunctor.obj n) := by
          simp only [Category.assoc, Functor.LeftLinear.δₗ_comp_μₗ_assoc]
          simp [← NatTrans.comp_app, ← Functor.map_comp]
      _ = _ := by rw [← hn]; simp [← Functor.map_comp_assoc]
  rightAction (m : M.carrier) (n : N.carrier) (b : C.carrier) := by
    change μᵣ H.toBimoduleFunctor.toFunctor ((c.functor.functor.obj m).obj n) b ≫
        H.toBimoduleFunctor.toFunctor.map (μᵣ (c.functor.functor.obj m) n b) ≫
          (e m (n ⊙ᵣ b)).hom =
      (e m n).hom ⊵ᵣ b ≫
        μᵣ (c'.functor.functor.obj (F.toBimoduleFunctor.toFunctor.obj m))
            (G.toBimoduleFunctor.toFunctor.obj n) b ≫
          (c'.functor.functor.obj (F.toBimoduleFunctor.toFunctor.obj m)).map
            (μᵣ G.toBimoduleFunctor.toFunctor n b)
    have hn := h.2.2.2 m n b
    calc _ = (μᵣ H.toBimoduleFunctor.toFunctor ((c.functor.functor.obj m).obj n) b ≫
            H.toBimoduleFunctor.toFunctor.map (μᵣ (c.functor.functor.obj m) n b)) ≫
          ((e m (n ⊙ᵣ b)).hom ≫
            (c'.functor.functor.obj (F.toBimoduleFunctor.toFunctor.obj m)).map
                (δᵣ G.toBimoduleFunctor.toFunctor n b) ≫
              δᵣ (c'.functor.functor.obj (F.toBimoduleFunctor.toFunctor.obj m))
                (G.toBimoduleFunctor.toFunctor.obj n) b) ≫
          μᵣ (c'.functor.functor.obj (F.toBimoduleFunctor.toFunctor.obj m))
              (G.toBimoduleFunctor.toFunctor.obj n) b ≫
            (c'.functor.functor.obj (F.toBimoduleFunctor.toFunctor.obj m)).map
              (μᵣ G.toBimoduleFunctor.toFunctor n b) := by
          simp only [Category.assoc, Functor.RightLinear.δᵣ_comp_μᵣ_assoc]
          simp [← Functor.map_comp]
      _ = _ := by rw [← hn]; simp [← Functor.map_comp_assoc]

/-- A transformation which at the objects of a composite is the product of two transformations,
read through the comparisons, is a horizontal composite of them. -/
theorem isHorizontalTransformation_of_comp_eq
    (e : ∀ (m : M.carrier) (n : N.carrier),
      H.toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (F.toBimoduleFunctor.toFunctor.obj m)).obj
          (G.toBimoduleFunctor.toFunctor.obj n))
    (e₁ : ∀ (m : M.carrier) (n : N.carrier),
      H₁.toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (F₁.toBimoduleFunctor.toFunctor.obj m)).obj
          (G₁.toBimoduleFunctor.toFunctor.obj n))
    (h : TensorCat.IsInducedFunctorIso c.functor c'.functor F.toBimoduleFunctor
      G.toBimoduleFunctor H.toBimoduleFunctor e)
    (h₁ : TensorCat.IsInducedFunctorIso c.functor c'.functor F₁.toBimoduleFunctor
      G₁.toBimoduleFunctor H₁.toBimoduleFunctor e₁)
    {α : F ⟶ F₁} {β : G ⟶ G₁} {γ : H ⟶ H₁}
    (hγ : ∀ (m : M.carrier) (n : N.carrier),
      γ.1.app ((c.functor.functor.obj m).obj n) ≫ (e₁ m n).hom =
        (e m n).hom ≫
          (c'.functor.functor.map (α.1.app m)).app (G.toBimoduleFunctor.toFunctor.obj n) ≫
            (c'.functor.functor.obj (F₁.toBimoduleFunctor.toFunctor.obj m)).map (β.1.app n)) :
    (toHorizontalComposite c c' e h).IsHorizontalTransformation
      (toHorizontalComposite c c' e₁ h₁) (toBimHomTransformation α).hom
      (toBimHomTransformation β).hom (toBimHomTransformation γ).hom :=
  hγ

end BraidedDualizability.TensModel

end
