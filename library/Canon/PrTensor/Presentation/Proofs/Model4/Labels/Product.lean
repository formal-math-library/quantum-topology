import Canon.PrTensor.Presentation.Proofs.Model4.Labels.Labels
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ProductArrows
import Canon.PrTensor.Presentation.Proofs.TensPort.LabelTools

/-!
# The product of labels from strict products of cells

Along a natural map from a diagram with strict cells of a sub-4-category of `BrTens` to a
symmetric monoidal functor from Segal's category, strict products of the cells make the labels
multiply by the Deligne–Kelly product, symmetrically.

## Main results

* `BraidedDualizability.BrTensModel.StrictCells4.Products.matchesProduct`: the labels match the
  product in the sense of `PrTensor.BrTensPresentation.MatchesProduct`.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (Hom mapCell₁)
open PrTensor (SubBrTens BrTensCat CentralAlg CenteredBimod BimodCatB)
open TensorCat (foldMorphism swapMorphism objMap_swapMorphism_segalMorphism_zero
  objMap_swapMorphism_segalMorphism_one objMap_swapMorphism_foldMorphism)
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)
open PrTensor.BrTensPresentation (arrowsOver)

namespace BraidedDualizability.BrTensModel

section Naturality

variable {n : ℕ} {X : Canon.GammaSpace.{u} (n + 1)}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (φ : Bridge.ofGammaSpace X ⟶ A)

/-- A natural map commutes with the first components of pairs. -/
theorem comp_map_segalMorphism_zero :
    φ.app (2 : ℕ) ≫ A.map (SegalGamma.segalMorphism 2 0) = X.pairFst ≫ φ.app (1 : ℕ) :=
  (φ.naturality _).symm.trans (congrArg (fun g => X.levels.map g ≫ φ.app (1 : ℕ))
    (Bridge.toCanonGamma_map_segalMorphism 2 0))

/-- A natural map commutes with the second components of pairs. -/
theorem comp_map_segalMorphism_one :
    φ.app (2 : ℕ) ≫ A.map (SegalGamma.segalMorphism 2 1) = X.pairSnd ≫ φ.app (1 : ℕ) :=
  (φ.naturality _).symm.trans (congrArg (fun g => X.levels.map g ≫ φ.app (1 : ℕ))
    (Bridge.toCanonGamma_map_segalMorphism 2 1))

/-- A natural map commutes with the products of pairs. -/
theorem comp_map_foldMorphism :
    φ.app (2 : ℕ) ≫ A.map foldMorphism = X.pairMul ≫ φ.app (1 : ℕ) :=
  (φ.naturality _).symm.trans (congrArg (fun g => X.levels.map g ≫ φ.app (1 : ℕ))
    Universe.toCanonGamma_map_foldMorphism)

/-- A natural map commutes with the exchanges of pairs. -/
theorem comp_map_swapMorphism :
    X.levelMap GridDiagram.swapMap ≫ φ.app (2 : ℕ) = φ.app (2 : ℕ) ≫ A.map swapMorphism :=
  (congrArg (fun g => X.levels.map g ≫ φ.app (2 : ℕ))
      Universe.toCanonGamma_map_swapMorphism).symm.trans
    (φ.naturality _)

/-- The components and the product of an exchanged pair are those of the pair, exchanged. -/
theorem objMap_pair_swapMap (x : (X.level 2).Object) :
    objMap X.pairFst (objMap (X.levelMap GridDiagram.swapMap) x) = objMap X.pairSnd x ∧
      objMap X.pairSnd (objMap (X.levelMap GridDiagram.swapMap) x) = objMap X.pairFst x ∧
        objMap X.pairMul (objMap (X.levelMap GridDiagram.swapMap) x) = objMap X.pairMul x := by
  have h₀ := objMap_swapMorphism_segalMorphism_zero (Bridge.ofGammaSpace X) x
  have h₁ := objMap_swapMorphism_segalMorphism_one (Bridge.ofGammaSpace X) x
  have h₂ := objMap_swapMorphism_foldMorphism (Bridge.ofGammaSpace X) x
  dsimp only [Bridge.ofGammaSpace, Functor.comp_map] at h₀ h₁ h₂
  rw [Bridge.toCanonGamma_map_segalMorphism, Bridge.toCanonGamma_map_segalMorphism,
    Universe.toCanonGamma_map_swapMorphism] at h₀ h₁
  rw [Universe.toCanonGamma_map_foldMorphism, Universe.toCanonGamma_map_swapMorphism] at h₂
  exact ⟨h₀, h₁, h₂⟩

end Naturality

section Exchange

variable {n : ℕ} {X : Canon.GammaSpace.{u} (n + 1)}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
  {φ₁ : X.level 1 ⟶ A.obj (1 : ℕ)} {φ₂ : X.level 2 ⟶ A.obj (2 : ℕ)}
  (e₁ : φ₂ ≫ A.map (SegalGamma.segalMorphism 2 0) = X.pairFst ≫ φ₁)
  (e₂ : φ₂ ≫ A.map (SegalGamma.segalMorphism 2 1) = X.pairSnd ≫ φ₁)
  (e₃ : φ₂ ≫ A.map foldMorphism = X.pairMul ≫ φ₁)
  (e₄ : X.levelMap GridDiagram.swapMap ≫ φ₂ = φ₂ ≫ A.map swapMorphism)
include e₁ e₂ e₃ e₄

/-- A strict morphism out of an exchanged pair gives an arrow of pairs out of the exchange of its
image, whose images are the arrows of its faces. -/
theorem exists_arrow_of_swapMap {t t' : (X.level 2).Object} {y₁ y₂ y₃ : (X.level 1).Object}
    (g₁ : objMap X.pairSnd t = y₁) (g₂ : objMap X.pairFst t = y₂) (g₃ : objMap X.pairMul t = y₃)
    (h₁ : objMap X.pairFst t' = y₁) (h₂ : objMap X.pairSnd t' = y₂)
    (h₃ : objMap X.pairMul t' = y₃) {F₁ : (Hom y₁ y₁).Object} {F₂ : (Hom y₂ y₂).Object}
    {F₃ : (Hom y₃ y₃).Object} (v : (Hom (objMap (X.levelMap GridDiagram.swapMap) t) t').Object)
    (c₁ : mapCell₁ X.pairFst v.1 = F₁.1) (c₂ : mapCell₁ X.pairSnd v.1 = F₂.1)
    (c₃ : mapCell₁ X.pairMul v.1 = F₃.1) :
    ∃ w : ((A.obj (2 : ℕ)).homSpace (objMap (A.map swapMorphism) (objMap φ₂ t))
        (objMap φ₂ t')).Obj,
      (∀ k k', objMap (homSpaceMapOfEq (A.map (SegalGamma.segalMorphism 2 0)) k k') w =
        objMap (homToMap φ₁ y₁ y₁) F₁) ∧
      (∀ k k', objMap (homSpaceMapOfEq (A.map (SegalGamma.segalMorphism 2 1)) k k') w =
        objMap (homToMap φ₁ y₂ y₂) F₂) ∧
      ∀ k k', objMap (homSpaceMapOfEq (A.map foldMorphism) k k') w =
        objMap (homToMap φ₁ y₃ y₃) F₃ := by
  obtain ⟨f₁, f₂, f₃⟩ := objMap_pair_swapMap t
  exact ⟨objMap (homSpaceMapOfEq φ₂
      (congrArg (fun f => objMap f t) e₄) rfl) (objMap (homTo _ _ _) v),
    fun _ _ => objMap_homSpaceMapOfEq_homTo_square e₁ (f₁.trans g₁) h₁
      _ rfl _ _ _ _ c₁,
    fun _ _ => objMap_homSpaceMapOfEq_homTo_square e₂ (f₂.trans g₂) h₂
      _ rfl _ _ _ _ c₂,
    fun _ _ => objMap_homSpaceMapOfEq_homTo_square e₃ (f₃.trans g₃) h₃
      _ rfl _ _ _ _ c₃⟩

end Exchange

variable {k : Type u} [Field k] {S : SubBrTens k} {X : Canon.GammaSpace.{u + 1} 4}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} {K : StrictCells4 S X}

section Slots

variable {φ₁ : X.level 1 ⟶ A.obj (1 : ℕ)} {φ₂ : X.level 2 ⟶ A.obj (2 : ℕ)}
  {α : X.level 2 ⟶ X.level 1} {π : A.obj (2 : ℕ) ⟶ A.obj (1 : ℕ)} (e : φ₂ ≫ π = α ≫ φ₁)
  {Y Z : S.Obj} {C D : S.One Y Z} {M N : S.Two C D} {s t : (X.level 2).Object}
  (a : objMap α s = K.obj Y) (b : objMap α t = K.obj Z) {u v : (Hom s t).Object}
  (c : objMap (strictFace α a b) u = K.one C) (d : objMap (strictFace α a b) v = K.one D)

include e in
/-- The squares of strict 1-morphisms, over the labels of their ends. -/
theorem labelSquareOne :
    (homToMap φ₂ s t ≫ homSpaceArrow (A.obj (2 : ℕ)) _ _) ≫ (curryMap π).app (op ⦋1⦌) =
      strictFace α a b ≫ homToMapOfEq φ₁ (K.mapsObj_labelObj φ₁ Y) (K.mapsObj_labelObj φ₁ Z) ≫
        homSpaceArrow (A.obj (1 : ℕ)) (K.labelObj φ₁ Y) (K.labelObj φ₁ Z) :=
  strictSquareOfEq e a b (K.mapsObj_labelObj φ₁ Y) (K.mapsObj_labelObj φ₁ Z)

include e in
/-- The squares of strict 2-morphisms, over the labels of their ends. -/
theorem labelSquareTwo :
    (homToMap (homToMap φ₂ s t ≫ homSpaceArrow (A.obj (2 : ℕ)) _ _) u v ≫
        homSpaceArrow ((A.obj (2 : ℕ)).curry _⦋1⦌) _ _) ≫
        (curryMap ((curryMap π).app (op ⦋1⦌))).app (op ⦋1⦌) =
      strictFace (strictFace α a b) c d ≫
        homToMapOfEq (homToMapOfEq φ₁ (K.mapsObj_labelObj φ₁ Y) (K.mapsObj_labelObj φ₁ Z))
            (K.mapsObj_labelOne φ₁ C) (K.mapsObj_labelOne φ₁ D) ≫
          arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) (K.labelObj φ₁ Y) (K.labelObj φ₁ Z))
            (K.labelOne φ₁ C) (K.labelOne φ₁ D) :=
  strictOverSquareOfEq (labelSquareOne e a b) c d (K.mapsObj_labelOne φ₁ C)
    (K.mapsObj_labelOne φ₁ D)

variable {p q : (Hom u v).Object} (m : objMap (strictFace (strictFace α a b) c d) p = K.two M)
  (n : objMap (strictFace (strictFace α a b) c d) q = K.two N)

include e in
/-- The squares of strict 3-morphisms, over the labels of their ends. -/
theorem labelSquareThree :
    (homToMap (homToMap (homToMap φ₂ s t ≫ homSpaceArrow (A.obj (2 : ℕ)) _ _) u v ≫
        homSpaceArrow ((A.obj (2 : ℕ)).curry _⦋1⦌) _ _) p q ≫
        homSpaceArrow (((A.obj (2 : ℕ)).curry _⦋1⦌).curry _⦋1⦌) _ _) ≫
        (curryMap ((curryMap ((curryMap π).app (op ⦋1⦌))).app (op ⦋1⦌))).app (op ⦋1⦌) =
      strictFace (strictFace (strictFace α a b) c d) m n ≫
        homToMapOfEq (homToMapOfEq (homToMapOfEq φ₁ (K.mapsObj_labelObj φ₁ Y)
            (K.mapsObj_labelObj φ₁ Z)) (K.mapsObj_labelOne φ₁ C) (K.mapsObj_labelOne φ₁ D))
            (K.mapsObj_labelTwo φ₁ M) (K.mapsObj_labelTwo φ₁ N) ≫
          arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) (K.labelObj φ₁ Y)
            (K.labelObj φ₁ Z)) (K.labelOne φ₁ C) (K.labelOne φ₁ D))
              (K.labelTwo φ₁ M) (K.labelTwo φ₁ N) :=
  strictOverSquareOfEq (labelSquareTwo e a b c d) m n (K.mapsObj_labelTwo φ₁ M)
    (K.mapsObj_labelTwo φ₁ N)

end Slots

section Clauses

variable {φ₁ : X.level 1 ⟶ A.obj (1 : ℕ)} {φ₂ : X.level 2 ⟶ A.obj (2 : ℕ)}
  (e₁ : φ₂ ≫ A.map (SegalGamma.segalMorphism 2 0) = X.pairFst ≫ φ₁)
  (e₂ : φ₂ ≫ A.map (SegalGamma.segalMorphism 2 1) = X.pairSnd ≫ φ₁)
  (e₃ : φ₂ ≫ A.map foldMorphism = X.pairMul ≫ φ₁)
include e₁ e₂ e₃

/-- Along maps commuting with pairs, strict products make the labels of centered bimodule categories
multiply by the Deligne–Kelly product in the spaces of all 1-morphisms. -/
theorem StrictCells4.Products.isSymmetricTensorFamily_labelOne (P : K.Products)
    (hA : IsSymmetricMonoidal A)
    {Y Z Y' Z' YY ZZ : S.Obj} (PY : BrTensCat.Product Y.1 Y'.1 YY.1)
    (PZ : BrTensCat.Product Z.1 Z'.1 ZZ.1) :
    TensorCat.IsSymmetricTensorFamily (A ⋙ arrowsFunctor 3)
      (T := Σ p : S.One Y Z × S.One Y' Z' × S.One YY ZZ,
        CentralAlg.Product p.1.1 p.2.1.1 PY PZ p.2.2.1)
      (S := fun τ τ' => Σ s : S.Two τ.1.1 τ'.1.1 × S.Two τ.1.2.1 τ'.1.2.1 ×
        S.Two τ.1.2.2 τ'.1.2.2, CenteredBimod.Product s.1.1 s.2.1.1 τ.2 τ'.2 s.2.2.1)
      (B := PEmpty.{1}) PEmpty.elim PEmpty.elim
      (fun τ => objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (K.labelOne φ₁ τ.1.1))
      (fun τ => objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (K.labelOne φ₁ τ.1.2.1))
      (fun τ => objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (K.labelOne φ₁ τ.1.2.2))
      (fun s => objMap (homSpaceMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _)
        (K.labelTwo φ₁ s.1.1))
      (fun s => objMap (homSpaceMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _)
        (K.labelTwo φ₁ s.1.2.1))
      (fun s => objMap (homSpaceMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _)
        (K.labelTwo φ₁ s.1.2.2))
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim) := by
  have a := P.faces_objProd PY
  have b := P.faces_objProd PZ
  exact isSymmetricTensorFamily_arrows
    (R := fun p : S.One Y Z × S.One Y' Z' × S.One YY ZZ =>
      CentralAlg.Product p.1.1 p.2.1.1 PY PZ p.2.2.1)
    (S := fun τ τ' => Σ s : S.Two τ.1.1 τ'.1.1 × S.Two τ.1.2.1 τ'.1.2.1 ×
      S.Two τ.1.2.2 τ'.1.2.2, CenteredBimod.Product s.1.1 s.2.1.1 τ.2 τ'.2 s.2.2.1)
    (x₁ := K.labelObj φ₁ Y) (y₁ := K.labelObj φ₁ Z) (x₂ := K.labelObj φ₁ Y')
    (y₂ := K.labelObj φ₁ Z') (x₃ := K.labelObj φ₁ YY) (y₃ := K.labelObj φ₁ ZZ)
    (L₁ := @StrictCells4.labelOne _ _ _ _ _ K φ₁ Y Z)
    (L₂ := @StrictCells4.labelOne _ _ _ _ _ K φ₁ Y' Z')
    (L₃ := @StrictCells4.labelOne _ _ _ _ _ K φ₁ YY ZZ)
    (M₁ := @StrictCells4.labelTwo _ _ _ _ _ K φ₁ Y Z)
    (M₂ := @StrictCells4.labelTwo _ _ _ _ _ K φ₁ Y' Z')
    (M₃ := @StrictCells4.labelTwo _ _ _ _ _ K φ₁ YY ZZ)
    (a₁ := @StrictCells4.one _ _ _ _ K Y Z) (a₂ := @StrictCells4.one _ _ _ _ K Y' Z')
    (a₃ := @StrictCells4.one _ _ _ _ K YY ZZ)
    (m₁ := @StrictCells4.two _ _ _ _ K Y Z) (m₂ := @StrictCells4.two _ _ _ _ K Y' Z')
    (m₃ := @StrictCells4.two _ _ _ _ K YY ZZ)
    (q₁ := fun s => s.1.1) (q₂ := fun s => s.1.2.1) (q₃ := fun s => s.1.2.2) hA
    (labelSquareOne e₁ a.1 b.1) (labelSquareOne e₂ a.2.1 b.2.1) (labelSquareOne e₃ a.2.2 b.2.2)
    (K.mapsObj_labelOne φ₁) (K.mapsObj_labelOne φ₁) (K.mapsObj_labelOne φ₁) (K.mapsObj_labelTwo φ₁)
    (K.mapsObj_labelTwo φ₁) (K.mapsObj_labelTwo φ₁)
    (fun τ => P.oneProd τ.2)
    (fun τ => objMap_strictFace _ _ _ _ _ (P.faces_oneProd τ.2).1)
    (fun τ => objMap_strictFace _ _ _ _ _ (P.faces_oneProd τ.2).2.1)
    (fun τ => objMap_strictFace _ _ _ _ _ (P.faces_oneProd τ.2).2.2)
    (fun {τ τ'} s => ⟨P.twoProd s.2, mapCell₁_strictFace _ _ (P.faces_twoProd s.2).1,
      mapCell₁_strictFace _ _ (P.faces_twoProd s.2).2.1,
      mapCell₁_strictFace _ _ (P.faces_twoProd s.2).2.2⟩)

/-- Along maps commuting with pairs, strict products make the labels of functors multiply by the
Deligne–Kelly product in the spaces of all 2-morphisms. -/
theorem StrictCells4.Products.isSymmetricTensorFamily_labelTwo (P : K.Products)
    (hA : IsSymmetricMonoidal A)
    {Y Z Y' Z' YY ZZ : S.Obj} {C D : S.One Y Z} {C' D' : S.One Y' Z'}
    {PY : BrTensCat.Product Y.1 Y'.1 YY.1} {PZ : BrTensCat.Product Z.1 Z'.1 ZZ.1}
    {CC DD : S.One YY ZZ} (PC : CentralAlg.Product C.1 C'.1 PY PZ CC.1)
    (PD : CentralAlg.Product D.1 D'.1 PY PZ DD.1) :
    TensorCat.IsSymmetricTensorFamily (A ⋙ arrowsFunctor 3 ⋙ arrowsFunctor 2)
      (T := Σ p : S.Two C D × S.Two C' D' × S.Two CC DD,
        CenteredBimod.Product p.1.1 p.2.1.1 PC PD p.2.2.1)
      (S := fun τ τ' => {s : S.Three τ.1.1 τ'.1.1 × S.Three τ.1.2.1 τ'.1.2.1 ×
        S.Three τ.1.2.2 τ'.1.2.2 //
          BimodCatB.IsProductFunctor τ.2.toExternalProduct τ'.2.toExternalProduct s.1.1.toHom
            s.2.1.1.toHom s.2.2.1.toHom})
      (B := PEmpty.{1}) PEmpty.elim PEmpty.elim
      (fun τ => objMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _)
        (K.labelTwo φ₁ τ.1.1))
      (fun τ => objMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _)
        (K.labelTwo φ₁ τ.1.2.1))
      (fun τ => objMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _)
        (K.labelTwo φ₁ τ.1.2.2))
      (fun s => objMap (homSpaceMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
        (K.labelThree φ₁ s.1.1))
      (fun s => objMap (homSpaceMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
        (K.labelThree φ₁ s.1.2.1))
      (fun s => objMap (homSpaceMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
        (K.labelThree φ₁ s.1.2.2))
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim) := by
  have a := P.faces_objProd PY
  have b := P.faces_objProd PZ
  have c := P.faces_oneProd PC
  have d := P.faces_oneProd PD
  exact isSymmetricTensorFamily_arrowsTwo
    (R := fun p : S.Two C D × S.Two C' D' × S.Two CC DD =>
      CenteredBimod.Product p.1.1 p.2.1.1 PC PD p.2.2.1)
    (S := fun τ τ' => {s : S.Three τ.1.1 τ'.1.1 × S.Three τ.1.2.1 τ'.1.2.1 ×
      S.Three τ.1.2.2 τ'.1.2.2 //
        BimodCatB.IsProductFunctor τ.2.toExternalProduct τ'.2.toExternalProduct s.1.1.toHom
          s.2.1.1.toHom s.2.2.1.toHom})
    (χ₁ := homSpaceArrow (A.obj (1 : ℕ)) (K.labelObj φ₁ Y) (K.labelObj φ₁ Z))
    (χ₂ := homSpaceArrow (A.obj (1 : ℕ)) (K.labelObj φ₁ Y') (K.labelObj φ₁ Z'))
    (χ₃ := homSpaceArrow (A.obj (1 : ℕ)) (K.labelObj φ₁ YY) (K.labelObj φ₁ ZZ))
    (x₁ := K.labelOne φ₁ C) (y₁ := K.labelOne φ₁ D) (x₂ := K.labelOne φ₁ C')
    (y₂ := K.labelOne φ₁ D') (x₃ := K.labelOne φ₁ CC) (y₃ := K.labelOne φ₁ DD)
    (L₁ := @StrictCells4.labelTwo _ _ _ _ _ K φ₁ _ _ C D)
    (L₂ := @StrictCells4.labelTwo _ _ _ _ _ K φ₁ _ _ C' D')
    (L₃ := @StrictCells4.labelTwo _ _ _ _ _ K φ₁ _ _ CC DD)
    (M₁ := @StrictCells4.labelThree _ _ _ _ _ K φ₁ _ _ C D)
    (M₂ := @StrictCells4.labelThree _ _ _ _ _ K φ₁ _ _ C' D')
    (M₃ := @StrictCells4.labelThree _ _ _ _ _ K φ₁ _ _ CC DD)
    (a₁ := @StrictCells4.two _ _ _ _ K _ _ C D) (a₂ := @StrictCells4.two _ _ _ _ K _ _ C' D')
    (a₃ := @StrictCells4.two _ _ _ _ K _ _ CC DD)
    (m₁ := @StrictCells4.three _ _ _ _ K _ _ C D) (m₂ := @StrictCells4.three _ _ _ _ K _ _ C' D')
    (m₃ := @StrictCells4.three _ _ _ _ K _ _ CC DD)
    (q₁ := fun s => s.1.1) (q₂ := fun s => s.1.2.1) (q₃ := fun s => s.1.2.2) hA
    (labelSquareTwo e₁ a.1 b.1 (objMap_strictFace _ _ _ _ _ c.1) (objMap_strictFace _ _ _ _ _ d.1))
    (labelSquareTwo e₂ a.2.1 b.2.1 (objMap_strictFace _ _ _ _ _ c.2.1)
      (objMap_strictFace _ _ _ _ _ d.2.1))
    (labelSquareTwo e₃ a.2.2 b.2.2 (objMap_strictFace _ _ _ _ _ c.2.2)
      (objMap_strictFace _ _ _ _ _ d.2.2))
    (K.mapsObj_labelTwo φ₁) (K.mapsObj_labelTwo φ₁) (K.mapsObj_labelTwo φ₁)
    (K.mapsObj_labelThree φ₁) (K.mapsObj_labelThree φ₁) (K.mapsObj_labelThree φ₁)
    (fun τ => P.twoProd τ.2)
    (fun τ => objMap_strictFace _ _ _ _ _ (mapCell₁_strictFace _ _ (P.faces_twoProd τ.2).1))
    (fun τ => objMap_strictFace _ _ _ _ _ (mapCell₁_strictFace _ _ (P.faces_twoProd τ.2).2.1))
    (fun τ => objMap_strictFace _ _ _ _ _ (mapCell₁_strictFace _ _ (P.faces_twoProd τ.2).2.2))
    (fun {τ τ'} s => s.2.elim fun e he => ⟨P.threeProd e he,
      mapCell₁_strictFace₂ _ _ (P.faces_threeProd e he).1,
      mapCell₁_strictFace₂ _ _ (P.faces_threeProd e he).2.1,
      mapCell₁_strictFace₂ _ _ (P.faces_threeProd e he).2.2⟩)

/-- Along maps commuting with pairs, strict products make the labels of transformations multiply
by the Deligne–Kelly product in the spaces of all 3-morphisms. -/
theorem StrictCells4.Products.isSymmetricTensorFamily_labelThree (P : K.Products)
    (hA : IsSymmetricMonoidal A)
    {Y Z Y' Z' YY ZZ : S.Obj} {C D : S.One Y Z} {C' D' : S.One Y' Z'}
    {PY : BrTensCat.Product Y.1 Y'.1 YY.1} {PZ : BrTensCat.Product Z.1 Z'.1 ZZ.1}
    {CC DD : S.One YY ZZ} {PC : CentralAlg.Product C.1 C'.1 PY PZ CC.1}
    {PD : CentralAlg.Product D.1 D'.1 PY PZ DD.1} {M N : S.Two C D} {M' N' : S.Two C' D'}
    {Q R : S.Two CC DD} (E : CenteredBimod.Product M.1 M'.1 PC PD Q.1)
    (E' : CenteredBimod.Product N.1 N'.1 PC PD R.1) :
    TensorCat.IsSymmetricTensorFamily (A ⋙ arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1)
      (T := Σ p : S.Three M N × S.Three M' N' × S.Three Q R,
        {e : BimodCatB.ProductComparison E.toExternalProduct E'.toExternalProduct p.1.1.toHom
            p.2.1.1.toHom p.2.2.1.toHom //
          BimodCatB.IsProductVia E.toExternalProduct E'.toExternalProduct p.1.1.toHom
            p.2.1.1.toHom p.2.2.1.toHom e})
      (S := fun τ τ' => {s : (τ.1.1.1 ⟶ τ'.1.1.1) × (τ.1.2.1.1 ⟶ τ'.1.2.1.1) ×
        (τ.1.2.2.1 ⟶ τ'.1.2.2.1) //
          BimodCatB.IsProductTransformation E.toExternalProduct E'.toExternalProduct
            (F := τ.1.1.1.toHom) (F' := τ'.1.1.1.toHom) (G := τ.1.2.1.1.toHom)
            (G' := τ'.1.2.1.1.toHom) (H := τ.1.2.2.1.toHom) (H' := τ'.1.2.2.1.toHom)
            τ.2.1 τ'.2.1 s.1 s.2.1 s.2.2})
      (B := PEmpty.{1}) PEmpty.elim PEmpty.elim
      (fun τ => objMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
            (K.labelThree φ₁ τ.1.1))
      (fun τ => objMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
            (K.labelThree φ₁ τ.1.2.1))
      (fun τ => objMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
            (K.labelThree φ₁ τ.1.2.2))
      (fun s => objMap (homSpaceMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _)
            _ _) _ _) _ _) (K.labelFour φ₁ s.1.1))
      (fun s => objMap (homSpaceMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _)
            _ _) _ _) _ _) (K.labelFour φ₁ s.1.2.1))
      (fun s => objMap (homSpaceMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _)
            _ _) _ _) _ _) (K.labelFour φ₁ s.1.2.2))
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim) := by
  have a := P.faces_objProd PY
  have b := P.faces_objProd PZ
  have c := P.faces_oneProd PC
  have d := P.faces_oneProd PD
  have e := P.faces_twoProd E
  have e' := P.faces_twoProd E'
  exact isSymmetricTensorFamily_arrowsThree
    (R := fun p : S.Three M N × S.Three M' N' × S.Three Q R =>
      {e : BimodCatB.ProductComparison E.toExternalProduct E'.toExternalProduct p.1.1.toHom
          p.2.1.1.toHom p.2.2.1.toHom //
        BimodCatB.IsProductVia E.toExternalProduct E'.toExternalProduct p.1.1.toHom
          p.2.1.1.toHom p.2.2.1.toHom e})
    (S := fun τ τ' => {s : (τ.1.1.1 ⟶ τ'.1.1.1) × (τ.1.2.1.1 ⟶ τ'.1.2.1.1) ×
      (τ.1.2.2.1 ⟶ τ'.1.2.2.1) //
        BimodCatB.IsProductTransformation E.toExternalProduct E'.toExternalProduct
          (F := τ.1.1.1.toHom) (F' := τ'.1.1.1.toHom) (G := τ.1.2.1.1.toHom)
          (G' := τ'.1.2.1.1.toHom) (H := τ.1.2.2.1.toHom) (H' := τ'.1.2.2.1.toHom)
          τ.2.1 τ'.2.1 s.1 s.2.1 s.2.2})
    (χ₁ := arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) (K.labelObj φ₁ Y) (K.labelObj φ₁ Z))
      (K.labelOne φ₁ C) (K.labelOne φ₁ D))
    (χ₂ := arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) (K.labelObj φ₁ Y') (K.labelObj φ₁ Z'))
      (K.labelOne φ₁ C') (K.labelOne φ₁ D'))
    (χ₃ := arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) (K.labelObj φ₁ YY) (K.labelObj φ₁ ZZ))
      (K.labelOne φ₁ CC) (K.labelOne φ₁ DD))
    (x₁ := K.labelTwo φ₁ M) (y₁ := K.labelTwo φ₁ N) (x₂ := K.labelTwo φ₁ M')
    (y₂ := K.labelTwo φ₁ N') (x₃ := K.labelTwo φ₁ Q) (y₃ := K.labelTwo φ₁ R)
    (L₁ := @StrictCells4.labelThree _ _ _ _ _ K φ₁ _ _ C D M N)
    (L₂ := @StrictCells4.labelThree _ _ _ _ _ K φ₁ _ _ C' D' M' N')
    (L₃ := @StrictCells4.labelThree _ _ _ _ _ K φ₁ _ _ CC DD Q R)
    (M₁ := @StrictCells4.labelFour _ _ _ _ _ K φ₁ _ _ C D M N)
    (M₂ := @StrictCells4.labelFour _ _ _ _ _ K φ₁ _ _ C' D' M' N')
    (M₃ := @StrictCells4.labelFour _ _ _ _ _ K φ₁ _ _ CC DD Q R)
    (a₁ := @StrictCells4.three _ _ _ _ K _ _ C D M N)
    (a₂ := @StrictCells4.three _ _ _ _ K _ _ C' D' M' N')
    (a₃ := @StrictCells4.three _ _ _ _ K _ _ CC DD Q R)
    (m₁ := @StrictCells4.four _ _ _ _ K _ _ C D M N)
    (m₂ := @StrictCells4.four _ _ _ _ K _ _ C' D' M' N')
    (m₃ := @StrictCells4.four _ _ _ _ K _ _ CC DD Q R)
    (q₁ := fun s => s.1.1) (q₂ := fun s => s.1.2.1) (q₃ := fun s => s.1.2.2) hA
    (labelSquareThree e₁ a.1 b.1 (objMap_strictFace _ _ _ _ _ c.1)
      (objMap_strictFace _ _ _ _ _ d.1)
      (objMap_strictFace _ _ _ _ _ (mapCell₁_strictFace _ _ e.1))
      (objMap_strictFace _ _ _ _ _ (mapCell₁_strictFace _ _ e'.1)))
    (labelSquareThree e₂ a.2.1 b.2.1 (objMap_strictFace _ _ _ _ _ c.2.1)
      (objMap_strictFace _ _ _ _ _ d.2.1)
      (objMap_strictFace _ _ _ _ _ (mapCell₁_strictFace _ _ e.2.1))
      (objMap_strictFace _ _ _ _ _ (mapCell₁_strictFace _ _ e'.2.1)))
    (labelSquareThree e₃ a.2.2 b.2.2 (objMap_strictFace _ _ _ _ _ c.2.2)
      (objMap_strictFace _ _ _ _ _ d.2.2)
      (objMap_strictFace _ _ _ _ _ (mapCell₁_strictFace _ _ e.2.2))
      (objMap_strictFace _ _ _ _ _ (mapCell₁_strictFace _ _ e'.2.2)))
    (K.mapsObj_labelThree φ₁) (K.mapsObj_labelThree φ₁) (K.mapsObj_labelThree φ₁)
    (K.mapsObj_labelFour φ₁) (K.mapsObj_labelFour φ₁) (K.mapsObj_labelFour φ₁)
    (fun τ => P.threeProd τ.2.1 τ.2.2)
    (fun τ => objMap_strictFace _ _ _ _ _
      (mapCell₁_strictFace₂ _ _ (P.faces_threeProd τ.2.1 τ.2.2).1))
    (fun τ => objMap_strictFace _ _ _ _ _
      (mapCell₁_strictFace₂ _ _ (P.faces_threeProd τ.2.1 τ.2.2).2.1))
    (fun τ => objMap_strictFace _ _ _ _ _
      (mapCell₁_strictFace₂ _ _ (P.faces_threeProd τ.2.1 τ.2.2).2.2))
    (fun {τ τ'} s => (P.exists_fourProd τ.2.1 τ'.2.1 s.1.1 s.1.2.1 s.1.2.2 s.2).imp fun ω hω =>
      ⟨mapCell₁_strictFace₃ _ _ hω.1,
        mapCell₁_strictFace₃ _ _ hω.2.1,
        mapCell₁_strictFace₃ _ _ hω.2.2⟩)

/-- Along maps commuting with pairs and with their exchange, strict products make all labels
multiply by the Deligne–Kelly product, symmetrically. -/
theorem StrictCells4.Products.matchesProduct_of_squares (P : K.Products)
    (e₄ : X.levelMap GridDiagram.swapMap ≫ φ₂ = φ₂ ≫ A.map swapMorphism)
    (hA : IsSymmetricMonoidal A)
    (hid : ∀ Z : S.Obj, IsEquivalentObj _
      (K.labelOne φ₁ ⟨CentralAlg.regular Z.1, S.one_regular Z.2⟩)
      ((A.obj (1 : ℕ)).idHom (K.labelObj φ₁ Z))) :
    -- The label families are atoms, so that the clauses are instances of the stated ones.
    PrTensor.BrTensPresentation.MatchesProduct S A (K.labelObj φ₁)
      (one := @StrictCells4.labelOne _ _ _ _ _ K φ₁) (two := @StrictCells4.labelTwo _ _ _ _ _ K φ₁)
      (three := @StrictCells4.labelThree _ _ _ _ _ K φ₁)
      (four := @StrictCells4.labelFour _ _ _ _ _ K φ₁) := by
  refine ⟨?_, fun PY PZ => P.isSymmetricTensorFamily_labelOne e₁ e₂ e₃ hA PY PZ,
    fun PC PD => P.isSymmetricTensorFamily_labelTwo e₁ e₂ e₃ hA PC PD,
    fun E E' => P.isSymmetricTensorFamily_labelThree e₁ e₂ e₃ hA E E'⟩
  refine isSymmetricTensorFamily_of_images hA (fun τ => objMap φ₂ (P.objProd τ.2))
    (fun τ => (congrArg (fun f => objMap f (P.objProd τ.2)) e₁).trans
      (congrArg (objMap φ₁) (P.faces_objProd τ.2).1))
    (fun τ => (congrArg (fun f => objMap f (P.objProd τ.2)) e₂).trans
      (congrArg (objMap φ₁) (P.faces_objProd τ.2).2.1))
    (fun τ => (congrArg (fun f => objMap f (P.objProd τ.2)) e₃).trans
      (congrArg (objMap φ₁) (P.faces_objProd τ.2).2.2))
    (fun {τ τ'} s => ?_) (fun β => ?_)
  · exact ⟨objMap (homToMap φ₂ _ _) (P.oneProd s.2),
      congrArg _ (objMap_homSpaceMapOfEq_homTo_square e₁ (P.faces_objProd τ.2).1
        (P.faces_objProd τ'.2).1 rfl rfl _ _ _ _ (P.faces_oneProd s.2).1),
      congrArg _ (objMap_homSpaceMapOfEq_homTo_square e₂ (P.faces_objProd τ.2).2.1
        (P.faces_objProd τ'.2).2.1 rfl rfl _ _ _ _ (P.faces_oneProd s.2).2.1),
      congrArg _ (objMap_homSpaceMapOfEq_homTo_square e₃ (P.faces_objProd τ.2).2.2
        (P.faces_objProd τ'.2).2.2 rfl rfl _ _ _ _ (P.faces_oneProd s.2).2.2)⟩
  · refine (P.exists_flip β.2.2.2.down).elim fun v hv => ?_
    refine (exists_arrow_of_swapMap e₁ e₂ e₃ e₄ (P.faces_objProd β.2.1).2.1
      (P.faces_objProd β.2.1).1 (P.faces_objProd β.2.1).2.2 (P.faces_objProd β.2.2.1).1
      (P.faces_objProd β.2.2.1).2.1 (P.faces_objProd β.2.2.1).2.2 v hv.1 hv.2.1 hv.2.2).imp
        fun w hw => ?_
    exact ⟨(congrArg _ (hw.1 _ _)).trans (hoCat.homMk_eq_of_isEquivalentObj (hid _)),
      (congrArg _ (hw.2.1 _ _)).trans (hoCat.homMk_eq_of_isEquivalentObj (hid _)),
      (congrArg _ (hw.2.2 _ _)).trans (hoCat.homMk_eq_of_isEquivalentObj (hid _))⟩

end Clauses

/-- Along a natural map to a symmetric monoidal functor, strict products of cells make the labels
multiply by the Deligne–Kelly product, the exchange of factors being the symmetry. -/
theorem StrictCells4.Products.matchesProduct (P : K.Products)
    (φ : Bridge.ofGammaSpace X ⟶ A) (hA : IsSymmetricMonoidal A)
    (hid : ∀ Z : S.Obj, IsEquivalentObj _
      (K.labelOne (φ.app (1 : ℕ)) ⟨CentralAlg.regular Z.1, S.one_regular Z.2⟩)
      ((A.obj (1 : ℕ)).idHom (K.labelObj (φ.app (1 : ℕ)) Z))) :
    PrTensor.BrTensPresentation.MatchesProduct S A (K.labelObj (φ.app (1 : ℕ)))
      (one := @StrictCells4.labelOne _ _ _ _ _ K (φ.app (1 : ℕ)))
      (two := @StrictCells4.labelTwo _ _ _ _ _ K (φ.app (1 : ℕ)))
      (three := @StrictCells4.labelThree _ _ _ _ _ K (φ.app (1 : ℕ)))
      (four := @StrictCells4.labelFour _ _ _ _ _ K (φ.app (1 : ℕ))) :=
  P.matchesProduct_of_squares (comp_map_segalMorphism_zero φ) (comp_map_segalMorphism_one φ)
    (comp_map_foldMorphism φ) (comp_map_swapMorphism φ) hA hid

end BraidedDualizability.BrTensModel

end
