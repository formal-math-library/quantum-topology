/-
The symmetric family of Deligne products in a diagram with cells of finite tensor categories.
-/
import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.BimoduleProduct
import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.Symmetry
import Canon.HigherCat.NFold.Witnesses.CompleteObjects

/-!
# Symmetry of the Deligne product in a model

In a complete diagram on `Γ × (Δ^op)^3` with cells of finite tensor categories and of their
bimodule categories, pairs of Deligne products that commute with the exchange of the two points,
and morphisms between these pairs for Deligne products of bimodule categories, make the
symmetric family of monoidal products that `TensorCat.TCPresentation` asks for.

* `homClass_eq_idHom`: a strict morphism in the path component of the identity
  has the class of the identity arrow;
* `isSymmetricTensorFamily_of_cells`: the family.
-/


noncomputable section

universe u

open CategoryTheory Simplicial Opposite
open Canon.MultiSimplicialSpace (mapCell₁)

namespace FusionFieldTheory.ZeroUniverse

open HigherCat HigherCat.Bridge

open NUpleSimplicialSpace

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- In a complete space a strict morphism in the path component of the identity morphism has
the class of the identity arrow. -/
theorem homClass_eq_idHom (hX : IsCompleteNFoldSegal X) {x : X.Obj}
    {v : (Canon.MultiSimplicialSpace.Hom x x).Object}
    (h : SSet.π₀.mk (Canon.MultiSimplicialSpace.identity x) = SSet.π₀.mk v) :
    homClass v = hoCat.homMk (X.idHom x) := by
  refine homClass_eq_homMk
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hX x x) _ _).2 ?_)
  rw [← objMap_homTo_identity x]
  exact (congrArg (SSet.mapπ₀ ((homTo X x x).app (op (zeroIndex n)))) h).symm

/-- A strict morphism moves along an equality of its source without change of its cell. -/
theorem exists_hom_of_eq {x x' y : X.Obj} (hx : x = x')
    (v : (Canon.MultiSimplicialSpace.Hom x' y).Object) :
    ∃ w : (Canon.MultiSimplicialSpace.Hom x y).Object, w.1 = v.1 := by
  subst hx
  exact ⟨v, rfl⟩

end FusionFieldTheory.ZeroUniverse

namespace FusionFieldTheory.ZeroUniverse

open TensorCat

open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (Hom identity)

variable {k : Type} [Field k] {X : Canon.GammaSpace.{0} 3} (cells : Canon.TensorMoritaCells k X)

/-- A morphism from an exchanged pair whose components and product are regular bimodule
categories moves to the exchanged object, and its components and product have the classes of
identity arrows. -/
theorem exists_exchange_cells (hX : IsCompleteNFoldSegal ((ofGammaSpace X).obj (1 : ℕ)))
    (hid : ∀ C : Canon.FiniteTensorCat.{0, 0, 1} k, SSet.π₀.mk (identity (cells.obj C)) =
      SSet.π₀.mk (cells.bimodule (Canon.FiniteTensorCat.regularBimodule k C)))
    {C D E : Canon.FiniteTensorCat.{0, 0, 1} k} {p p' q : (X.level 2).Object}
    (hp : Canon.MultiSimplicialSpace.Object.map (X.levelMap exchangePoints) p = p')
    (b : (Hom p' q).Object)
    (hb : mapCell₁ X.pairFst b.1 =
        (cells.bimodule (Canon.FiniteTensorCat.regularBimodule k D)).1 ∧
      mapCell₁ X.pairSnd b.1 =
          (cells.bimodule (Canon.FiniteTensorCat.regularBimodule k C)).1 ∧
        mapCell₁ X.pairMul b.1 =
          (cells.bimodule (Canon.FiniteTensorCat.regularBimodule k E)).1) :
    ∃ (v : (Hom (objMap ((ofGammaSpace X).map swapMorphism) p) q).Object)
      (v₁ : (Hom (cells.obj D) (cells.obj D)).Object)
      (v₂ : (Hom (cells.obj C) (cells.obj C)).Object)
      (v₃ : (Hom (cells.obj E) (cells.obj E)).Object),
      (mapCell₁ ((ofGammaSpace X).map (SegalGamma.segalMorphism 2 0)) v.1 = v₁.1 ∧
          homClass v₁ = hoCat.homMk (((ofGammaSpace X).obj (1 : ℕ)).idHom (cells.obj D))) ∧
        (mapCell₁ ((ofGammaSpace X).map (SegalGamma.segalMorphism 2 1)) v.1 = v₂.1 ∧
            homClass v₂ = hoCat.homMk (((ofGammaSpace X).obj (1 : ℕ)).idHom (cells.obj C))) ∧
          (mapCell₁ ((ofGammaSpace X).map foldMorphism) v.1 = v₃.1 ∧
            homClass v₃ = hoCat.homMk (((ofGammaSpace X).obj (1 : ℕ)).idHom (cells.obj E))) := by
  have hswap : objMap ((ofGammaSpace X).map swapMorphism) p = p' := by
    rw [ofGammaSpace_map_swapMorphism]
    exact hp
  obtain ⟨v, hv⟩ := exists_hom_of_eq hswap b
  obtain ⟨h₁, h₂, h₃⟩ := hb
  refine ⟨v, _, _, _, ⟨?_, homClass_eq_idHom hX (hid D)⟩, ⟨?_, homClass_eq_idHom hX (hid C)⟩,
    ?_, homClass_eq_idHom hX (hid E)⟩
  · rw [ofGammaSpace_map_segalMorphism_zero, hv]
    exact h₁
  · rw [ofGammaSpace_map_segalMorphism_one, hv]
    exact h₂
  · rw [ofGammaSpace_map_foldMorphism, hv]
    exact h₃

/-- Pairs of Deligne products of finite tensor categories that commute with the exchange of the
two points and morphisms of pairs for Deligne products of bimodule categories make the symmetric
family of Deligne products, when regular bimodule categories give identities up to a path and
the underlying space is complete. -/
theorem isSymmetricTensorFamily_of_cells
    (hS : IsSymmetricMonoidal (ofGammaSpace X))
    (hX : IsCompleteNFoldSegal ((ofGammaSpace X).obj (1 : ℕ)))
    (hid : ∀ C : Canon.FiniteTensorCat.{0, 0, 1} k, SSet.π₀.mk (identity (cells.obj C)) =
      SSet.π₀.mk (cells.bimodule (Canon.FiniteTensorCat.regularBimodule k C)))
    (objProd : ∀ ⦃C C' Q : Canon.FiniteTensorCat.{0, 0, 1} k⦄,
      Canon.FiniteTensorCat.ExternalProduct C C' Q → (X.level 2).Object)
    (hobj : ∀ {C C' Q : Canon.FiniteTensorCat.{0, 0, 1} k}
      (e : Canon.FiniteTensorCat.ExternalProduct C C' Q),
      Canon.MultiSimplicialSpace.Object.map X.pairFst (objProd e) = cells.obj C ∧
        Canon.MultiSimplicialSpace.Object.map X.pairSnd (objProd e) = cells.obj C' ∧
          Canon.MultiSimplicialSpace.Object.map X.pairMul (objProd e) = cells.obj Q)
    (hflip : ∀ {C C' Q : Canon.FiniteTensorCat.{0, 0, 1} k}
      (e : Canon.FiniteTensorCat.ExternalProduct C C' Q),
      Canon.MultiSimplicialSpace.Object.map (X.levelMap exchangePoints) (objProd e) =
        objProd (flipProduct e))
    (bimoduleProd : ∀ ⦃C C' Q D D' Q' : Canon.FiniteTensorCat.{0, 0, 1} k⦄
      ⦃eC : Canon.FiniteTensorCat.ExternalProduct C C' Q⦄
      ⦃eD : Canon.FiniteTensorCat.ExternalProduct D D' Q'⦄
      ⦃M : Canon.FiniteBimoduleCat.{0, 0, 1} k C.carrier D.carrier⦄
      ⦃M' : Canon.FiniteBimoduleCat.{0, 0, 1} k C'.carrier D'.carrier⦄
      ⦃R : Canon.FiniteBimoduleCat.{0, 0, 1} k Q.carrier Q'.carrier⦄,
      Canon.FiniteBimoduleCat.ExternalProduct eC eD M M' R →
        (Hom (objProd eC) (objProd eD)).Object)
    (hbim : ∀ {C C' Q D D' Q' : Canon.FiniteTensorCat.{0, 0, 1} k}
      {eC : Canon.FiniteTensorCat.ExternalProduct C C' Q}
      {eD : Canon.FiniteTensorCat.ExternalProduct D D' Q'}
      {M : Canon.FiniteBimoduleCat.{0, 0, 1} k C.carrier D.carrier}
      {M' : Canon.FiniteBimoduleCat.{0, 0, 1} k C'.carrier D'.carrier}
      {R : Canon.FiniteBimoduleCat.{0, 0, 1} k Q.carrier Q'.carrier}
      (e : Canon.FiniteBimoduleCat.ExternalProduct eC eD M M' R),
      mapCell₁ X.pairFst (bimoduleProd e).1 = (cells.bimodule M).1 ∧
        mapCell₁ X.pairSnd (bimoduleProd e).1 = (cells.bimodule M').1 ∧
          mapCell₁ X.pairMul (bimoduleProd e).1 = (cells.bimodule R).1) :
    IsSymmetricTensorFamily (ofGammaSpace X)
      (T := Σ C D E : FinTensorCat.{0, 0, 1} k, FinTensorCat.Product C D E)
      (S := fun τ τ' => Σ (M : FinBimodCat k τ.1 τ'.1) (N : FinBimodCat k τ.2.1 τ'.2.1)
        (Q : FinBimodCat k τ.2.2.1 τ'.2.2.1),
        FinBimodCat.ExternalProduct M N τ.2.2.2 τ'.2.2.2 Q)
      (B := Σ (C D E : FinTensorCat.{0, 0, 1} k) (T : FinTensorCat.Product C D E)
        (T' : FinTensorCat.Product D C E), PLift (T.IsFlip T'))
      (fun β => ⟨β.1, β.2.1, β.2.2.1, β.2.2.2.1⟩)
      (fun β => ⟨β.2.1, β.1, β.2.2.1, β.2.2.2.2.1⟩)
      (fun τ => cells.obj τ.1.toOther) (fun τ => cells.obj τ.2.1.toOther)
      (fun τ => cells.obj τ.2.2.1.toOther)
      (fun s => objMap (homTo _ _ _) (cells.bimodule s.1.toOther))
      (fun s => objMap (homTo _ _ _) (cells.bimodule s.2.1.toOther))
      (fun s => objMap (homTo _ _ _) (cells.bimodule s.2.2.1.toOther))
      (fun β => ((ofGammaSpace X).obj (1 : ℕ)).idHom (cells.obj β.2.1.toOther))
      (fun β => ((ofGammaSpace X).obj (1 : ℕ)).idHom (cells.obj β.1.toOther))
      (fun β => ((ofGammaSpace X).obj (1 : ℕ)).idHom (cells.obj β.2.2.1.toOther)) := by
  refine isSymmetricTensorFamily_of_strict hS (fun τ => objProd (productToOther τ.2.2.2))
    (fun τ => ?_) (fun τ => ?_) (fun τ => ?_) (fun {τ τ'} s => ?_) (fun β => ?_)
  · rw [ofGammaSpace_map_segalMorphism_zero]
    exact (hobj (productToOther τ.2.2.2)).1
  · rw [ofGammaSpace_map_segalMorphism_one]
    exact (hobj (productToOther τ.2.2.2)).2.1
  · rw [ofGammaSpace_map_foldMorphism]
    exact (hobj (productToOther τ.2.2.2)).2.2
  · obtain ⟨h₁, h₂, h₃⟩ := hbim (externalProductToOther s.2.2.2)
    refine ⟨bimoduleProd (externalProductToOther s.2.2.2), cells.bimodule s.1.toOther,
      cells.bimodule s.2.1.toOther, cells.bimodule s.2.2.1.toOther, ⟨?_, rfl⟩, ⟨?_, rfl⟩, ?_, rfl⟩
    · rw [ofGammaSpace_map_segalMorphism_zero]
      exact h₁
    · rw [ofGammaSpace_map_segalMorphism_one]
      exact h₂
    · rw [ofGammaSpace_map_foldMorphism]
      exact h₃
  · obtain ⟨e⟩ := exists_regularProduct_of_isFlip β.2.2.2.2.2.down
    exact exists_exchange_cells cells hX hid (hflip (productToOther β.2.2.2.1))
        (bimoduleProd e) (hbim e)

end FusionFieldTheory.ZeroUniverse

end
