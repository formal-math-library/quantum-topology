import Canon.PrTensor.Presentation.Proofs.TensPort.LabelTools
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.PrTensor.Presentation.Proofs.Model.Bridge.RegularProduct

/-!
# Symmetry of the product in a diagram with cells of tensor categories

Pairs of products of tensor categories which commute with the exchange of the two points, and
morphisms of pairs for products of bimodule categories, form the symmetric family of monoidal
products that `PrTensor.TensPresentation.MatchesProduct` asks for, in a complete space in which
the regular bimodule categories lie in the components of the identities.

## Main results

* `BraidedDualizability.TensModel.TensCells.isSymmetricTensorFamily_objects`
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite
open Canon.MultiSimplicialSpace (Hom identity mapCell₁)
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open PrTensor

namespace BraidedDualizability.TensModel.TensCells

open BrTensModel.Universe

variable {k : Type u} [Field k] {X : Canon.GammaSpace.{u + 1} 3}

/-- A morphism moves along an equality of its source without change of its cell. -/
theorem exists_hom_of_eq {n : ℕ} {Y : NUpleSimplicialSpace.{u + 1} (n + 1)} {x x' y : Y.Obj}
    (hx : x = x') (v : (Hom x' y).Object) : ∃ w : (Hom x y).Object, w.1 = v.1 := by
  subst hx
  exact ⟨v, rfl⟩

/-- In a complete space a morphism in the path component of the identity has the class of the
identity arrow. -/
theorem homClass_eq_idHom {n : ℕ} {Y : NUpleSimplicialSpace.{u + 1} (n + 1)}
    (hY : IsCompleteNFoldSegal Y) {x : Y.Obj} {v : (Hom x x).Object}
    (h : SSet.π₀.mk (identity x) = SSet.π₀.mk v) : homClass v = hoCat.homMk (Y.idHom x) := by
  refine homClass_eq_homMk
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hY x x) _ _).2 ?_)
  rw [← objMap_homTo_identity x]
  exact (congrArg (SSet.mapπ₀ ((homTo Y x x).app (op (zeroIndex n)))) h).symm

variable (A : TensCells k X)

/-- A morphism out of the image of a pair under the exchange, with regular bimodule categories as
its components and product, is one from the exchanged pair with the classes of identities. -/
theorem exists_exchange (hX : IsCompleteNFoldSegal ((ofGammaSpace X).obj (1 : ℕ)))
    (hid : ∀ C : TensCat k,
      SSet.π₀.mk (identity (A.obj C)) = SSet.π₀.mk (A.bimodule (BimodCatB.regular C)))
    {C D E : TensCat k} {p p' q : (X.level 2).Object}
    (hp : Canon.MultiSimplicialSpace.Object.map
      (X.levelMap BrTensModel.Universe.exchangePoints) p = p')
    (b : (Hom p' q).Object)
    (hb : mapCell₁ X.pairFst b.1 = (A.bimodule (BimodCatB.regular D)).1 ∧
      mapCell₁ X.pairSnd b.1 = (A.bimodule (BimodCatB.regular C)).1 ∧
        mapCell₁ X.pairMul b.1 = (A.bimodule (BimodCatB.regular E)).1) :
    ∃ (v : (Hom (objMap ((ofGammaSpace X).map TensorCat.swapMorphism) p) q).Object)
      (v₁ : (Hom (A.obj D) (A.obj D)).Object)
      (v₂ : (Hom (A.obj C) (A.obj C)).Object)
      (v₃ : (Hom (A.obj E) (A.obj E)).Object),
      (mapCell₁ ((ofGammaSpace X).map (HigherCat.SegalGamma.segalMorphism 2 0)) v.1 = v₁.1 ∧
          homClass v₁ = hoCat.homMk (((ofGammaSpace X).obj (1 : ℕ)).idHom (A.obj D))) ∧
        (mapCell₁ ((ofGammaSpace X).map (HigherCat.SegalGamma.segalMorphism 2 1)) v.1 = v₂.1 ∧
            homClass v₂ = hoCat.homMk (((ofGammaSpace X).obj (1 : ℕ)).idHom (A.obj C))) ∧
          (mapCell₁ ((ofGammaSpace X).map TensorCat.foldMorphism) v.1 = v₃.1 ∧
            homClass v₃ = hoCat.homMk (((ofGammaSpace X).obj (1 : ℕ)).idHom (A.obj E))) := by
  have hs : objMap ((ofGammaSpace X).map TensorCat.swapMorphism) p = p' := by
    rw [ofGammaSpace_map_swapMorphism]
    exact hp
  obtain ⟨v, hv⟩ := exists_hom_of_eq hs b
  obtain ⟨h₁, h₂, h₃⟩ := hb
  refine ⟨v, _, _, _, ⟨?_, homClass_eq_idHom hX (hid D)⟩, ⟨?_, homClass_eq_idHom hX (hid C)⟩,
    ?_, homClass_eq_idHom hX (hid E)⟩
  · rw [ofGammaSpace_map_segalMorphism_zero, hv]
    exact h₁
  · rw [ofGammaSpace_map_segalMorphism_one, hv]
    exact h₂
  · rw [ofGammaSpace_map_foldMorphism, hv]
    exact h₃

/-- Products of tensor categories and of bimodule categories give one symmetric family of
monoidal products, the symmetry exchanging the factors. -/
theorem isSymmetricTensorFamily_objects (products : A.ProductCells)
    (hS : IsSymmetricMonoidal (ofGammaSpace X))
    (hX : IsCompleteNFoldSegal ((ofGammaSpace X).obj (1 : ℕ)))
    (hid : ∀ C : TensCat k,
      SSet.π₀.mk (identity (A.obj C)) = SSet.π₀.mk (A.bimodule (BimodCatB.regular C)))
    (hswap : ∀ {C C' Q : TensCat k} (T : TensCat.Product C C' Q),
      Canon.MultiSimplicialSpace.Object.map (X.levelMap swapPoints) (products.objProd T) =
        products.objProd (productFlip T)) :
    TensorCat.IsSymmetricTensorFamily (ofGammaSpace X)
      (T := Σ p : TensCat k × TensCat k × TensCat k, TensCat.Product p.1 p.2.1 p.2.2)
      (S := fun τ τ' => Σ s : BimodCatB τ.1.1 τ'.1.1 × BimodCatB τ.1.2.1 τ'.1.2.1 ×
        BimodCatB τ.1.2.2 τ'.1.2.2, BimodCatB.ExternalProduct s.1 s.2.1 τ.2 τ'.2 s.2.2)
      (B := Σ (p : TensCat k × TensCat k × TensCat k) (P : TensCat.Product p.1 p.2.1 p.2.2)
        (P' : TensCat.Product p.2.1 p.1 p.2.2),
          PLift (BrTensPresentation.IsFlip P.functor P'.functor))
      (fun β => ⟨β.1, β.2.1⟩) (fun β => ⟨(β.1.2.1, β.1.1, β.1.2.2), β.2.2.1⟩)
      (fun τ => A.obj τ.1.1) (fun τ => A.obj τ.1.2.1) (fun τ => A.obj τ.1.2.2)
      (fun s => objMap (homTo _ _ _) (A.bimodule s.1.1))
      (fun s => objMap (homTo _ _ _) (A.bimodule s.1.2.1))
      (fun s => objMap (homTo _ _ _) (A.bimodule s.1.2.2))
      (fun β => ((ofGammaSpace X).obj (1 : ℕ)).idHom (A.obj β.1.2.1))
      (fun β => ((ofGammaSpace X).obj (1 : ℕ)).idHom (A.obj β.1.1))
      (fun β => ((ofGammaSpace X).obj (1 : ℕ)).idHom (A.obj β.1.2.2)) := by
  refine isSymmetricTensorFamily_of_strict hS (fun τ => products.objProd τ.2)
    (fun τ => ?_) (fun τ => ?_) (fun τ => ?_) (fun {τ τ'} s => ?_) (fun β => ?_)
  · rw [ofGammaSpace_map_segalMorphism_zero]
    exact (products.faces_objProd τ.2).1
  · rw [ofGammaSpace_map_segalMorphism_one]
    exact (products.faces_objProd τ.2).2.1
  · rw [ofGammaSpace_map_foldMorphism]
    exact (products.faces_objProd τ.2).2.2
  · obtain ⟨h₁, h₂, h₃⟩ := products.faces_bimoduleProd s.2
    refine ⟨products.bimoduleProd s.2, A.bimodule s.1.1, A.bimodule s.1.2.1, A.bimodule s.1.2.2,
      ⟨?_, rfl⟩, ⟨?_, rfl⟩, ?_, rfl⟩
    · rw [ofGammaSpace_map_segalMorphism_zero]
      exact h₁
    · rw [ofGammaSpace_map_segalMorphism_one]
      exact h₂
    · rw [ofGammaSpace_map_foldMorphism]
      exact h₃
  · obtain ⟨⟨C, D, E⟩, T, T', ⟨h⟩⟩ := β
    obtain ⟨e⟩ := exists_externalProduct_regular_of_isFlip h
    exact exists_exchange A hX hid (hswap T) (products.bimoduleProd e)
      (products.faces_bimoduleProd e)

end BraidedDualizability.TensModel.TensCells

end
