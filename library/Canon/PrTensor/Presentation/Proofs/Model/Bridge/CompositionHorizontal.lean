import Canon.PrTensor.Presentation.Proofs.TensPort.LabelTools
import Canon.PrTensor.Presentation.Proofs.TensPort.DoubleTriangle
import Canon.PrTensor.Presentation.Proofs.Model.Bridge.Labels
import Canon.PrTensor.Presentation.Proofs.Model.Bridge.StrictLift

/-!
# Functorial composition of the labels along a bimodule category

In a model the triangles of composites of bimodule functors, and the cells between them over
horizontal composites of transformations, give one family of witnesses for composition of the
labels along a bimodule category which respects composition and identities of pairs of
transformations.

## Main results

* `BraidedDualizability.TensModel.TensCells.exists_horizontalFamily`
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (Hom mapHom mapCell₁ cell faceMap)
open PrTensor (TensCat BimodCatB)
open TensorCat (IsCompositeArrow)
open TensorCat.TCPresentation (IsInvertibleArrow IsCommutingSquare)
open scoped CategoryTheory.Bicategory

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

/-- Along a map to a complete space, strict triangles and cells between them with given faces give
a family of witnesses over the composites of the images which respects composites and identities
of pairs of images. -/
theorem exists_functorial_map_triangles {B Y : NUpleSimplicialSpace.{u} 2}
    {x y z : B.Obj} (φ : B ⟶ Y) (hY : IsCompleteNFoldSegal Y)
    {T : Type*} {S : T → T → Type*} (F : T → (Hom x y).Object) (G : T → (Hom y z).Object)
    (K : T → (Hom x z).Object) (σ : T → Canon.MultiSimplicialSpace.Simplices B 2)
    (hσ : ∀ τ, Canon.MultiSimplicialSpace.IsComposite (F τ) (G τ) (K τ) (σ τ))
    (Fm : ∀ {τ τ' : T}, S τ τ' → (Hom (F τ) (F τ')).Object)
    (Gm : ∀ {τ τ' : T}, S τ τ' → (Hom (G τ) (G τ')).Object)
    (Km : ∀ {τ τ' : T}, S τ τ' → (Hom (K τ) (K τ')).Object)
    (hs : ∀ {τ τ' : T} (s : S τ τ'), ∃ ω : (Hom (σ τ) (σ τ')).Object,
      mapCell₁ (faceMap B 2) ω.1 = cell (Fm s) ∧
        mapCell₁ (faceMap B 0) ω.1 = cell (Gm s) ∧
        mapCell₁ (faceMap B 1) ω.1 = cell (Km s)) :
    ∃ (t : T → (Y.compSpace (objMap φ x) (objMap φ y) (objMap φ z)).Obj)
      (u : ∀ {τ τ' : T}, S τ τ' →
        ((Y.compSpace (objMap φ x) (objMap φ y) (objMap φ z)).homSpace (t τ) (t τ')).Obj),
      (∃ (a : ∀ τ, ((Y.homSpace (objMap φ x) (objMap φ y)).homSpace
            (objMap (Y.compFirst _ _ (objMap φ z)) (t τ)) (objMap (homToMap φ x y) (F τ))).Obj)
        (b : ∀ τ, ((Y.homSpace (objMap φ y) (objMap φ z)).homSpace
            (objMap (Y.compSecond (objMap φ x) _ _) (t τ)) (objMap (homToMap φ y z) (G τ))).Obj)
        (c : ∀ τ, ((Y.homSpace (objMap φ x) (objMap φ z)).homSpace
            (objMap (Y.compComposite _ (objMap φ y) _) (t τ))
              (objMap (homToMap φ x z) (K τ))).Obj),
        (∀ τ, IsInvertibleArrow _ (a τ) ∧ IsInvertibleArrow _ (b τ) ∧
            IsInvertibleArrow _ (c τ)) ∧
          ∀ {τ τ' : T} (s : S τ τ'),
            IsCommutingSquare _ (objMap (homSpaceMap _ (t τ) (t τ')) (u s)) (a τ') (a τ)
                (objMap (homToMap (homToMap φ x y) (F τ) (F τ')) (Fm s)) ∧
              IsCommutingSquare _ (objMap (homSpaceMap _ (t τ) (t τ')) (u s)) (b τ') (b τ)
                  (objMap (homToMap (homToMap φ y z) (G τ) (G τ')) (Gm s)) ∧
                IsCommutingSquare _ (objMap (homSpaceMap _ (t τ) (t τ')) (u s)) (c τ') (c τ)
                  (objMap (homToMap (homToMap φ x z) (K τ) (K τ')) (Km s))) ∧
      (∀ {τ τ' τ'' : T} (s : S τ τ') (s' : S τ' τ'') (s'' : S τ τ''),
        hoCat.homMk (objMap (homToMap (homToMap φ x y) (F τ) (F τ')) (Fm s)) ≫
            hoCat.homMk (objMap (homToMap (homToMap φ x y) (F τ') (F τ'')) (Fm s')) =
          hoCat.homMk (objMap (homToMap (homToMap φ x y) (F τ) (F τ'')) (Fm s'')) →
        hoCat.homMk (objMap (homToMap (homToMap φ y z) (G τ) (G τ')) (Gm s)) ≫
            hoCat.homMk (objMap (homToMap (homToMap φ y z) (G τ') (G τ'')) (Gm s')) =
          hoCat.homMk (objMap (homToMap (homToMap φ y z) (G τ) (G τ'')) (Gm s'')) →
        IsCompositeArrow _ (u s) (u s') (u s'')) ∧
      ∀ {τ : T} (s : S τ τ),
        hoCat.homMk (objMap (homToMap (homToMap φ x y) (F τ) (F τ)) (Fm s)) = 𝟙 _ →
        hoCat.homMk (objMap (homToMap (homToMap φ y z) (G τ) (G τ)) (Gm s)) = 𝟙 _ →
        IsEquivalentObj _ (u s) ((Y.compSpace _ _ _).idHom (t τ)) := by
  let e := triTo x y z ≫ compSpaceMap φ x y z
  have e₁ : e ≫ Y.compFirst
      (objMap φ x) (objMap φ y) (objMap φ z) = triFace₂ x y z ≫ homToMap φ x y :=
    (Category.assoc _ _ _).trans ((congrArg (triTo x y z ≫ ·)
      (compSpaceMap_comp_compFirst φ x y z)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (triTo_comp_compFirst x y z)).trans (Category.assoc _ _ _))))
  have e₂ : e ≫ Y.compSecond
      (objMap φ x) (objMap φ y) (objMap φ z) = triFace₀ x y z ≫ homToMap φ y z :=
    (Category.assoc _ _ _).trans ((congrArg (triTo x y z ≫ ·)
      (compSpaceMap_comp_compSecond φ x y z)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (triTo_comp_compSecond x y z)).trans (Category.assoc _ _ _))))
  have e₃ : e ≫ Y.compComposite
      (objMap φ x) (objMap φ y) (objMap φ z) = triFace₁ x y z ≫ homToMap φ x z :=
    (Category.assoc _ _ _).trans ((congrArg (triTo x y z ≫ ·)
      (compSpaceMap_comp_compComposite φ x y z)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (triTo_comp_compComposite x y z)).trans (Category.assoc _ _ _))))
  let o := fun p : T => triObj (σ p) (hσ p)
  have f₁ := fun p : T =>
    objMap_triFace₂_triObj (σ p) (hσ p)
  have f₂ := fun p : T =>
    objMap_triFace₀_triObj (σ p) (hσ p)
  have f₃ := fun p : T =>
    objMap_triFace₁_triObj (σ p) (hσ p)
  have v₁ := fun p => (congrArg (fun χ => objMap χ (o p)) e₁).trans
    (congrArg (objMap (homToMap φ x y)) (f₁ p))
  have v₂ := fun p => (congrArg (fun χ => objMap χ (o p)) e₂).trans
    (congrArg (objMap (homToMap φ y z)) (f₂ p))
  have v₃ := fun p => (congrArg (fun χ => objMap χ (o p)) e₃).trans
    (congrArg (objMap (homToMap φ x z)) (f₃ p))
  obtain ⟨u, hfam, hcomp, hid⟩ := exists_functorial_lift
    (Y.compFirst (objMap φ x) (objMap φ y) (objMap φ z))
    (Y.compSecond (objMap φ x) (objMap φ y) (objMap φ z))
    (Y.compComposite (objMap φ x) (objMap φ y) (objMap φ z))
    (BraidedDualizability.Reading.isPairSpan_comp hY _ _ _)
    (isCompleteNFoldSegal_homSpace hY _ _) (T := T) (S := S)
    (fun τ => (objMap (homToMap φ x y) (F τ), objMap (homToMap φ y z) (G τ),
      objMap (homToMap φ x z) (K τ)))
    (fun {τ τ'} s => (objMap (homToMap (homToMap φ x y) (F τ) (F τ')) (Fm s),
      objMap (homToMap (homToMap φ y z) (G τ) (G τ')) (Gm s),
      objMap (homToMap (homToMap φ x z) (K τ) (K τ')) (Km s)))
    (fun p => objMap e (o p)) v₁ v₂ v₃
    (fun {p q} s => by
      obtain ⟨ω, h₂, h₀, h₁⟩ := hs s
      obtain ⟨v, hv⟩ := exists_triSpace_hom (hσ p) (hσ q) ω h₂ h₀ h₁
      have k₂ := objMap_homSpaceMapOfEq_homToMap e _ _ _ e₁ (f₁ p) (f₁ q) (v₁ p) (v₁ q)
        v (Fm s)
        (Subtype.ext ((congrArg (mapCell₁ (faceMap B 2)) hv).trans h₂))
      have k₀ := objMap_homSpaceMapOfEq_homToMap e _ _ _ e₂ (f₂ p) (f₂ q) (v₂ p) (v₂ q)
        v (Gm s)
        (Subtype.ext ((congrArg (mapCell₁ (faceMap B 0)) hv).trans h₀))
      have k₁ := objMap_homSpaceMapOfEq_homToMap e _ _ _ e₃ (f₃ p) (f₃ q) (v₃ p) (v₃ q)
        v (Km s)
        (Subtype.ext ((congrArg (mapCell₁ (faceMap B 1)) hv).trans h₁))
      exact ⟨objMap (homToMap e (o p) (o q)) v,
        (congrArg (IsEquivalentObj _ _) k₂).mp (IsEquivalentObj.refl _ _),
        (congrArg (IsEquivalentObj _ _) k₀).mp (IsEquivalentObj.refl _ _),
        (congrArg (IsEquivalentObj _ _) k₁).mp (IsEquivalentObj.refl _ _)⟩)
    (fun p => objMap e (o p)) v₁ v₂
  exact ⟨fun p => objMap e (o p), @u, hfam, @hcomp, @hid⟩

namespace TensCells


variable {k : Type u} [Field k] {X : Canon.GammaSpace.{u + 1} 3} {A : TensCells k X}
  {C D : TensCat k}

-- the comparison of the labels with the images of cells is heavy
set_option maxHeartbeats 400000 in
/-- One family of witnesses makes the label of a composite of bimodule functors the composite of
their labels and that of a horizontal composite of transformations the composite of theirs; it
respects composition and identities of pairs of transformations. -/
theorem exists_horizontalFamily (hX : Canon.IsInjectivelyFibrant X)
    (hc : IsCompleteNFoldSegal ((ofGammaSpace X).obj (1 : ℕ))) (hF : A.FunctorComposites)
    (M N Q : BimodCatB C D) :
    ∃ (t : (M ⟶ N) × (N ⟶ Q) →
        ((((ofGammaSpace X).obj (1 : ℕ)).homSpace (A.obj C) (A.obj D)).compSpace
          (A.one M) (A.one N) (A.one Q)).Obj)
      (u : ∀ {p q : (M ⟶ N) × (N ⟶ Q)}, (p ⟶ q) →
        (((((ofGammaSpace X).obj (1 : ℕ)).homSpace (A.obj C) (A.obj D)).compSpace
          (A.one M) (A.one N) (A.one Q)).homSpace (t p) (t q)).Obj),
      (∃ (a : ∀ p : (M ⟶ N) × (N ⟶ Q),
          (((((ofGammaSpace X).obj (1 : ℕ)).homSpace (A.obj C) (A.obj D)).homSpace (A.one M)
            (A.one N)).homSpace
            (objMap ((((ofGammaSpace X).obj (1 : ℕ)).homSpace (A.obj C) (A.obj D)).compFirst
              (A.one M) (A.one N) (A.one Q)) (t p)) (A.two p.1)).Obj)
        (b : ∀ p : (M ⟶ N) × (N ⟶ Q),
          (((((ofGammaSpace X).obj (1 : ℕ)).homSpace (A.obj C) (A.obj D)).homSpace (A.one N)
            (A.one Q)).homSpace
            (objMap ((((ofGammaSpace X).obj (1 : ℕ)).homSpace (A.obj C) (A.obj D)).compSecond
              (A.one M) (A.one N) (A.one Q)) (t p)) (A.two p.2)).Obj)
        (c : ∀ p : (M ⟶ N) × (N ⟶ Q),
          (((((ofGammaSpace X).obj (1 : ℕ)).homSpace (A.obj C) (A.obj D)).homSpace (A.one M)
            (A.one Q)).homSpace
            (objMap ((((ofGammaSpace X).obj (1 : ℕ)).homSpace (A.obj C) (A.obj D)).compComposite
              (A.one M) (A.one N) (A.one Q)) (t p)) (A.two (p.1 ≫ p.2))).Obj),
        (∀ p, IsInvertibleArrow _ (a p) ∧ IsInvertibleArrow _ (b p) ∧
            IsInvertibleArrow _ (c p)) ∧
          ∀ {p q : (M ⟶ N) × (N ⟶ Q)} (s : p ⟶ q),
            IsCommutingSquare _ (objMap (homSpaceMap _ (t p) (t q)) (u s)) (a q) (a p)
                (A.three s.1) ∧
              IsCommutingSquare _ (objMap (homSpaceMap _ (t p) (t q)) (u s)) (b q) (b p)
                  (A.three s.2) ∧
                IsCommutingSquare _ (objMap (homSpaceMap _ (t p) (t q)) (u s)) (c q) (c p)
                  (A.three ((s.1 ▷ p.2) ≫ (q.1 ◁ s.2)))) ∧
      (∀ {p q r : (M ⟶ N) × (N ⟶ Q)} (s : p ⟶ q) (s' : q ⟶ r),
        IsCompositeArrow ((((ofGammaSpace X).obj (1 : ℕ)).homSpace (A.obj C) (A.obj D)).compSpace
          (A.one M) (A.one N) (A.one Q)) (u s) (u s') (u (s ≫ s'))) ∧
      ∀ p, IsEquivalentObj _ (u (𝟙 p))
        (((((ofGammaSpace X).obj (1 : ℕ)).homSpace (A.obj C) (A.obj D)).compSpace
          (A.one M) (A.one N) (A.one Q)).idHom (t p)) := by
  have key := exists_functorial_map_triangles
    (S := fun p q : (M ⟶ N) × (N ⟶ Q) => p ⟶ q)
    (homTo ((ofGammaSpace X).obj (1 : ℕ)) (A.obj C) (A.obj D))
      (isCompleteNFoldSegal_homSpace hc _ _)
    (fun p : (M ⟶ N) × (N ⟶ Q) => A.functor p.1) (fun p => A.functor p.2)
    (fun p => A.functor (p.1 ≫ p.2)) (fun p => hF.comp p.1 p.2)
    (fun p => hF.isComposite_comp p.1 p.2)
    (fun s => A.transformation s.1) (fun s => A.transformation s.2)
    (fun {p q} s => A.transformation ((s.1 ▷ p.2) ≫ (q.1 ◁ s.2)))
    fun s => hF.exists_whisker s.1 s.2
  refine key.imp fun t => Exists.imp fun u h =>
    ⟨h.1, fun {p q r} s s' => h.2.1 s s' (s ≫ s') ?_ ?_, fun p => h.2.2 (𝟙 p) ?_ ?_⟩
  · exact hoCat_homMk_comp_of_isCompositeArrow (isCompositeArrow_three hc hF s.1 s'.1)
  · exact hoCat_homMk_comp_of_isCompositeArrow (isCompositeArrow_three hc hF s.2 s'.2)
  · exact (hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_idHom₃ hX hc hF p.1)).trans
      (hoCat.homMk_idHom _)
  · exact (hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_idHom₃ hX hc hF p.2)).trans
      (hoCat.homMk_idHom _)

end TensCells

end BraidedDualizability.TensModel

end
