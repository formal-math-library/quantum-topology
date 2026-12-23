import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.PrTensor.Presentation
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Classes
import Canon.PrTensor.Presentation.Proofs.Model4.Small.LabelClasses
import Canon.PrTensor.Presentation.Proofs.Model4.Small.SmallBimodules
import Canon.PrTensor.Presentation.Proofs.Model4.Small.SmallCentralAlgebras
import Canon.PrTensor.Presentation.Proofs.Model4.Small.SmallFunctors
import Canon.PrTensor.Presentation.Proofs.Model4.Small.SmallObjects
import Canon.PrTensor.Presentation.Proofs.Model4.Small.SmallTransformations

/-!
# Small classes of cells of a presented BrFus

The cells of BrFus form small families up to equivalence in every dimension, so every space
presented as BrFus has small classes of cells, whatever the universe of its spaces.

## Main results

* `BraidedDualizability.BrTensModel.Small.hasSmallClasses_of_labels`: the criterion, for every
  sub-4-category of `BrTens`.
* `BraidedDualizability.BrTensModel.Small.hasSmallClasses_of_isBrFus`
-/

universe w v u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.BrTensModel.Small

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}

/-- A space presented as a sub-4-category of `BrTens` has small classes of cells if small sets
of its cells meet every class of labels and its sets of 4-morphisms are small. -/
theorem hasSmallClasses_of_labels (P : BrTensPresentation S A)
    (h₀ : ∃ R : Set S.Obj, _root_.Small.{w} R ∧
      ∀ X, ∃ Y ∈ R, IsEquivalentObj (A.obj (1 : ℕ)) (P.obj X) (P.obj Y))
    (h₁ : ∀ X Y : S.Obj, ∃ R : Set (S.One X Y), _root_.Small.{w} R ∧
      ∀ C, ∃ D ∈ R, IsEquivalentObj _ (P.one C) (P.one D))
    (h₂ : ∀ {X Y : S.Obj} (C D : S.One X Y), ∃ R : Set (S.Two C D), _root_.Small.{w} R ∧
      ∀ M, ∃ N ∈ R, IsEquivalentObj _ (P.two M) (P.two N))
    (h₃ : ∀ {X Y : S.Obj} {C D : S.One X Y} (M N : S.Two C D),
      ∃ R : Set (S.Three M N), _root_.Small.{w} R ∧
        ∀ f, ∃ g ∈ R, IsEquivalentObj _ (P.three f) (P.three g))
    (h₄ : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f g : S.Three M N),
      _root_.Small.{w} (f.1 ⟶ g.1)) :
    HasSmallClasses.{w} (A.obj (1 : ℕ)) := by
  have c₀ := P.complete_values (1 : ℕ)
  have c₁ := fun x y => isCompleteNFoldSegal_homSpace c₀ x y
  obtain ⟨R₀, hR₀, hS₀⟩ := h₀
  refine hasSmallClasses_of_family (fun X : R₀ => P.obj X.1) (fun x => ?_) fun X Y => ?_
  · obtain ⟨X, hX⟩ := P.obj_essSurj x
    obtain ⟨Y, hY, hXY⟩ := hS₀ X
    exact ⟨⟨Y, hY⟩, ((isEquivalentObj_iff_of_isCompleteNFoldSegal c₀ _ _).1 hXY).symm.trans
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal c₀ _ _).1 hX)⟩
  obtain ⟨R₁, hR₁, hS₁⟩ := h₁ X.1 Y.1
  have c₂ := fun x y => isCompleteNFoldSegal_homSpace (c₁ (P.obj X.1) (P.obj Y.1)) x y
  refine hasSmallClasses_of_family (fun C : R₁ => P.one C.1) (fun x => ?_) fun C D => ?_
  · obtain ⟨C, hC⟩ := P.one_essSurj x
    obtain ⟨D, hD, hCD⟩ := hS₁ C
    exact ⟨⟨D, hD⟩, ((isEquivalentObj_iff_of_isCompleteNFoldSegal (c₁ _ _) _ _).1 hCD).symm.trans
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (c₁ _ _) _ _).1 hC)⟩
  obtain ⟨R₂, hR₂, hS₂⟩ := h₂ C.1 D.1
  have c₃ := fun x y => isCompleteNFoldSegal_homSpace (c₂ (P.one C.1) (P.one D.1)) x y
  refine hasSmallClasses_of_family (fun M : R₂ => P.two M.1) (fun x => ?_) fun M N => ?_
  · obtain ⟨M, hM⟩ := P.two_essSurj x
    obtain ⟨N, hN, hMN⟩ := hS₂ M
    exact ⟨⟨N, hN⟩, ((isEquivalentObj_iff_of_isCompleteNFoldSegal (c₂ _ _) _ _).1 hMN).symm.trans
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (c₂ _ _) _ _).1 hM)⟩
  obtain ⟨R₃, hR₃, hS₃⟩ := h₃ M.1 N.1
  refine hasSmallClasses_of_family (fun f : R₃ => P.three f.1) (fun x => ?_) fun f g => ?_
  · obtain ⟨f, hf⟩ := P.three_essSurj x
    obtain ⟨g, hg, hfg⟩ := hS₃ f
    exact ⟨⟨g, hg⟩, ((isEquivalentObj_iff_of_isCompleteNFoldSegal (c₃ _ _) _ _).1 hfg).symm.trans
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (c₃ _ _) _ _).1 hf)⟩
  have c₄ := isCompleteNFoldSegal_homSpace (c₃ (P.two M.1) (P.two N.1)) (P.three f.1) (P.three g.1)
  let K := ((((A.obj (1 : ℕ)).homSpace (P.obj X.1) (P.obj Y.1)).homSpace (P.one C.1)
    (P.one D.1)).homSpace (P.two M.1) (P.two N.1)).homSpace (P.three f.1) (P.three g.1)
  have : SSet.KanComplex K.core := c₄.2.1 (zeroIndex 0)
  have := h₄ f.1 g.1
  have : _root_.Small.{w} (SSet.π₀ K.core) := small_of_surjective
    (f := fun η : f.1.1 ⟶ g.1.1 => SSet.π₀.mk (X := K.core) (P.four η)) fun c => by
      obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
      obtain ⟨η, hη⟩ := P.four_surjective (f := f.1) (g := g.1) x
      exact ⟨η, hη⟩
  change IsHoSmall.{w} K.core
  exact @isHoSmall_of_isHomotopyDiscrete _ (c₄.2.1 (zeroIndex 0))
    (P.four_discrete f.1 g.1) this

/-- The classes of labels of central algebras between two objects of BrFus form a small set: an
algebra is determined up to equivalence of labels by any product with the regular algebra of
vector spaces. -/
theorem exists_small_labels_one (P : BrTensPresentation S A) (hS : S.IsBrFus) (X Y : S.Obj) :
    ∃ R : Set (S.One X Y), _root_.Small.{u} R ∧
      ∀ C, ∃ D ∈ R, IsEquivalentObj _ (P.one C) (P.one D) := by
  obtain ⟨R₀, -, hR₀⟩ := exists_small_objects S hS
  obtain ⟨X', -, ⟨PX⟩⟩ := hR₀ X
  obtain ⟨Y', -, ⟨PY⟩⟩ := hR₀ Y
  obtain ⟨R, hR, hC⟩ := exists_small_central_algebras S hS X Y X' Y' PX PY
  let Q : S.One X' Y' → S.One X Y → Prop := fun D C =>
    Nonempty (CentralAlg.Product C.1 (CentralAlg.regular (BrTensCat.vect k)) PX PY D.1)
  let c : {D : R // ∃ C, Q D.1 C} → S.One X Y := fun D => D.2.choose
  refine ⟨Set.range c, small_range c, fun C => ?_⟩
  obtain ⟨D, hD, hCD⟩ := hC C
  have h : ∃ C, Q D C := ⟨C, hCD⟩
  exact ⟨c ⟨⟨D, hD⟩, h⟩, ⟨_, rfl⟩,
    isEquivalentObj_one_of_product_vect P hCD.some h.choose_spec.some⟩

/-- A space presented as BrFus has small classes of cells. -/
theorem hasSmallClasses_of_isBrFus (P : BrTensPresentation S A) (hS : S.IsBrFus) :
    HasSmallClasses.{u} (A.obj (1 : ℕ)) := by
  refine hasSmallClasses_of_labels P ?_ (exists_small_labels_one P hS) (fun C D => ?_)
    (fun M N => ?_) (small_transformations S hS)
  · obtain ⟨R, hR, hX⟩ := exists_small_objects S hS
    exact ⟨R, hR, fun X => (hX X).imp fun Y hY =>
      ⟨hY.1, isEquivalentObj_obj_of_product_vect P hY.2.some⟩⟩
  · obtain ⟨R, hR, hM⟩ := exists_small_bimodules S hS C D
    refine ⟨R, hR, fun M => ?_⟩
    obtain ⟨N, hN, f, g, ⟨η⟩, ⟨ε⟩⟩ := hM M
    exact ⟨N, hN, isEquivalentObj_two_of_inverse P f g η ε⟩
  · obtain ⟨R, hR, hf⟩ := exists_small_functors S hS M N
    exact ⟨R, hR, fun f => (hf f).imp fun g hg =>
      ⟨hg.1, isEquivalentObj_three_of_iso P hg.2.some⟩⟩

end BraidedDualizability.BrTensModel.Small
