import Canon.CategoryTheory.Monoidal.Center.InducedObject
import Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic
import Canon.Lemmas.Links2.DrinfeldCenter.InductionExists
import Canon.Published2.DrinfeldCenter.Induction
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Tests for the induction to the Drinfeld centre
-/

namespace Published2.DrinfeldCenter.InductionTest

universe w' w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open TensorCat.DrinfeldCenter (forget)

section Monoidal

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [(forget C).IsRightAdjoint]

/-- Every left adjoint of the forgetful functor is isomorphic to the induction functor by exactly
one isomorphism compatible with the units. -/
theorem existsUnique_iso (J : C ⥤ DrinfeldCenter C) (adj : J ⊣ forget C) :
    ∃! e : induction C ≅ J, ∀ V : C,
      (inductionUnit C).app V ≫ (forget C).map (e.hom.app V) = adj.unit.app V := by
  refine ⟨(Adjunction.ofIsRightAdjoint (forget C)).leftAdjointUniq adj, fun V =>
    Adjunction.unit_leftAdjointUniq_hom_app _ _ V, fun e he => Iso.ext (NatTrans.ext
      (funext fun V => ((Adjunction.ofIsRightAdjoint (forget C)).homEquiv V _).injective ?_))⟩
  exact (he V).trans (Adjunction.unit_leftAdjointUniq_hom_app _ _ V).symm

/-- The induction of `V` is an object of the centre induced from `V` through the unit. -/
theorem isInducedObject (V : C) :
    Center.IsInducedObject (show Center C from (induction C).obj V) ((inductionUnit C).app V) :=
  fun Z => ((Adjunction.ofIsRightAdjoint (forget C)).homEquiv V Z).bijective

/-- An object of the centre induced from `V` through `i` is isomorphic to the induction of `V`,
compatibly with `i` and the unit. -/
theorem exists_iso_of_isInducedObject {V : C} (Y : DrinfeldCenter C)
    (i : V ⟶ (forget C).obj Y) (h : Center.IsInducedObject (show Center C from Y) i) :
    ∃ e : (induction C).obj V ≅ Y, (inductionUnit C).app V ≫ (forget C).map e.hom = i := by
  obtain ⟨f, hf⟩ := (isInducedObject C V Y).2 i
  obtain ⟨g, hg⟩ := (h ((induction C).obj V)).2 ((inductionUnit C).app V)
  refine ⟨⟨f, g, (isInducedObject C V _).1 ?_, (h Y).1 ?_⟩, hf⟩
  · change (inductionUnit C).app V ≫ (forget C).map (f ≫ g) =
      (inductionUnit C).app V ≫ (forget C).map (𝟙 _)
    rw [Functor.map_comp]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hf)).trans
      (hg.trans ((congrArg (_ ≫ ·) ((forget C).map_id _)).trans (Category.comp_id _)).symm)
  · change i ≫ (forget C).map (g ≫ f) = i ≫ (forget C).map (𝟙 _)
    rw [Functor.map_comp]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hg)).trans
      (hf.trans ((congrArg (_ ≫ ·) ((forget C).map_id _)).trans (Category.comp_id _)).symm)

end Monoidal

section Linear

variable (k : Type w) [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [(forget C).IsRightAdjoint]

/-- The identity of the induction corresponds to the unit. -/
theorem inductionHomEquiv_id (V : C) :
    inductionHomEquiv k V ((induction C).obj V) (𝟙 _) = (inductionUnit C).app V :=
  (congrArg ((inductionUnit C).app V ≫ ·) ((forget C).map_id _)).trans (Category.comp_id _)

/-- The adjunction isomorphism is natural in the object of the centre. -/
theorem inductionHomEquiv_comp {V : C} {Y Z : DrinfeldCenter C} (f : (induction C).obj V ⟶ Y)
    (g : Y ⟶ Z) : inductionHomEquiv k V Z (f ≫ g) = inductionHomEquiv k V Y f ≫ (forget C).map g :=
  (congrArg ((inductionUnit C).app V ≫ ·) ((forget C).map_comp f g)).trans
    (Category.assoc _ _ _).symm

/-- The adjunction isomorphism is natural in the object of `C`. -/
theorem inductionHomEquiv_map_comp {V W : C} {Y : DrinfeldCenter C} (a : V ⟶ W)
    (f : (induction C).obj W ⟶ Y) :
    inductionHomEquiv k V Y ((induction C).map a ≫ f) = a ≫ inductionHomEquiv k W Y f := by
  rw [inductionHomEquiv_comp]
  exact (congrArg (· ≫ (forget C).map f) ((inductionUnit C).naturality a).symm).trans
    (Category.assoc _ _ _)

end Linear

/-- A fusion category over an algebraically closed field has induction to its Drinfeld centre. -/
theorem isRightAdjoint_of_isFusion (k : Type w') [Field k] [IsAlgClosed k] (C : Type u)
    [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] [Linear k C]
    [MonoidalLinear k C] [IsFusion k C] : (forget C).IsRightAdjoint :=
  isRightAdjoint_forget_of_isFusion k C

/-- The formula for the induction: for a finite split semisimple family `X` with right duals `X'`,
the object of `C` under the induction of `V` is the direct sum of the objects
`X' i ⊗ V ⊗ X i`. -/
theorem nonempty_iso_biproduct {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C] {k : Type w'} [Semiring k] [Linear k C] [MonoidalLinear k C]
    [RigidCategory C] [HasFiniteBiproducts C] {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C)
    [∀ i, ExactPairing (X i) (X' i)] (h : CenterInduction.IsSplitSemisimple k X)
    [(forget C).IsRightAdjoint] (V : C) :
    Nonempty ((forget C).obj ((induction C).obj V) ≅ ⨁ fun i => X' i ⊗ V ⊗ X i) :=
  ⟨(forget C).mapIso (((Adjunction.ofIsRightAdjoint (forget C)).leftAdjointUniq
    (indFunctorAdjunction X' h)).app V)⟩

/-- The induction functor is the one that the library defines for Mathlib's centre. -/
theorem induction_eq (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [h : (forget C).IsRightAdjoint] : induction C = @Center.induction C _ _ h :=
  rfl

end Published2.DrinfeldCenter.InductionTest
