/-
Tests for the pivotal structure of bimodules over a pair.
-/
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Pivotal
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.UnitsModels
import Canon.Lemmas.DefectTQFT.RTDefect.UnitLabel
import Canon.Lemmas.TensorCat.ComponentPivotalModels
import Canon.Lemmas.TensorCat.SwappedPairs
import Canon.TensorCat.SurfaceDefects.BimodulesOverPairPivotal
import Canon.TensorCat.SymmetricFrobenius.Sanity
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Tests for the pivotal structure of bimodules over a pair

For symmetric algebras the dual objects of `E`, with the actions for which the evaluation is
balanced, and the pivotal isomorphisms of `E` form the structure, and on these duals it is the
only one.  Over two units among representations of the group with two elements, the parity does
not give the structure of the trivial twist, and over two copies of the functions on two exchanged
points the structure exists.
-/

namespace DefectTQFT.BimodulesOverPairPivotalSanity

open CategoryTheory MonoidalCategory MonObj ComonObj PivotalCategoryB TensorCat BimodulesOverPair

universe v u

section Duals

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] [RightRigidCategory E] {A B : E} [FrobeniusObj A] [FrobeniusObj B]
  [IsCommMonObj A] [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)
  (P : BimodulesOverPair hA hB)

/-- The dual has the dual object. -/
theorem underlying_rightDual :
    (underlying hA hB).obj (Pᘁ) = (((underlying hA hB).obj P)ᘁ : E) :=
  rfl

/-- The product of the units goes to the coevaluation of `E`. -/
theorem coevaluation_value :
    Functor.LaxMonoidal.ε (underlying hA hB) ≫
      (underlying hA hB).map (η_ P (Pᘁ : BimodulesOverPair hA hB)) =
      η_ ((underlying hA hB).obj P) (((underlying hA hB).obj P)ᘁ : E) ≫
        Functor.LaxMonoidal.μ (underlying hA hB) P (Pᘁ) :=
  pairUnitElement_coevalHom hA hB ((bimod hA hB).obj P)

/-- Followed by the counits, the evaluation is that of `E`. -/
theorem evaluation_value :
    Functor.LaxMonoidal.μ (underlying hA hB) (Pᘁ) P ≫
        (underlying hA hB).map (ε_ P (Pᘁ : BimodulesOverPair hA hB)) ≫
          (ComonObj.counit (X := A) ⊗ₘ ComonObj.counit (X := B)) ≫ (λ_ (𝟙_ E)).hom =
      ε_ ((underlying hA hB).obj P) (((underlying hA hB).obj P)ᘁ : E) :=
  proj_evalHom_counit hA hB ((bimod hA hB).obj P)

/-- `A` acts on the dual by passing over it. -/
theorem dual_crossing_left :
    ((bimod hA hB).obj (Pᘁ)).actLeft ▷ ((bimod hA hB).obj P).X ≫
        ε_ ((bimod hA hB).obj P).X (((bimod hA hB).obj P).Xᘁ : E) =
      (β_ A (((bimod hA hB).obj P).Xᘁ : E)).hom ▷ ((bimod hA hB).obj P).X ≫ (α_ _ _ _).hom ≫
        (((bimod hA hB).obj P).Xᘁ : E) ◁ ((bimod hA hB).obj P).actLeft ≫
          ε_ ((bimod hA hB).obj P).X (((bimod hA hB).obj P).Xᘁ : E) :=
  dualCurry_evaluation _

/-- `B` acts on the dual by passing under the bimodule. -/
theorem dual_crossing_right :
    ((bimod hA hB).obj (Pᘁ)).actRight ▷ ((bimod hA hB).obj P).X ≫
        ε_ ((bimod hA hB).obj P).X (((bimod hA hB).obj P).Xᘁ : E) =
      (α_ _ _ _).hom ≫ (((bimod hA hB).obj P).Xᘁ : E) ◁
        ((β_ ((bimod hA hB).obj P).X B).inv ≫ ((bimod hA hB).obj P).actRight) ≫
          ε_ ((bimod hA hB).obj P).X (((bimod hA hB).obj P).Xᘁ : E) := by
  refine (dualCurry_evaluation _).trans ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The mate of a map of bimodules is the mate of its underlying morphism. -/
theorem mate_value {Q : BimodulesOverPair hA hB} (f : P ⟶ Q) :
    (underlying hA hB).map (fᘁ) = ((underlying hA hB).map f)ᘁ :=
  congrArg Bimod.Hom.hom (rightAdjointMate_underlying hA hB f)

end Duals

section Pivotal

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] [RightRigidCategory E] [PivotalCategoryB E] {A B : E} [FrobeniusObj A]
  [FrobeniusObj B] [IsCommMonObj A] [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A)
  (hB : Δ[B] ≫ μ[B] = 𝟙 B) (sA : IsDeltaSeparableSymmetric A) (sB : IsDeltaSeparableSymmetric B)
  (P : BimodulesOverPair hA hB)

/-- The pivotal isomorphism is that of the underlying object. -/
theorem pivotalIso_value :
    (underlying hA hB).map
        (letI := pivotalCategory hA hB sA sB; (pivotalIso P).hom) =
      (pivotalIso ((underlying hA hB).obj P)).hom :=
  rfl

include sA sB in
/-- It is a map of bimodules. -/
theorem pivotalIso_actLeft :
    ((bimod hA hB).obj P).actLeft ≫ (pivotalIso ((bimod hA hB).obj P).X).hom =
      A ◁ (pivotalIso ((bimod hA hB).obj P).X).hom ≫ ((bimod hA hB).obj
        ((Pᘁ : BimodulesOverPair hA hB)ᘁ : BimodulesOverPair hA hB)).actLeft :=
  ((bimod hA hB).map (letI := pivotalCategory hA hB sA sB; (pivotalIso P).hom)).left_act_hom

/-- The second evaluation, followed by the counits, is the pivotal evaluation of `E`. -/
theorem leftEvaluation_value :
    Functor.LaxMonoidal.μ (underlying hA hB) P (Pᘁ) ≫
        (underlying hA hB).map
          (letI := pivotalCategory hA hB sA sB
           (pivotalIso P).hom ▷ (Pᘁ : BimodulesOverPair hA hB) ≫ ε_ (Pᘁ : BimodulesOverPair hA hB)
             ((Pᘁ : BimodulesOverPair hA hB)ᘁ : BimodulesOverPair hA hB)) ≫
          (ComonObj.counit (X := A) ⊗ₘ ComonObj.counit (X := B)) ≫ (λ_ (𝟙_ E)).hom =
      pivotalEvaluation ((bimod hA hB).obj P).X := by
  let X : Bimod (Mon.mk A) (Mon.mk B) := (bimod hA hB).obj P
  change proj hA hB X (pairDual X) ≫ ((tensorMap hA hB (pivotalBimodIso sA sB X).hom
    (𝟙 (pairDual X))).hom ≫ (evalHom hA hB (pairDual X)).hom) ≫
      ((ComonObj.counit (X := A) ⊗ₘ ComonObj.counit (X := B)) ≫ (λ_ (𝟙_ E)).hom :
        (pairUnit A B).X ⟶ 𝟙_ E) = _
  rw [Category.assoc, proj_tensorMap_assoc, Bimod.id_hom', tensorHom_id, proj_evalHom_counit]
  rfl

/-- For symmetric algebras the structure exists: the duals and pivotal isomorphisms of `E`. -/
theorem exists_isUnderlyingPivotal :
    IsUnderlyingPivotal (pivotalCategory hA hB sA sB) := by
  intro Q
  let X : Bimod (Mon.mk A) (Mon.mk B) := (bimod hA hB).obj Q
  refine ⟨Iso.refl _, ?_, ?_⟩
  · refine Eq.trans ?_ (proj_evalHom_counit hA hB X).symm
    exact (congrArg (· ≫ ε_ X.X (X.Xᘁ : E)) (id_whiskerRight _ _)).trans (Category.id_comp _)
  · refine Eq.trans ?_ (leftEvaluation_value hA hB sA sB Q).symm
    exact (congrArg (· ≫ pivotalEvaluation X.X) (MonoidalCategory.whiskerLeft_id _ _)).trans
      (Category.id_comp _)

/-- On these duals it is the only structure: the pivotal isomorphisms are those of `E`. -/
theorem pivotalIso_eq_of_isUnderlyingPivotal (p : PivotalCategoryB (BimodulesOverPair hA hB))
    (h : IsUnderlyingPivotal p) :
    (underlying hA hB).map (p.pivotalIso P).hom =
      (pivotalIso ((underlying hA hB).obj P)).hom := by
  obtain ⟨φ, h1, h2⟩ := h P
  let X : Bimod (Mon.mk A) (Mon.mk B) := (bimod hA hB).obj P
  have hφ : φ.hom = 𝟙 (X.Xᘁ : E) := by
    refine ComponentPivotalModels.eq_of_whiskerRight_evaluation (C := E)
      (B := (underlying hA hB).obj P) (B' := (((underlying hA hB).obj P)ᘁ : E)) ?_
    refine (h1.trans (proj_evalHom_counit hA hB X)).trans ?_
    exact ((congrArg (· ≫ ε_ X.X (X.Xᘁ : E)) (id_whiskerRight _ _)).trans
      (Category.id_comp _)).symm
  let g : X ⟶ pairDual (pairDual X) := (bimod hA hB).map (p.pivotalIso P).hom
  change g.hom = (pivotalIso X.X).hom
  refine ComponentPivotalModels.eq_of_whiskerRight_evaluation (B := (X.Xᘁ : E))
    (B' := ((X.Xᘁ : E)ᘁ : E)) ?_
  rw [hφ] at h2
  have h3 : pivotalEvaluation X.X = _ :=
    ((congrArg (· ≫ pivotalEvaluation X.X) (MonoidalCategory.whiskerLeft_id _ _)).trans
      (Category.id_comp _)).symm.trans h2
  refine Eq.trans ?_ h3.symm
  symm
  change proj hA hB X (pairDual X) ≫ ((tensorMap hA hB g (𝟙 (pairDual X))).hom ≫
    (evalHom hA hB (pairDual X)).hom) ≫
      ((ComonObj.counit (X := A) ⊗ₘ ComonObj.counit (X := B)) ≫ (λ_ (𝟙_ E)).hom :
        (pairUnit A B).X ⟶ 𝟙_ E) = _
  rw [Category.assoc, proj_tensorMap_assoc, Bimod.id_hom', tensorHom_id, proj_evalHom_counit]

end Pivotal

section Signs

open SwappedPairs

attribute [local instance] FrobeniusObj.instTensorUnit

/-- The unit is Δ-separable. -/
theorem comul_mul_unit : Δ[𝟙_ SVec.Rep] ≫ μ[𝟙_ SVec.Rep] = 𝟙 (𝟙_ SVec.Rep) :=
  Iso.inv_hom_id (λ_ (𝟙_ SVec.Rep))

/-- The pivotal structure that the parity gives bimodules over two units. -/
@[instance_reducible]
noncomputable def parityOverUnits :
    PivotalCategoryB (BimodulesOverPair comul_mul_unit comul_mul_unit) :=
  @pivotalCategory SVec.Rep _ _ _ _ _ parityPivotal (𝟙_ _) (𝟙_ _) _ _ _ _ comul_mul_unit
    comul_mul_unit
    (RTDefect.isDeltaSeparableSymmetric_tensorUnit SignAlgebra.isRibbon_parityTwist.1)
    (RTDefect.isDeltaSeparableSymmetric_tensorUnit SignAlgebra.isRibbon_parityTwist.1)

/-- The parity does not give the structure of the trivial twist. -/
theorem parity_not_isUnderlyingPivotal :
    ¬ @IsUnderlyingPivotal SVec.Rep _ _ _ _ _ trivialPivotal (𝟙_ _) (𝟙_ _) _ _ _ _ comul_mul_unit
      comul_mul_unit _ parityOverUnits := by
  intro h
  have e := @pivotalIso_eq_of_isUnderlyingPivotal SVec.Rep _ _ _ _ _ trivialPivotal (𝟙_ _) (𝟙_ _)
    _ _ _ _ comul_mul_unit comul_mul_unit (unitsBimod obj) parityOverUnits h
  exact parity_app_obj_ne ((cancel_mono (drinfeldIso obj).hom).1
    (e.trans (Category.id_comp _).symm))

attribute [local instance] SwappedPairs.frobenius

/-- The functions on two exchanged points are commutative. -/
theorem exchanged_isCommMonObj : IsCommMonObj obj where
  mul_comm := by
    refine Action.Hom.ext (FGModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_))
    exact mul_comm (b : Fin 2 → ℂ) a

attribute [local instance] exchanged_isCommMonObj

/-- They are symmetric for the trivial twist. -/
theorem exchanged_isDeltaSeparableSymmetric :
    @IsDeltaSeparableSymmetric SVec.Rep _ _ _ trivialPivotal obj _ :=
  (SymmetricFrobeniusSanity.isDeltaSeparableSymmetric_twistPivotal_iff
    isRibbon_refl_of_symmetric _).2 ⟨SwappedPairs.comul_mul, isSymmetric_refl⟩

/-- Bimodules over two copies of the functions on two exchanged points, the sum of the trivial and
the sign representation, have the structure. -/
theorem exchanged_exists_isUnderlyingPivotal :
    @IsUnderlyingPivotal SVec.Rep _ _ _ _ _ trivialPivotal obj obj _ _ _ _ SwappedPairs.comul_mul
      SwappedPairs.comul_mul _
      (@pivotalCategory SVec.Rep _ _ _ _ _ trivialPivotal obj obj _ _ _ _ SwappedPairs.comul_mul
        SwappedPairs.comul_mul exchanged_isDeltaSeparableSymmetric
        exchanged_isDeltaSeparableSymmetric) :=
  @exists_isUnderlyingPivotal SVec.Rep _ _ _ _ _ trivialPivotal obj obj _ _ _ _
    SwappedPairs.comul_mul SwappedPairs.comul_mul exchanged_isDeltaSeparableSymmetric
    exchanged_isDeltaSeparableSymmetric

end Signs

end DefectTQFT.BimodulesOverPairPivotalSanity
