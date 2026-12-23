import Canon.CategoryTheory.Dagger.Monoidal
import Canon.Lemmas.Links3.TensorCat.KreinDagger
import Canon.Lemmas.TensorCat.ScaledUnitor
import Canon.Lemmas.TensorCat.Unitary
import Canon.Lemmas.TensorCat.VecG.UnitaryFunctor
import Canon.Published3.TensorCat.MonoidalStarCategory
import Canon.TensorCat.StarOperation
import Canon.TensorCat.Unitary.CStarTensor

/-!
# Tests of monoidal ∗-categories

The monoidal ∗-categories are the dagger monoidal categories whose dagger is conjugate-linear. A
fusion category is unitary exactly when it is a monoidal ∗-category with a positive dagger, and a
C*-category is a C*-tensor category exactly when it is a monoidal ∗-category with a bilinear tensor
product. A right dual of an object is also a left dual.

Examples: finite-dimensional spaces with an indefinite Hermitian form, where the dagger is not
positive, and graded vector spaces whose associator has absolute value one. Not examples: graded
vector spaces with another associator, with both unitors doubled, or with inner products whose norms
are not multiplicative.
-/

namespace Published3.MonoidalStarCategorySanity

universe v u

open CategoryTheory MonoidalCategory TensorCat

section Links

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [D : TensorCat.DaggerCategory C]

/-- The unitary fusion categories are the fusion categories that are monoidal ∗-categories with a
positive dagger: `f ∘ f†` vanishes only for `f = 0`, and every `f† ∘ f` is `g† ∘ g` for an
endomorphism `g`. -/
theorem isUnitaryFusion_iff [IsFusion ℂ C] : IsUnitaryFusion C ↔ IsMonoidalStarCategory C ∧
    (∀ (X Y : C) (f : X ⟶ Y), D.dagger f ≫ f = 0 → f = 0) ∧
    ∀ (X Y : C) (f : X ⟶ Y), ∃ g : X ⟶ X, f ≫ D.dagger f = g ≫ D.dagger g :=
  ⟨fun h => ⟨⟨h.dagger_tensorHom, h.dagger_associator, h.dagger_leftUnitor, h.dagger_rightUnitor⟩,
      fun _ _ => h.eq_zero_of_dagger_comp_self, fun _ _ => h.exists_comp_dagger_eq⟩,
    fun h => ⟨fun {X Y} => h.2.1 X Y, fun {X Y} => h.2.2 X Y, h.1.dagger_tensorHom,
      h.1.dagger_associator, h.1.dagger_leftUnitor, h.1.dagger_rightUnitor⟩⟩

/-- The C*-tensor categories are the C*-categories that are monoidal ∗-categories with a bilinear
tensor product. -/
theorem isCStarTensorCategory_iff : IsCStarTensorCategory C ↔
    IsCStarCategory C ∧ IsMonoidalStarCategory C ∧
      ∃ _ : MonoidalPreadditive C, MonoidalLinear ℂ C :=
  ⟨fun h => ⟨h.toIsCStarCategory, ⟨h.dagger_tensorHom, h.dagger_associator, h.dagger_leftUnitor,
      h.dagger_rightUnitor⟩, h.monoidalPreadditive, h.monoidalLinear⟩,
    fun ⟨h, m, p, l⟩ => { h with
      monoidalPreadditive := p
      monoidalLinear := l
      dagger_tensorHom := m.dagger_tensorHom
      dagger_associator := m.dagger_associator
      dagger_leftUnitor := m.dagger_leftUnitor
      dagger_rightUnitor := m.dagger_rightUnitor }⟩

/-- The monoidal ∗-categories are the dagger monoidal categories with a conjugate-linear dagger. -/
theorem isDaggerMonoidal_iff [E : CategoryTheory.DaggerCategory C]
    (h : ∀ (X Y : C) (f : X ⟶ Y), E.dagger f = D.dagger f) :
    IsDaggerMonoidal C ↔ IsMonoidalStarCategory C := by
  have key {X Y : C} (e : X ≅ Y) : IsUnitary e.hom ↔ D.dagger e.hom = e.inv := by
    rw [← h]
    refine ⟨fun he => (cancel_epi e.hom).1 (he.hom_dagger_id.trans e.hom_inv_id.symm),
      fun he => ⟨?_, ?_⟩⟩
    · rw [he, e.hom_inv_id]
    · rw [he, e.inv_hom_id]
  constructor
  · intro m
    refine ⟨fun f g => ?_, fun X Y Z => (key _).1 (m.isUnitary_associator X Y Z),
      fun X => (key _).1 (m.isUnitary_leftUnitor X), fun X => (key _).1 (m.isUnitary_rightUnitor X)⟩
    rw [← h, ← h, ← h]
    exact m.dagger_tensorHom f g
  · intro m
    refine ⟨fun f g => ?_, fun X Y Z => (key _).2 (m.dagger_associator X Y Z),
      fun X => (key _).2 (m.dagger_leftUnitor X), fun X => (key _).2 (m.dagger_rightUnitor X)⟩
    rw [h, h, h]
    exact m.dagger_tensorHom f g

variable [IsMonoidalStarCategory C]

/-- The dagger of a monoidal ∗-category is a ∗-operation. -/
theorem exists_starOperation : ∃ S : StarOperation C (some inferInstance),
    S.toDaggerCategory = D :=
  ⟨{ dagger_tensorHom := fun m hm _ _ _ _ f g => by
      cases hm
      exact IsMonoidalStarCategory.dagger_tensorHom f g }, rfl⟩

variable {C}

/-- A right dual of an object is also a left dual, with the daggers of the evaluation and the
coevaluation. -/
theorem exists_exactPairing_symm (X Y : C) [ExactPairing X Y] : ∃ p : ExactPairing Y X,
    p.coevaluation' = D.dagger (ε_ X Y) ∧ p.evaluation' = D.dagger (η_ X Y) := by
  have hl (X : C) {Y Z : C} (f : Y ⟶ Z) : D.dagger (X ◁ f) = X ◁ D.dagger f := by
    rw [← id_tensorHom, IsMonoidalStarCategory.dagger_tensorHom, TensorCat.DaggerCategory.dagger_id,
      id_tensorHom]
  have hr {X Y : C} (f : X ⟶ Y) (Z : C) : D.dagger (f ▷ Z) = D.dagger f ▷ Z := by
    rw [← tensorHom_id, IsMonoidalStarCategory.dagger_tensorHom, TensorCat.DaggerCategory.dagger_id,
      tensorHom_id]
  have inv {X Y : C} (e : X ≅ Y) (h : D.dagger e.hom = e.inv) : D.dagger e.inv = e.hom :=
    TensorCat.DaggerCategory.dagger_inv_of_dagger_hom e h
  refine ⟨{ coevaluation' := D.dagger (ε_ X Y)
            evaluation' := D.dagger (η_ X Y)
            coevaluation_evaluation' := ?_
            evaluation_coevaluation' := ?_ }, rfl, rfl⟩
  · have h := congrArg D.dagger (ExactPairing.evaluation_coevaluation X Y)
    rwa [D.dagger_comp, D.dagger_comp, D.dagger_comp, hl, hr,
      IsMonoidalStarCategory.dagger_associator, IsMonoidalStarCategory.dagger_leftUnitor,
      inv _ (IsMonoidalStarCategory.dagger_rightUnitor X),
      Category.assoc] at h
  · have h := congrArg D.dagger (ExactPairing.coevaluation_evaluation X Y)
    rwa [D.dagger_comp, D.dagger_comp, D.dagger_comp, hl, hr,
      inv _ (IsMonoidalStarCategory.dagger_associator Y X Y),
      IsMonoidalStarCategory.dagger_rightUnitor,
      inv _ (IsMonoidalStarCategory.dagger_leftUnitor Y),
      Category.assoc] at h

end Links

/-- Finite-dimensional spaces with an indefinite Hermitian form are a monoidal ∗-category, and its
dagger is not positive. -/
theorem isMonoidalStarCategory_kreinSpace :
    @IsMonoidalStarCategory KreinSpace _ _ _ _ KreinSpace.daggerCategory ∧
      ∃ (X Y : KreinSpace) (f : X ⟶ Y), KreinSpace.daggerCategory.dagger f ≫ f = 0 ∧ f ≠ 0 :=
  ⟨@IsMonoidalStarCategory.mk _ _ _ _ _ KreinSpace.daggerCategory KreinSpace.kreinAdjoint_tensorHom
      KreinSpace.kreinAdjoint_associator_hom KreinSpace.kreinAdjoint_leftUnitor_hom
      KreinSpace.kreinAdjoint_rightUnitor_hom,
    KreinSpace.exists_kreinAdjoint_comp_self_eq_zero_and_ne_zero⟩

section VecG

variable {G : Type} [Group G] (ω : groupCohomology.mulCocycles₃ G ℂˣ)

/-- Graded vector spaces with the conjugate transpose are a monoidal ∗-category exactly when the
cocycle of their associator has absolute value one. -/
theorem isMonoidalStarCategory_vecG_iff :
    IsMonoidalStarCategory (VecG ℂ ω) ↔ ∀ a b c : G, ‖(ω.1 a b c : ℂ)‖ = 1 := by
  refine ⟨fun h a b c => VecG.norm_eq_one_of_adjoint_associator_hom a b c
    (h.dagger_associator _ _ _), fun h => ?_⟩
  have : VecG.IsUnitaryCocycle ω := ⟨h⟩
  exact ⟨VecG.adjoint_tensorHom, VecG.adjoint_associator_hom, VecG.adjoint_leftUnitor_hom,
    VecG.adjoint_rightUnitor_hom⟩

/-- With the inner product of each object `X` multiplied by `dim X + 1`, the adjoints do not respect
tensor products. -/
theorem not_isMonoidalStarCategory_weighted :
    ¬ @IsMonoidalStarCategory (VecG ℂ ω) _ _ _ _ (VecG.weightedDaggerCategory ω) := fun h =>
  VecG.weightedAdjoint_tensorHom_ne (h.dagger_tensorHom VecG.unitDiag VecG.unitDiag)

/-- With both unitors doubled, vector spaces with the conjugate transpose are not a monoidal
∗-category. -/
theorem not_isMonoidalStarCategory_scaledUnitor :
    ¬ @IsMonoidalStarCategory (VecG ℂ (1 : groupCohomology.mulCocycles₃ G ℂˣ)) _ _ _
      (scaledUnitor ℂ (Units.mk0 (2 : ℂ) two_ne_zero)) _ := by
  intro h
  obtain ⟨X, hX⟩ : ∃ X, X = VecG.single ℂ (1 : groupCohomology.mulCocycles₃ G ℂˣ) 1 := ⟨_, rfl⟩
  have h1 := h.dagger_leftUnitor X
  change VecG.adjoint ((2 : ℂ) • (λ_ X).hom) =
    ((↑(Units.mk0 (2 : ℂ) two_ne_zero)⁻¹ : ℂ)) • (λ_ X).inv at h1
  rw [VecG.adjoint_smul, VecG.adjoint_leftUnitor_hom] at h1
  have h2 := congrArg (fun f => VecG.mat (f ≫ (λ_ X).hom)) h1
  simp only [Linear.smul_comp, Iso.inv_hom_id, VecG.mat_smul] at h2
  subst hX
  have h3 : starRingEnd ℂ 2 * 1 = ((Units.mk0 (2 : ℂ) two_ne_zero)⁻¹ : ℂˣ) * 1 := by
    rw [← VecG.mat_id_apply_self (VecG.single ℂ (1 : groupCohomology.mulCocycles₃ G ℂˣ) 1)
      PUnit.unit]
    exact congrFun (congrFun h2 PUnit.unit) PUnit.unit
  norm_num [map_ofNat] at h3

end VecG

end Published3.MonoidalStarCategorySanity
