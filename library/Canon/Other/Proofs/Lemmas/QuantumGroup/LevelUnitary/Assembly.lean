import Canon.Other.Proofs.Lemmas.Category.NegligibleQuotient.Functor
import Canon.Other.Proofs.Lemmas.Category.Unitary.InducedModel
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.Carrier
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.StarTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.UnitaryRMatrix

/-!
# The unitary category of a level

Suppose that, for the R-matrix ribbon structure on the tilting modules at a level, some class of
form objects contains the unit, is closed under tensor products, meets every class of the quotient
by negligible morphisms and has no adjoint-square that is negligible without the morphism being
so. Then the level has a unitary modular category, the one induced from the quotient on that class.

## Main statements

* `Canon.LusztigSpecialisation.exists_levelCategory_isUnitary_of_nonneg`
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I}

/-- A unitary modular category of the level, from a class of form objects closed under products on
which the adjoint is definite. -/
theorem exists_levelCategory_isUnitary_of_nonneg (hD : D.IsNormalisedSimple) {κ : ℕ}
    (hκ : D.dualCoxeterNumber ≤ κ) {ℓ : ℕ} (hℓ : ℓ = D.lacingNumber * κ)
    (hζ : (starRingEnd ℂ) ((D.levelRoot ℓ ^ D.weightDenominator : ℂˣ) : ℂ) =
      (((D.levelRoot ℓ ^ D.weightDenominator)⁻¹ : ℂˣ) : ℂ))
    (H : ∀ [(tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).IsMonoidal]
      [IsClosedUnderRightDuals (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator))]
      [BraidedCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory],
      letI := DualClosed.rightRigidCategory
        (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator))
      ∀ [RibbonCategory
        (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory],
      (∀ word : List I, D.IsLongestWord word →
        ∀ X Y : (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory,
        IsRMatrixCommutor D (D.levelRoot ℓ ^ D.weightDenominator) (D.levelRoot ℓ) word X.obj Y.obj
          (β_ X Y).hom.hom.hom.hom.hom) →
      (∀ word : List I, D.IsLongestWord word →
        ∀ X : (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory,
        IsInverseRibbonAction D (D.levelRoot ℓ ^ D.weightDenominator) (D.levelRoot ℓ) word X.obj
          (RibbonCategory.twist X).hom.hom.hom.hom.hom) →
      ∃ N : FinDimModule.FormObject (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator))
          (star hζ) → Prop,
        N (FinDimModule.FormObject.unit _ _ (isCoalgebraStar_star hζ)) ∧
        (∀ A B, N A → N B →
          N (FinDimModule.FormObject.tensor (isCoalgebraStar_star hζ) A B)) ∧
        (∀ X : NegligibleQuotient
            (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory,
          ∃ A, N A ∧ Nonempty ((NegligibleQuotient.functor
            (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory).obj A.obj ≅
              X)) ∧
        ∀ A B, N A → N B → ∀ f : A.obj ⟶ B.obj,
          (NegligibleQuotient.functor
            (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory).map
              (FinDimModule.FormObject.dagger f ≫ f) = 0 →
          (NegligibleQuotient.functor
            (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory).map f = 0) :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Abelian C) (_ : Linear ℂ C) (_ : MonoidalCategory C)
      (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (_ : RigidCategory C)
      (_ : BraidedCategory C) (_ : RibbonCategory C) (_ : IsModularCategory ℂ C)
      (_ : Finite (SimpleClass C)), IsLevelCategory D ℓ Set.univ C ∧ IsUnitary C := by
  obtain ⟨hT, hd, B, R, hβ, hθ, _, _, _, _, _, L, hM, _⟩ :=
    hD.exists_levelRibbon_isModular hκ hℓ
  let := DualClosed.rightRigidCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator))
  let T := (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory
  let : Abelian (NegligibleQuotient T) := {}
  let : RigidCategory (NegligibleQuotient T) := { L with }
  let Q := NegligibleQuotient.functor T
  let _ : Q.Braided :=
    { braided := fun X Y => NegligibleQuotient.isRibbonFunctor_functor.map_braiding X Y }
  have : Functor.Linear ℂ Q := NegligibleQuotient.functor_linear ℂ
  obtain ⟨N, h1, hmul, hsurj, hdef⟩ := H hβ hθ
  obtain ⟨word, hw⟩ := hD.1.1.exists_isLongestWord
  let hσ := isCoalgebraStar_star (D := D) hζ
  obtain ⟨C, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i₁₀, i₁₁, F, _, _, _, _, hF, hU⟩ :=
    exists_inducedModel_isUnitary_of_adjoint hM Q
      (fun A : {A // N A} => A.1.obj)
      (fun X => by
        obtain ⟨A, hA, e⟩ := hsurj X
        exact ⟨⟨A, hA⟩, e⟩)
      ⟨_, h1⟩ (Iso.refl _) (fun A B => ⟨_, hmul A.1 B.1 A.2 B.2⟩) (fun _ _ => Iso.refl _)
      (fun _ _ f => FinDimModule.FormObject.dagger f)
      (fun _ _ _ f g => FinDimModule.FormObject.dagger_comp f g)
      (fun _ _ f => FinDimModule.FormObject.dagger_dagger f)
      (fun _ _ f g => FinDimModule.FormObject.dagger_add f g)
      (fun _ _ z f => FinDimModule.FormObject.dagger_smul z f)
      (fun p q f h => by
        have hn := (NegligibleQuotient.map_eq_map_iff f 0).1 (h.trans (Q.map_zero _ _).symm)
        rw [sub_zero] at hn
        have hd := isNegligible_dagger _ hD.1.1 hζ (hβ word hw) (hθ word hw) hn
        exact ((NegligibleQuotient.map_eq_map_iff _ 0).2 (by rwa [sub_zero])).trans
          (Q.map_zero _ _))
      (fun p q f => hdef p.1 q.1 p.2 q.2 f)
      (fun p q p' q' f g => by
        simp only [Iso.refl_hom, Iso.refl_inv]
        erw [Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
        exact FinDimModule.FormObject.dagger_tensorHom hσ f g)
      (fun p q r => by
        simp only [Iso.refl_hom, Iso.refl_inv]
        repeat erw [Category.id_comp]
        repeat erw [Category.comp_id]
        erw [id_whiskerRight, MonoidalCategory.whiskerLeft_id]
        repeat erw [Category.id_comp]
        repeat erw [Category.comp_id]
        exact FinDimModule.FormObject.dagger_associator hσ p.1 q.1 r.1)
      (fun p => by
        simp only [Iso.refl_hom, Iso.refl_inv]
        repeat erw [Category.id_comp]
        repeat erw [Category.comp_id]
        erw [id_whiskerRight]
        repeat erw [Category.id_comp]
        repeat erw [Category.comp_id]
        exact FinDimModule.FormObject.dagger_leftUnitor hσ p.1)
      (fun p => by
        simp only [Iso.refl_hom, Iso.refl_inv]
        repeat erw [Category.id_comp]
        repeat erw [Category.comp_id]
        erw [MonoidalCategory.whiskerLeft_id]
        repeat erw [Category.id_comp]
        repeat erw [Category.comp_id]
        exact FinDimModule.FormObject.dagger_rightUnitor hσ p.1)
      (fun p q => by
        simp only [Iso.refl_hom, Iso.refl_inv]
        erw [Category.id_comp, Category.comp_id]
        exact FinDimModule.FormObject.dagger_braiding hσ p.1 q.1)
  exact ⟨C, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i₁₀, i₁₁,
    isLevelCategory_univ_of_equivalence hD hκ hℓ hβ hθ F hF, hU⟩

end Canon.LusztigSpecialisation

end
