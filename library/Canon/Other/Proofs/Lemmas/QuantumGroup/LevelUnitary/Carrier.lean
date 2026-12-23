import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelExistence.Structure
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelModularity

/-!
# The quotient of tilting modules as a level category

At `ℓ = m κ` with `κ ≥ h^∨` the tilting modules carry one ribbon structure given by the R-matrix and
the inverse ribbon element of every longest word, and their quotient by negligible morphisms is
modular. A category with a ribbon equivalence to this quotient is the level category of all weights.

## Main statements

* `Canon.CartanDatum.IsNormalisedSimple.exists_levelRibbon_isModular`
* `Canon.LusztigSpecialisation.isLevelCategory_univ_of_equivalence`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon

open LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I}

/-- The tilting modules at a level carry one ribbon structure for all longest words, with modular
quotient by negligible morphisms. -/
theorem CartanDatum.IsNormalisedSimple.exists_levelRibbon_isModular
    (hD : D.IsNormalisedSimple) {κ : ℕ} (hκ : D.dualCoxeterNumber ≤ κ) {ℓ : ℕ}
    (hℓ : ℓ = D.lacingNumber * κ) :
    ∃ (_ : (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).IsMonoidal)
      (_ : IsClosedUnderRightDuals (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)))
      (_ : BraidedCategory
        (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory),
      letI := DualClosed.rightRigidCategory
        (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator))
      ∃ (_ : RibbonCategory
          (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory),
        (∀ word : List I, D.IsLongestWord word →
          ∀ X Y : (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory,
          IsRMatrixCommutor D (D.levelRoot ℓ ^ D.weightDenominator) (D.levelRoot ℓ) word X.obj
            Y.obj (β_ X Y).hom.hom.hom.hom.hom) ∧
        (∀ word : List I, D.IsLongestWord word →
          ∀ X : (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory,
          IsInverseRibbonAction D (D.levelRoot ℓ ^ D.weightDenominator) (D.levelRoot ℓ) word X.obj
            (RibbonCategory.twist X).hom.hom.hom.hom.hom) ∧
        ∃ (_ : IsNormalMonoCategory (NegligibleQuotient
            (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory))
          (_ : IsNormalEpiCategory (NegligibleQuotient
            (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory))
          (_ : HasFiniteProducts (NegligibleQuotient
            (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory))
          (_ : HasKernels (NegligibleQuotient
            (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory))
          (_ : HasCokernels (NegligibleQuotient
            (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory))
          (L : LeftRigidCategory (NegligibleQuotient
            (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory)),
          letI : Abelian (NegligibleQuotient
            (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory) := {}
          letI : RigidCategory (NegligibleQuotient
            (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory) := { L with }
          IsModularCategory ℂ (NegligibleQuotient
            (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory) ∧
          Finite (SimpleClass (NegligibleQuotient
            (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory)) := by
  subst hℓ
  obtain ⟨word, hw⟩ := hD.1.1.exists_isLongestWord
  obtain ⟨hT, hd, B, R, hβ, hθ⟩ := exists_ribbonCategory_forall_word (D := D)
    (ζ := D.levelRoot (D.lacingNumber * κ) ^ D.weightDenominator)
    (s := D.levelRoot (D.lacingNumber * κ)) hD.1.1 rfl
  let := DualClosed.rightRigidCategory
    (tiltingModules D (D.levelRoot (D.lacingNumber * κ) ^ D.weightDenominator))
  exact ⟨hT, hd, B, R, hβ, hθ,
    exists_isModularCategory_levelQuotient hD hκ rfl rfl hw (hβ word hw) (hθ word hw)⟩

namespace LusztigSpecialisation

/-- A category with a ribbon equivalence to the quotient of tilting modules, with the R-matrix
ribbon structure, is the level category of all weights. -/
theorem isLevelCategory_univ_of_equivalence (hD : D.IsNormalisedSimple) {κ : ℕ}
    (hκ : D.dualCoxeterNumber ≤ κ) {ℓ : ℕ} (hℓ : ℓ = D.lacingNumber * κ)
    [(tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).IsMonoidal]
    [IsClosedUnderRightDuals (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator))]
    [BraidedCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory] :
    letI := DualClosed.rightRigidCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator))
    ∀ [RibbonCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory],
    (∀ word : List I, D.IsLongestWord word →
      ∀ X Y : (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory,
      IsRMatrixCommutor D (D.levelRoot ℓ ^ D.weightDenominator) (D.levelRoot ℓ) word X.obj Y.obj
        (β_ X Y).hom.hom.hom.hom.hom) →
    (∀ word : List I, D.IsLongestWord word →
      ∀ X : (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory,
      IsInverseRibbonAction D (D.levelRoot ℓ ^ D.weightDenominator) (D.levelRoot ℓ) word X.obj
        (RibbonCategory.twist X).hom.hom.hom.hom.hom) →
    ∀ {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C]
      (F : C ⥤ NegligibleQuotient
        (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory)
      [F.Monoidal] [F.Additive] [Functor.Linear ℂ F] [F.IsEquivalence],
      IsRibbonFunctor F → IsLevelCategory D ℓ Set.univ C := by
  let := DualClosed.rightRigidCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator))
  intro R hβ hθ C _ _ _ _ _ _ _ F _ _ _ _ hF
  obtain ⟨φ, hφ⟩ := hD.1.exists_isHighestShortRoot
  obtain ⟨i, hi⟩ := CartanDatum.exists_form_eq_two_mul_d hφ.mem_positiveRoots
  have hd : D.d i = 1 := by
    have := hD.2 φ hφ.1
    rw [hi] at this
    omega
  refine ⟨hD.1, ⟨i, hd⟩, hℓ ▸ hD.1.zero_mem_fundamentalAlcove (Dvd.intro _ rfl)
    (Nat.mul_le_mul_left _ hκ), fun _ _ _ _ => trivial, inferInstance, inferInstance,
    inferInstance, R, hβ, hθ, F, inferInstance, hF, inferInstance, inferInstance, inferInstance,
    inferInstance, fun Y => iff_of_true (Functor.EssSurj.mem_essImage (F := F) Y)
      ⟨Y.as, fun _ _ => trivial, ⟨Iso.refl _⟩⟩⟩

end LusztigSpecialisation

end Canon

end
