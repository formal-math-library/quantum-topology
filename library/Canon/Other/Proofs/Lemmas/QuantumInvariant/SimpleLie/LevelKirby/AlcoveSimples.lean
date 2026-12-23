import Canon.Other.Proofs.Lemmas.Category.Splitting.FamilyCongr
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.WeylLetters
import Canon.Other.Proofs.Lemmas.QuantumGroup.SimpleAlcoveNegligible
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Dimension
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Modularity

/-!
# The simple objects of the tilting quotient at the root of a level

At the root of a level the classes of the tilting modules of the weights of the fundamental alcove
split the quotient by negligible morphisms, for the pivotal structure of the twist.

## Main results

* `Canon.LusztigSpecialisation.isSplittingFamily_levelRoot`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {ℓ : ℕ}
  [(tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).IsMonoidal]
  [IsClosedUnderRightDuals (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator))]
  [BraidedCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory]

attribute [local instance] DualClosed.rightRigidCategory

/-- At the root of a level the tilting modules of the alcove split the quotient by negligible
morphisms, which is taken for the pivotal structure of the twist. -/
theorem isSplittingFamily_levelRoot (hD : D.IsNormalisedSimple) (hℓd : D.lacingNumber ∣ ℓ)
    (hℓ : D.lacingNumber * D.dualCoxeterNumber ≤ ℓ)
    [RibbonCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory]
    {word : List I} (hword : D.IsLongestWord word)
    (hβ : ∀ X Y : (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory,
      IsRMatrixCommutor D (D.levelRoot ℓ ^ D.weightDenominator) (D.levelRoot ℓ) word X.obj Y.obj
        (β_ X Y).hom.hom.hom.hom.hom)
    (hθ : ∀ X : (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory,
      IsInverseRibbonAction D (D.levelRoot ℓ ^ D.weightDenominator) (D.levelRoot ℓ) word X.obj
        (RibbonCategory.twist X).hom.hom.hom.hom.hom)
    (T : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} →
      (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory)
    (hT : ∀ a, IsHighestWeightTilting D (D.levelRoot ℓ ^ D.weightDenominator) (T a).obj a.1) :
    IsSplittingFamily ℂ fun a => (NegligibleQuotient.functor
      (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory).obj (T a) := by
  have hfin := hD.1.1
  have hℓ0 : ℓ ≠ 0 :=
    (lt_of_lt_of_le (Nat.mul_pos hfin.lacingNumber_mem.1 (Nat.succ_pos _)) hℓ).ne'
  have hord := D.orderOf_levelRoot_pow_sq hℓ0
  have hpiv := pivotalCategory_eq_of_isInverseRibbonAction hfin hword rfl hβ hθ
  -- generalise the pivotal structure, so as to replace it by that of `K_{2ρ}`
  suffices key : ∀ P : PivotalCategory
      (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory,
      P = (letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement
          (ζ := D.levelRoot ℓ ^ D.weightDenominator) hfin)
        DualClosed.pivotalCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator))) →
      ∀ _ : IsSpherical (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory,
        IsSplittingFamily ℂ fun a => (NegligibleQuotient.functor
          (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory).obj (T a) from
    key _ hpiv inferInstance
  intro P hP
  subst hP
  intro _
  let := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement
    (ζ := D.levelRoot ℓ ^ D.weightDenominator) hfin)
  let := DualClosed.pivotalCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator))
  obtain ⟨T', hT', hs⟩ := exists_isSplittingFamily_tiltingQuotient hfin
    {n : I → ℕ | (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} (fun n hn => ⟨_, hT ⟨n, hn⟩⟩)
    (fun n hn U hU => by
      have := finiteDimensional_weylModule (ζ := D.levelRoot ℓ ^ D.weightDenominator) (n := n) hfin
      refine catDim_ne_zero_of_linearEquiv_weylModule hD.1 hD.symmetriserGcd_eq_one U
        (hU.nonempty_linearEquiv hfin U.property.1 (isTypeOne_weylModule D _ n)
          (isSimpleModule_weylModule_levelRoot hD hℓ0 hn).2).some ?_
      rwa [hord])
    (fun n U hi hm hn => catDim_eq_zero_of_isMaximalWeight hfin _
      (fun m hm' V hV hVm => isNegligibleModule_of_notMem_fundamentalAlcove hD hord
        (fun h => absurd hℓd h) (fun _ => hℓ) hm' hV hVm) n U hi hm hn)
  exact hs.of_equiv_iso (Equiv.refl _) fun a =>
    (NegligibleQuotient.functor _).mapIso
      (exists_iso_of_isHighestWeightTilting hfin (hT a) (hT' a)).some

end Canon.LusztigSpecialisation

end
