import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.NonnegModel
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.ProductPositive
import Canon.Other.Proofs.Lemmas.QuantumGroup.SimpleAlcoveNegligible

/-!
# The products of the letters with the generators

At the root of a level the form of the product of the Weyl module of a weight of the alcove with
that of a minuscule weight or of the highest short root, times the conjugate phases, is
non-negative on the singular vectors with weights in the alcove. So every level has a unitary
modular category.

## Main statements

* `Canon.LusztigSpecialisation.conj_twistPhase_mul_tensorForm_weylLetter_nonneg`
* `Canon.LusztigSpecialisation.exists_levelCategory_isUnitary`
-/

noncomputable section

open CategoryTheory MonoidalCategory ComplexConjugate
open scoped ComplexOrder

namespace Canon.LusztigSpecialisation

open FinDimModule (braidMap lin tensorForm flipPairing)

variable {I : Type} [Fintype I] {D : CartanDatum I} {κ ℓ : ℕ}
  [(tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).IsMonoidal]
  [IsClosedUnderRightDuals (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator))]
  [BraidedCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory]

attribute [local instance] DualClosed.rightRigidCategory

variable [RibbonCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory]

/-- The product of a letter with a generator is non-negative on singular vectors. -/
theorem conj_twistPhase_mul_tensorForm_weylLetter_nonneg (hD : D.IsNormalisedSimple)
    (hκ : D.dualCoxeterNumber ≤ κ) (hℓ : ℓ = D.lacingNumber * κ) (hℓ0 : ℓ ≠ 0) {word : List I}
    (hβ : ∀ X Y : (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory,
      IsRMatrixCommutor D (D.levelRoot ℓ ^ D.weightDenominator) (D.levelRoot ℓ) word X.obj Y.obj
        (braidMap X Y))
    (hθ : ∀ X : (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory,
      IsInverseRibbonAction D (D.levelRoot ℓ ^ D.weightDenominator) (D.levelRoot ℓ) word X.obj
        (lin (RibbonCategory.twist X).hom))
    {φ : I →₀ ℤ} (hφ : D.IsHighestShortRoot φ)
    (a g : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ})
    (hg : 2 * D.weightPairing (fun i => (g.1 i : ℤ)) φ ≤ D.form φ φ ∨
      (fun i => (g.1 i : ℤ)) = D.weightLattice.rootHom φ)
    {n : I → ℕ} (hn : (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ)
    {v : ((weylLetter hD hℓ0 hβ hθ a).obj ⊗ (weylLetter hD hℓ0 hβ hθ g).obj).obj}
    (hv : v ∈ singularSpace D (D.levelRoot ℓ ^ D.weightDenominator)
      ((weylLetter hD hℓ0 hβ hθ a).obj ⊗ (weylLetter hD hℓ0 hβ hθ g).obj).obj
      fun i => (n i : ℤ)) :
    0 ≤ conj (D.twistPhase ℓ 1 n) * tensorForm (weylLetter hD hℓ0 hβ hθ a).form
      (weylLetter hD hℓ0 hβ hθ g).form v v := by
  have hℓd : D.lacingNumber ∣ ℓ := ⟨κ, hℓ⟩
  have h0 : (0 : I → ℤ) ∈ D.fundamentalAlcove ℓ :=
    hD.1.zero_mem_fundamentalAlcove hℓd (hℓ ▸ Nat.mul_le_mul_left _ hκ)
  have hsmall : ∀ ψ, D.IsHighestShortRoot ψ →
      D.weightPairing (fun i => (g.1 i : ℤ)) ψ ≤ D.form ψ ψ := fun ψ hψ => by
    rw [CartanDatum.IsHighestShortRoot.unique hψ hφ]
    rcases hg with h | h
    · rw [hD.2 φ hφ.1] at h ⊢
      omega
    · rw [h, CartanDatum.weightPairing_rootHom]
  have := fun l => finiteDimensional_weylModule (k := ℂ)
    (ζ := D.levelRoot ℓ ^ D.weightDenominator) (n := l) hD.1.1
  obtain ⟨R, hR, hc⟩ := hβ (weylLetter hD hℓ0 hβ hθ a).obj (weylLetter hD hℓ0 hβ hθ g).obj
  have key := conj_twistPhase_mul_weylPairForm_nonneg hD hℓd hℓ0 h0 a.2 g.2 hsmall hn
    (s := D.levelRoot ℓ) rfl rfl (D.conj_levelRoot_pow_weightDenominator ℓ) hR hv
  rw [FinDimModule.tensorForm_apply, hc]
  exact key

omit [(tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).IsMonoidal]
  [IsClosedUnderRightDuals (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator))]
  [BraidedCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory]
  [RibbonCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory] in
/-- **Every level has a unitary modular category.** -/
theorem exists_levelCategory_isUnitary (hD : D.IsNormalisedSimple)
    (hκ : D.dualCoxeterNumber ≤ κ) (hℓ : ℓ = D.lacingNumber * κ) :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Abelian C) (_ : Linear ℂ C) (_ : MonoidalCategory C)
      (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (_ : RigidCategory C)
      (_ : BraidedCategory C) (_ : RibbonCategory C) (_ : IsModularCategory ℂ C)
      (_ : Finite (SimpleClass C)), IsLevelCategory D ℓ Set.univ C ∧ IsUnitary C := by
  obtain ⟨φ, hφ⟩ := hD.1.exists_isHighestShortRoot
  refine exists_levelCategory_isUnitary_of_generators hD hκ hℓ hφ ?_
  intro _ _ _ _ hℓ0 _ _ hβ hθ i a g hg v hv
  exact conj_twistPhase_mul_tensorForm_weylLetter_nonneg hD hκ hℓ hℓ0 hβ hθ hφ a g hg i.2 hv

end Canon.LusztigSpecialisation

end
