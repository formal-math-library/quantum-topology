import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.WeylModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelExistence.Structure
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.Path
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.UnitaryRMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Criterion

/-!
# The Weyl modules of the alcove as form objects

At the root of a level the Weyl modules of the alcove are simple tilting modules. With their
contravariant forms times the square roots of their twists that are one at the start of the path
to the root, they are form objects.

## Main definitions

* `Canon.LusztigSpecialisation.weylLetter`

## Main statements

* `Canon.LusztigSpecialisation.isSimpleModule_weylModule_levelRoot`
-/

noncomputable section

open CategoryTheory MonoidalCategory ComplexConjugate

namespace Canon

namespace CartanDatum

variable {I : Type*} [Fintype I] (D : CartanDatum I)

/-- The root of a level lies on the unit circle. -/
lemma conj_levelRoot (ℓ : ℕ) :
    conj ((D.levelRoot ℓ : ℂˣ) : ℂ) = (((D.levelRoot ℓ)⁻¹ : ℂˣ) : ℂ) :=
  D.levelPath_one ℓ ▸ D.conj_levelPath ℓ 1

/-- The parameter of a level lies on the unit circle. -/
lemma conj_levelRoot_pow_weightDenominator (ℓ : ℕ) :
    conj ((D.levelRoot ℓ ^ D.weightDenominator : ℂˣ) : ℂ) =
      (((D.levelRoot ℓ ^ D.weightDenominator)⁻¹ : ℂˣ) : ℂ) := by
  simp [D.conj_levelRoot, inv_pow]

end CartanDatum

namespace LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {ℓ : ℕ}

/-- The exponent of the twist of a Weyl module in the two usual forms. -/
lemma zpow_weylTwistExponent (hD : D.IsFiniteType) {k : Type*} [Field k] [CharZero k] {ζ s : kˣ}
    (hs : s ^ D.weightDenominator = ζ) (n : I → ℕ) :
    s ^ weylTwistExponent D n = s ^ ((D.symmetriserGcd : ℤ) *
      D.weightExponent (fun i => (n i : ℤ))
        ((fun i => (n i : ℤ)) + (2 : ℤ) • D.weylVector)) := by
  rw [weylTwistExponent, zpow_add, zpow_mul s (D.weightDenominator : ℤ), zpow_natCast, hs,
    CartanDatum.zpow_weightPairing_twoRho hD hs, ← zpow_add, ← mul_add,
    ← CartanDatum.weightExponent_add_right]

/-- At the root of a level the Weyl module of a weight of the alcove is simple and is the
indecomposable tilting module of that weight. -/
theorem isSimpleModule_weylModule_levelRoot (hD : D.IsNormalisedSimple) (hℓ : ℓ ≠ 0) {n : I → ℕ}
    (hn : (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ) :
    IsSimpleModule (LusztigSpecialisation D (D.levelRoot ℓ ^ D.weightDenominator))
        (WeylModule D (D.levelRoot ℓ ^ D.weightDenominator) n) ∧
      IsHighestWeightTilting D (D.levelRoot ℓ ^ D.weightDenominator)
        (WeylModule D (D.levelRoot ℓ ^ D.weightDenominator) n) n := by
  obtain ⟨word, hword⟩ := hD.1.1.exists_isLongestWord
  have hr : CartanDatum.reducedOrder (orderOf ((D.levelRoot ℓ ^ D.weightDenominator) ^
      D.symmetriserGcd)) = ℓ := by
    rw [hD.symmetriserGcd_eq_one, pow_one, CartanDatum.reducedOrder,
      ← orderOf_pow' (D.levelRoot ℓ ^ D.weightDenominator) two_ne_zero,
      D.orderOf_levelRoot_pow_sq hℓ]
  exact ⟨isSimpleModule_weylModule_of_mem_fundamentalAlcove hD.1 rfl hword (hr.symm ▸ hn),
    isHighestWeightTilting_weylModule_of_mem_fundamentalAlcove hD.1 rfl hword (hr.symm ▸ hn)⟩

variable [(tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).IsMonoidal]
  [IsClosedUnderRightDuals (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator))]
  [BraidedCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory]

attribute [local instance] DualClosed.rightRigidCategory

variable [RibbonCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory]

open FinDimModule (FormObject braidMap lin)

/-- The Weyl module of a weight of the alcove at the root of the level, with its form times the
square root of the twist that is one at the start of the path. -/
def weylLetter (hD : D.IsNormalisedSimple) (hℓ : ℓ ≠ 0) {word : List I}
    (hβ : ∀ X Y : (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory,
      IsRMatrixCommutor D (D.levelRoot ℓ ^ D.weightDenominator) (D.levelRoot ℓ) word X.obj Y.obj
        (braidMap X Y))
    (hθ : ∀ X : (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory,
      IsInverseRibbonAction D (D.levelRoot ℓ ^ D.weightDenominator) (D.levelRoot ℓ) word X.obj
        (lin (RibbonCategory.twist X).hom))
    (a : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}) :
    FormObject (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator))
      (star (D.conj_levelRoot_pow_weightDenominator ℓ)) :=
  haveI := (isSimpleModule_weylModule_levelRoot hD hℓ a.2).1
  let X : (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory :=
    ⟨weylModuleObject D _ hD.1.1 a.1, isTypeOne_weylModule D _ a.1,
      (isSimpleModule_weylModule_levelRoot hD hℓ a.2).2.1⟩
  weylFormObject (D.conj_levelRoot_pow_weightDenominator ℓ) hD.1.1 (D.conj_levelRoot ℓ) hβ X (hθ X)
    (n := a.1) (LinearEquiv.refl _ _) (a := D.twistPhase ℓ 1 a.1)
    (fun h => by simpa [h] using D.conj_twistPhase_mul ℓ 1 a.1)
    (by
      rw [← zpow_weylTwistExponent hD.1.1 rfl, ← D.levelPath_one ℓ, ← D.twistPhase_sq,
        eq_inv_of_mul_eq_one_left (D.conj_twistPhase_mul ℓ 1 a.1), sq, mul_inv,
        mul_inv_cancel_left₀ fun h => by simpa [h] using D.conj_twistPhase_mul ℓ 1 a.1])

section

variable (hD : D.IsNormalisedSimple) (hℓ : ℓ ≠ 0) {word : List I}
  (hβ : ∀ X Y : (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory,
    IsRMatrixCommutor D (D.levelRoot ℓ ^ D.weightDenominator) (D.levelRoot ℓ) word X.obj Y.obj
      (braidMap X Y))
  (hθ : ∀ X : (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory,
    IsInverseRibbonAction D (D.levelRoot ℓ ^ D.weightDenominator) (D.levelRoot ℓ) word X.obj
      (lin (RibbonCategory.twist X).hom))
  (a : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ})

/-- The form of a letter is the form of the Weyl module times the phase. -/
lemma weylLetter_form (x y : WeylModule D (D.levelRoot ℓ ^ D.weightDenominator) a.1) :
    (weylLetter hD hℓ hβ hθ a).form x y = D.twistPhase ℓ 1 a.1 *
      weylForm (D.conj_levelRoot_pow_weightDenominator ℓ) a.1 x y := rfl

/-- The form of a letter at the highest weight vector is the phase. -/
lemma weylLetter_form_weylVector :
    (weylLetter hD hℓ hβ hθ a).form (weylVector D _ a.1) (weylVector D _ a.1) =
      D.twistPhase ℓ 1 a.1 := by
  rw [weylLetter_form, weylForm_weylVector, mul_one]

end

end LusztigSpecialisation

end Canon

end
