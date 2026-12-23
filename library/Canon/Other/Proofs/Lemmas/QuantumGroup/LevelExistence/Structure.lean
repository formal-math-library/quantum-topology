import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Braiding
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Ribbon
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixWordIndependence
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Closure
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightForm
import Canon.Other.Proofs.QuantumGroup.TiltingCategory.Level
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The ribbon structure of a level category

For a datum of finite type the tilting modules at any `ζ = s ^ L` carry one ribbon structure whose
braiding is the R-matrix and whose twist is the inverse ribbon element of every reduced word of the
longest element at once. At `s = exp (π i / (ℓ L))` the powers `s ^ (L (μ | ν))` are
`exp (π i (μ | ν) / ℓ)`.

## Main statements

* `Canon.LusztigSpecialisation.exists_ribbonCategory_forall_word`
* `Canon.CartanDatum.levelRoot_zpow_weightExponent`
* `Canon.CartanDatum.orderOf_levelRoot_pow_sq`
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

namespace Canon

namespace CartanDatum

variable {I : Type*} [Fintype I] (D : CartanDatum I)

/-- The twist of the weight `n` at `q = exp (π i / ℓ)`: `exp (π i (n | n + 2ρ) / ℓ)`. -/
def levelTwist (ℓ : ℕ) (n : I → ℕ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ((D.weightForm (fun i => (n i : ℤ))
    ((fun i => (n i : ℤ)) + (2 : ℤ) • D.weylVector) / ℓ : ℚ) : ℂ))

/-- The powers of the level root by the exponents of the form. -/
lemma levelRoot_zpow_weightExponent (ℓ : ℕ) (μ ν : I → ℤ) :
    ((D.levelRoot ℓ ^ D.weightExponent μ ν : ℂˣ) : ℂ) =
      Complex.exp (Real.pi * Complex.I * ((D.weightForm μ ν / ℓ : ℚ) : ℂ)) := by
  have hL : (D.weightDenominator : ℂ) ≠ 0 := Nat.cast_ne_zero.2 D.weightDenominator_pos.ne'
  have h : ((D.weightExponent μ ν : ℤ) : ℂ) = (D.weightDenominator : ℂ) * (D.weightForm μ ν : ℂ) :=
      by
    exact_mod_cast congrArg (fun x : ℚ => (x : ℂ)) (D.weightExponent_cast μ ν)
  rw [Units.val_zpow_eq_zpow_val, levelRoot, Units.val_mk0, ← Complex.exp_int_mul, h]
  congr 1
  push_cast
  field_simp

omit [Fintype I] in
/-- The root lattice inside the weights is the image of the lattice on the simple roots. -/
lemma rootHom_mem_rootWeights (x : I →₀ ℤ) : D.weightLattice.rootHom x ∈ D.rootWeights := by
  rw [RootDatum.rootHom, Finsupp.linearCombination_apply]
  exact sum_mem fun i _ =>
    AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _

/-- The square of the parameter `exp (π i / ℓ)` has order `ℓ`. -/
lemma orderOf_levelRoot_pow_sq {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    orderOf ((D.levelRoot ℓ ^ D.weightDenominator) ^ 2) = ℓ := by
  have hL : (D.weightDenominator : ℂ) ≠ 0 := Nat.cast_ne_zero.2 D.weightDenominator_pos.ne'
  rw [← orderOf_units, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, levelRoot,
    Units.val_mk0, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  rw [show ((2 : ℕ) : ℂ) * ((D.weightDenominator : ℂ) * (Real.pi * Complex.I /
      (ℓ * D.weightDenominator))) = 2 * Real.pi * Complex.I / ℓ by push_cast; field_simp]
  exact (Complex.isPrimitiveRoot_exp ℓ hℓ).eq_orderOf.symm

end CartanDatum

namespace LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {ζ s : ℂˣ}

/-- The tilting modules are a ribbon category by the R-matrix and the inverse ribbon element, the
same for all reduced words of the longest element. -/
theorem exists_ribbonCategory_forall_word (hD : D.IsFiniteType)
    (hs : s ^ D.weightDenominator = ζ) :
    ∃ (_ : (tiltingModules D ζ).IsMonoidal) (_ : IsClosedUnderRightDuals (tiltingModules D ζ))
      (_ : BraidedCategory (tiltingModules D ζ).FullSubcategory),
      letI := DualClosed.rightRigidCategory (tiltingModules D ζ)
      ∃ _ : RibbonCategory (tiltingModules D ζ).FullSubcategory,
        (∀ word : List I, D.IsLongestWord word →
          ∀ X Y : (tiltingModules D ζ).FullSubcategory,
          IsRMatrixCommutor D ζ s word X.obj Y.obj
            (BraidedCategory.braiding X Y).hom.hom.hom.hom.hom) ∧
        ∀ word : List I, D.IsLongestWord word →
          ∀ X : (tiltingModules D ζ).FullSubcategory,
          IsInverseRibbonAction D ζ s word X.obj
            (RibbonCategory.twist X).hom.hom.hom.hom.hom := by
  obtain ⟨word, hw⟩ := hD.exists_isLongestWord
  have hT : (tiltingModules D ζ).IsMonoidal := tiltingModules_isMonoidal hD
  have hdual : IsClosedUnderRightDuals (tiltingModules D ζ) :=
    tiltingModules_isClosedUnderRightDuals hD
  have key : ∀ v : List I, D.IsLongestWord v →
      ∃ (_ : BraidedCategory (tiltingModules D ζ).FullSubcategory),
      letI := DualClosed.rightRigidCategory (tiltingModules D ζ)
      ∃ _ : RibbonCategory (tiltingModules D ζ).FullSubcategory,
        (∀ X Y : (tiltingModules D ζ).FullSubcategory,
          IsRMatrixCommutor D ζ s v X.obj Y.obj
            (BraidedCategory.braiding X Y).hom.hom.hom.hom.hom) ∧
        ∀ X : (tiltingModules D ζ).FullSubcategory,
          IsInverseRibbonAction D ζ s v X.obj
            (RibbonCategory.twist X).hom.hom.hom.hom.hom := fun v hv => by
    let := rMatrixBraided hD hv hs (typeOneModules D ζ) fun _ h => h
    let hB := rMatrixBraided hD hv hs (tiltingModules D ζ) fun _ h => h.1
    have hβ := isRMatrixCommutor_rMatrixBraided hD hv hs (tiltingModules D ζ) fun _ h => h.1
    obtain ⟨R, hR⟩ := exists_ribbonCategory_of_isRMatrixCommutor hD hv hs
      (isRMatrixCommutor_rMatrixBraided hD hv hs (typeOneModules D ζ) fun _ h => h)
      (tiltingModules D ζ) (fun _ h => h.1) hβ
    exact ⟨hB, R, hβ, hR⟩
  obtain ⟨B, R, hβ, hθ⟩ := key word hw
  refine ⟨hT, hdual, B, R, fun v hv X Y => ?_, fun v hv X => ?_⟩
  · obtain ⟨B', R', hβ', -⟩ := key v hv
    obtain ⟨F, hF, e⟩ := hβ X Y
    obtain ⟨F', hF', -⟩ := hβ' X Y
    refine ⟨F', hF', ?_⟩
    rwa [hF.eq_of_isFiniteType hD hF'] at e
  · obtain ⟨B', R', -, hθ'⟩ := key v hv
    exact (hθ X).eq_of_isFiniteType hD (hθ' X) ▸ hθ' X

end LusztigSpecialisation

end Canon

end
