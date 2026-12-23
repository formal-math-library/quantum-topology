import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.CharacterMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.WeylModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.HopfLinkTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.SimpleAlcoveNegligible
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Dimension
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Modularity
import Canon.Other.Proofs.QuantumGroup.TiltingCategory.Level
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The quotient of tilting modules at a level is modular

For a ribbon structure on tilting modules given by the R-matrix and the inverse ribbon element at
the root of an integer level, the quotient by negligible morphisms is a modular category.

## Main statements

* `Canon.LusztigSpecialisation.exists_isModularCategory_levelQuotient`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon

open CartanDatum LusztigSpecialisation

/-- The root of the parameter at a positive level is a primitive root of unity. -/
lemma CartanDatum.isPrimitiveRoot_levelRoot {I : Type*} [Fintype I] (D : CartanDatum I) {ℓ : ℕ}
    (hℓ : 0 < ℓ) : IsPrimitiveRoot (D.levelRoot ℓ) (2 * (ℓ * D.weightDenominator)) := by
  rw [← IsPrimitiveRoot.coe_units_iff]
  have hL := D.weightDenominator_pos
  convert Complex.isPrimitiveRoot_exp (2 * (ℓ * D.weightDenominator)) (by positivity) using 1
  rw [levelRoot, Units.val_mk0]
  congr 1
  push_cast
  have hℓ' : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne'
  have hL' : (D.weightDenominator : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  field_simp

namespace LusztigSpecialisation

/-- At `ℓ = m κ` with `κ ≥ h^∨`, for a ribbon structure on tilting modules given by the R-matrix and
the inverse ribbon element, the quotient by negligible morphisms is modular: negligible outside
the alcove, Weyl modules inside it, and an invertible matrix of alternating sums. -/
theorem exists_isModularCategory_levelQuotient {I : Type} [Fintype I] {D : CartanDatum I}
    (hD : D.IsNormalisedSimple) {κ : ℕ} (hκ : D.dualCoxeterNumber ≤ κ) {ζ s : ℂˣ}
    (hs : s = D.levelRoot (D.lacingNumber * κ)) (hsζ : s ^ D.weightDenominator = ζ)
    {word : List I} (hw : D.IsLongestWord word)
    [(tiltingModules D ζ).IsMonoidal] [IsClosedUnderRightDuals (tiltingModules D ζ)]
    [BraidedCategory (tiltingModules D ζ).FullSubcategory] :
    letI := DualClosed.rightRigidCategory (tiltingModules D ζ)
    ∀ [RibbonCategory (tiltingModules D ζ).FullSubcategory],
    (∀ X Y : (tiltingModules D ζ).FullSubcategory,
      IsRMatrixCommutor D ζ s word X.obj Y.obj (β_ X Y).hom.hom.hom.hom.hom) →
    (∀ X : (tiltingModules D ζ).FullSubcategory,
      IsInverseRibbonAction D ζ s word X.obj (RibbonCategory.twist X).hom.hom.hom.hom.hom) →
    ∃ (_ : IsNormalMonoCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (_ : IsNormalEpiCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (_ : HasFiniteProducts (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (_ : HasKernels (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (_ : HasCokernels (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (L : LeftRigidCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory)),
      letI : Abelian (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) := {}
      letI : RigidCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) :=
        { L with }
      letI : PivotalCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) :=
        RibbonCategory.pivotalCategory
      IsModularCategory ℂ (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) ∧
        Finite (SimpleClass (NegligibleQuotient (tiltingModules D ζ).FullSubcategory)) := by
  classical
  let := DualClosed.rightRigidCategory (tiltingModules D ζ)
  intro R hβ htw
  obtain ⟨φ, hφ⟩ := hD.1.exists_isHighestShortRoot
  obtain ⟨i₀, hi₀'⟩ := CartanDatum.exists_form_eq_two_mul_d hφ.mem_positiveRoots
  have hi₀ : D.d i₀ = 1 := by
    have := hD.2 φ hφ.1
    rw [hi₀'] at this
    omega
  have hg : D.symmetriserGcd = 1 := D.symmetriserGcd_eq_one i₀ hi₀
  have hd0 : 0 < D.lacingNumber := by
    obtain ⟨θ, hθ⟩ := hD.1.exists_isHighestRoot
    refine Nat.pos_of_ne_zero fun e => (hD.1.1.form_self_pos hθ.1).ne' ?_
    rw [hD.1.form_highestRoot hθ hφ, e, Nat.cast_zero, zero_mul]
  have hκ0 : 0 < κ := lt_of_lt_of_le (Nat.succ_pos _) hκ
  set ℓ := D.lacingNumber * κ with hℓdef
  have hℓ0 : 0 < ℓ := Nat.mul_pos hd0 hκ0
  have hℓd : D.lacingNumber ∣ ℓ := Dvd.intro _ rfl
  have hsprim : IsPrimitiveRoot s (2 * (ℓ * D.weightDenominator)) :=
    hs ▸ D.isPrimitiveRoot_levelRoot hℓ0
  have hL := D.weightDenominator_pos
  have hζprim : IsPrimitiveRoot ζ (2 * ℓ) :=
    hsζ ▸ hsprim.pow (by positivity) (by ring)
  have hord : orderOf (ζ ^ 2) = ℓ :=
    (hζprim.pow (by positivity) rfl).eq_orderOf.symm
  have hl : reducedOrder (2 * ℓ) = ℓ := by
    rw [reducedOrder, Nat.gcd_eq_right (Dvd.intro _ rfl), Nat.mul_div_cancel_left _ two_pos]
  have h0 : (0 : I → ℤ) ∈ D.fundamentalAlcove ℓ :=
    hD.1.zero_mem_fundamentalAlcove hℓd (Nat.mul_le_mul_left _ hκ)
  have hpiv := pivotalCategory_eq_of_isInverseRibbonAction hD.1.1 hw hsζ hβ htw
  have hweyl : ∀ n : I → ℕ, (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove (orderOf (ζ ^ 2)) →
      IsHighestWeightTilting D ζ (WeylModule D ζ n) n := fun n hn =>
    isHighestWeightTilting_weylModule_of_mem_fundamentalAlcove hD.1 hsζ hw (by
      rw [hg, pow_one, ← hζprim.eq_orderOf, hl]
      rwa [hord] at hn)
  let A : Set (I → ℕ) := {n | (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove (orderOf (ζ ^ 2))}
  have : Fintype A := (hD.1.finite_natCast_mem_fundamentalAlcove _).fintype
  let T : A → (tiltingModules D ζ).FullSubcategory := fun a =>
    ⟨weylModuleObject D ζ hD.1.1 a.1, isTypeOne_weylModule D ζ a.1, (hweyl a.1 a.2).1⟩
  have hequiv : ∀ (n : I → ℕ) (U : (tiltingModules D ζ).FullSubcategory), n ∈ A →
      IsHighestWeightTilting D ζ U.obj n →
      Nonempty (U.obj ≃ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n) := fun n U hn hU => by
    have := finite_weylModule_of_isFiniteType (ζ := ζ) hD.1.1 n
    exact hU.nonempty_linearEquiv hD.1.1 U.property.1 (isTypeOne_weylModule D ζ n) (hweyl n hn)
  have hM := hD.isUnit_weightedCharacterSum_alcove (ζ := ζ) (k := ℂ) hi₀ hℓd hℓ0 hsprim (A := A)
    (fun n => by simp [A, hord]) h0
  exact exists_isModularCategory_tiltingQuotient hD.1.1 hpiv A T _ (fun a => hweyl a.1 a.2)
      (fun n U hn hU h => by
        obtain ⟨e⟩ := hequiv n U hn hU
        have := catDim_ne_zero_of_linearEquiv_weylModule hD.1 hg U e hn
        revert h
        rw [hpiv]
        exact fun h => this h)
      (fun n U hU hmax hn => by
        have := catDim_eq_zero_of_isMaximalWeight hD.1.1 A
          (fun m hm V hV hVm => isNegligibleModule_of_notMem_fundamentalAlcove hD hord
            (fun h => absurd hℓd h) (fun _ => Nat.mul_le_mul_left _ hκ)
            (fun h => hm (by rwa [← hord] at h)) hV hVm) n U hU hmax hn
        rw [hpiv]
        exact this)
      (fun a b => by
        have hsph := tiltingModules_isAdditiveSpherical (k := ℂ) (ζ := ζ) hD.1.1
        have : HasScalarEnd_o ℂ (𝟙_ (tiltingModules D ζ).FullSubcategory) := ⟨hsph.unit_bijective⟩
        have e := hopfLinkScalar_eq_weightedCharacterSum (k := ℂ) (tiltingModules D ζ) hD.1.1
          (X := T a) (Y := T b) (n := a.1) (LinearEquiv.refl _ _) hβ htw
        rw [qdim_eq_weightedCharacterSum (tiltingModules D ζ) hD.1.1 (hβ _ _) (htw _),
          hopfLinkScalar, endScalar_eq_iff] at e
        exact e)
      hM

end LusztigSpecialisation

end Canon

end
