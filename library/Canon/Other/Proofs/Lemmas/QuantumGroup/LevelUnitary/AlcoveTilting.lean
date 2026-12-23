import Canon.Other.Proofs.Lemmas.Category.Split.FamilyTransport
import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.WeylModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.SimpleAlcoveNegligible
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Dimension
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Modularity
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Semisimplification

/-!
# The tilting modules of the alcove at a level

At a root of order `2 ℓ`, `ℓ = m k` with `k ≥ h^∨`, the tilting modules of the weights of the
fundamental alcove are Weyl modules of non-zero dimension, the other indecomposable ones are
negligible, and any choice of the former splits the quotient by negligible morphisms.

## Main statements

* `Canon.LusztigSpecialisation.isSplittingFamily_alcove`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon

namespace LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {k ℓ : ℕ} {s ζ : ℂˣ}
  (hD : D.IsNormalisedSimple) (hk : D.dualCoxeterNumber ≤ k) (hℓ : ℓ = D.lacingNumber * k)
  (hs : IsPrimitiveRoot s (2 * (ℓ * D.weightDenominator))) (hsζ : s ^ D.weightDenominator = ζ)

include hD hk hℓ

omit [Fintype I] in
/-- The level is positive. -/
theorem level_pos : 0 < ℓ :=
  hℓ ▸ Nat.mul_pos hD.1.1.lacingNumber_mem.1 (lt_of_lt_of_le (Nat.succ_pos _) hk)

include hs hsζ

/-- The parameter has order `2 ℓ`. -/
theorem orderOf_pow_symmetriserGcd : orderOf (ζ ^ D.symmetriserGcd) = 2 * ℓ := by
  have := level_pos hD hk hℓ
  have := D.weightDenominator_pos
  rw [hD.symmetriserGcd_eq_one, pow_one, ← hsζ]
  exact (hs.pow (by positivity) (by ring)).eq_orderOf.symm

/-- The square of the parameter has order `ℓ`. -/
theorem orderOf_sq : orderOf (ζ ^ 2) = ℓ := by
  have h := orderOf_pow_symmetriserGcd hD hk hℓ hs hsζ
  rw [hD.symmetriserGcd_eq_one, pow_one] at h
  rw [orderOf_pow' ζ two_ne_zero, h, Nat.gcd_eq_right (Dvd.intro _ rfl),
    Nat.mul_div_cancel_left _ two_pos]

/-- The Weyl modules of the alcove are indecomposable tilting modules. -/
theorem isHighestWeightTilting_weylModule_alcove {n : I → ℕ}
    (hn : (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ) :
    IsHighestWeightTilting D ζ (WeylModule D ζ n) n := by
  obtain ⟨word, hword⟩ := hD.1.1.exists_isLongestWord
  refine isHighestWeightTilting_weylModule_of_mem_fundamentalAlcove hD.1 hsζ hword ?_
  rwa [orderOf_pow_symmetriserGcd hD hk hℓ hs hsζ, CartanDatum.reducedOrder,
    Nat.gcd_eq_right (Dvd.intro _ rfl), Nat.mul_div_cancel_left _ two_pos]

/-- A tilting module of a weight of the alcove is a Weyl module. -/
theorem nonempty_linearEquiv_weylModule_alcove {n : I → ℕ}
    (hn : (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ) (T : (tiltingModules D ζ).FullSubcategory)
    (hT : IsHighestWeightTilting D ζ T.obj n) :
    Nonempty (T.obj ≃ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n) :=
  have := finiteDimensional_weylModule (ζ := ζ) (n := n) hD.1.1
  hT.nonempty_linearEquiv hD.1.1 T.property.1 (isTypeOne_weylModule D ζ n)
    (isHighestWeightTilting_weylModule_alcove hD hk hℓ hs hsζ hn)

variable [(tiltingModules D ζ).IsMonoidal] [IsClosedUnderRightDuals (tiltingModules D ζ)]

/-- A tilting module of a weight of the alcove has non-zero dimension. -/
theorem catDim_ne_zero_alcove :
    letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := ζ) hD.1.1)
    letI := DualClosed.rightRigidCategory (tiltingModules D ζ)
    letI := DualClosed.pivotalCategory (tiltingModules D ζ)
    ∀ n : I → ℕ, (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ →
      ∀ T : (tiltingModules D ζ).FullSubcategory, IsHighestWeightTilting D ζ T.obj n →
        catDim T ≠ 0 :=
  fun _ hn T hT => catDim_ne_zero_of_linearEquiv_weylModule hD.1 hD.symmetriserGcd_eq_one T
    (nonempty_linearEquiv_weylModule_alcove hD hk hℓ hs hsζ hn T hT).some
    (by rwa [orderOf_sq hD hk hℓ hs hsζ])

omit [(tiltingModules D ζ).IsMonoidal] [IsClosedUnderRightDuals (tiltingModules D ζ)] in
/-- An indecomposable tilting module of a weight outside the alcove is negligible. -/
theorem isNegligibleModule_outside_alcove (n : I → ℕ)
    (hn : (fun i => (n i : ℤ)) ∉ D.fundamentalAlcove ℓ)
    (T : FinDimModule ℂ (LusztigSpecialisation D ζ)) (hT : IsTypeOne D ζ T)
    (hTn : IsHighestWeightTilting D ζ T n) :
    IsNegligibleModule (isPivotalElement_pivotalElement (k := ℂ) (ζ := ζ) hD.1.1) T :=
  isNegligibleModule_of_notMem_fundamentalAlcove hD (orderOf_sq hD hk hℓ hs hsζ)
    (fun h => absurd ⟨k, hℓ⟩ h) (fun _ => hℓ ▸ Nat.mul_le_mul_left _ hk) hn hT hTn

/-- Tilting modules of the weights of the alcove split the quotient by negligible morphisms. -/
theorem isSplittingFamily_alcove [BraidedCategory (tiltingModules D ζ).FullSubcategory] :
    letI := DualClosed.rightRigidCategory (tiltingModules D ζ)
    ∀ [RibbonCategory (tiltingModules D ζ).FullSubcategory],
    (RibbonCategory.pivotalCategory : PivotalCategory (tiltingModules D ζ).FullSubcategory) =
      (letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := ζ) hD.1.1)
       DualClosed.pivotalCategory (tiltingModules D ζ)) →
    ∀ (T : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} →
        (tiltingModules D ζ).FullSubcategory),
      (∀ n, IsHighestWeightTilting D ζ (T n).obj n.1) →
      IsSplittingFamily ℂ fun n => (NegligibleQuotient.functor _).obj (T n) := by
  let := DualClosed.rightRigidCategory (tiltingModules D ζ)
  intro R hpiv T hT
  -- generalise the pivotal structure, so as to replace it by that of `K_{2ρ}`
  suffices key : ∀ P : PivotalCategory (tiltingModules D ζ).FullSubcategory,
      P = (letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := ζ) hD.1.1)
        DualClosed.pivotalCategory (tiltingModules D ζ)) →
      IsSplittingFamily ℂ fun n => (NegligibleQuotient.functor _).obj (T n) by
    exact key _ hpiv
  intro P hP
  subst hP
  let := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := ζ) hD.1.1)
  let := DualClosed.pivotalCategory (tiltingModules D ζ)
  obtain ⟨T', hT', hsplit⟩ := exists_isSplittingFamily_tiltingQuotient hD.1.1
    {n : I → ℕ | (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}
    (fun n hn => ⟨⟨weylModuleObject D ζ hD.1.1 n, isTypeOne_weylModule D ζ n,
      (isHighestWeightTilting_weylModule_alcove hD hk hℓ hs hsζ hn).1⟩,
      isHighestWeightTilting_weylModule_alcove hD hk hℓ hs hsζ hn⟩)
    (catDim_ne_zero_alcove hD hk hℓ hs hsζ)
    (catDim_eq_zero_of_isMaximalWeight hD.1.1 _
      (isNegligibleModule_outside_alcove hD hk hℓ hs hsζ))
  have e := fun n => (NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory).mapIso
    (exists_iso_of_isHighestWeightTilting hD.1.1 (hT' n) (hT n)).some
  exact isSplittingFamily_of_iso hsplit fun n => (e n).symm

end LusztigSpecialisation

end Canon

end
