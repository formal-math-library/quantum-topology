import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.AlcoveTilting
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.Dagger
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.GeneratorStep

/-!
# Form objects on the modules of the alcove

Form objects on tilting modules of the weights of the alcove, one for each, split the category of
form objects modulo negligible morphisms, and outside the minuscule weights and the highest short
root each maps non-trivially into the product of one of a smaller weight with one of these.

## Main statements

* `Canon.LusztigSpecialisation.isSplittingFamily_formed`
* `Canon.LusztigSpecialisation.exists_hom_tensor_generator_formed`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon.LusztigSpecialisation

open FinDimModule

variable {I : Type} [Fintype I] {D : CartanDatum I} {k ℓ : ℕ} {s ζ : ℂˣ}
  (hD : D.IsNormalisedSimple) (hk : D.dualCoxeterNumber ≤ k) (hℓ : ℓ = D.lacingNumber * k)
  (hs : IsPrimitiveRoot s (2 * (ℓ * D.weightDenominator))) (hsζ : s ^ D.weightDenominator = ζ)
  [(tiltingModules D ζ).IsMonoidal] [IsClosedUnderRightDuals (tiltingModules D ζ)]
  [BraidedCategory (tiltingModules D ζ).FullSubcategory]
  {σ : LusztigSpecialisation D ζ → LusztigSpecialisation D ζ}

include hD hk hℓ hs hsζ

/-- Form objects on the tilting modules of the alcove split the form objects modulo negligible
morphisms. -/
theorem isSplittingFamily_formed :
    letI := DualClosed.rightRigidCategory (tiltingModules D ζ)
    ∀ [RibbonCategory (tiltingModules D ζ).FullSubcategory],
    (RibbonCategory.pivotalCategory : PivotalCategory (tiltingModules D ζ).FullSubcategory) =
      (letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := ζ) hD.1.1)
       DualClosed.pivotalCategory (tiltingModules D ζ)) →
    ∀ {Q : FormObject (tiltingModules D ζ) σ → Prop}
      (S : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} → Formed Q),
      (∀ n, IsHighestWeightTilting D ζ (S n).1.obj.obj n.1) → IsSplittingFamily ℂ S := by
  let := DualClosed.rightRigidCategory (tiltingModules D ζ)
  intro R hpiv Q S hS
  exact IsSplittingFamily.of_fullyFaithful Formed.forget
    (isSplittingFamily_alcove hD hk hℓ hs hsζ hpiv (fun n => (S n).1.obj) hS)

/-- Outside the minuscule weights and the highest short root `φ` each form object of the alcove
maps non-trivially into the product of one of a smaller weight with one of these. -/
theorem exists_hom_tensor_generator_formed {φ : I →₀ ℤ} (hφ : D.IsHighestShortRoot φ) :
    letI := DualClosed.rightRigidCategory (tiltingModules D ζ)
    ∀ [RibbonCategory (tiltingModules D ζ).FullSubcategory],
    (RibbonCategory.pivotalCategory : PivotalCategory (tiltingModules D ζ).FullSubcategory) =
      (letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := ζ) hD.1.1)
       DualClosed.pivotalCategory (tiltingModules D ζ)) →
    ∀ {Q : FormObject (tiltingModules D ζ) σ → Prop} [IsTensorClosed Q]
      (S : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} → Formed Q),
      (∀ n, IsHighestWeightTilting D ζ (S n).1.obj.obj n.1) →
    ∀ j : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ},
      j ∉ {g : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} |
        2 * D.weightPairing (fun i => (g.1 i : ℤ)) φ ≤ D.form φ φ ∨
          (fun i => (g.1 i : ℤ)) = D.weightLattice.rootHom φ} →
      ∃ j' : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ},
        (D.weightPairing (fun i => (j'.1 i : ℤ)) D.twoRho).toNat <
            (D.weightPairing (fun i => (j.1 i : ℤ)) D.twoRho).toNat ∧
        ∃ g ∈ {g : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} |
            2 * D.weightPairing (fun i => (g.1 i : ℤ)) φ ≤ D.form φ φ ∨
              (fun i => (g.1 i : ℤ)) = D.weightLattice.rootHom φ},
          ∃ f : S j ⟶ S j' ⊗ S g, f ≠ 0 := by
  let := DualClosed.rightRigidCategory (tiltingModules D ζ)
  intro R hpiv Q _ S hS j hj
  obtain ⟨j', hlt, g, hg, f, hf⟩ :=
    exists_hom_tensor_generator hD hk hℓ hs hsζ hφ hpiv (fun n => (S n).1.obj) hS j hj
  exact ⟨j', hlt, g, hg, InducedCategory.homMk f,
    fun e => hf (congrArg (fun u : S j ⟶ S j' ⊗ S g => u.hom) e)⟩

end Canon.LusztigSpecialisation

end
