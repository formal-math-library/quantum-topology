import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.AlcoveInduction
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.ExtremalSummand

/-!
# The generators of the level category

Modulo negligible morphisms the tilting module of a weight of the alcove that is neither minuscule
nor the highest short root maps non-trivially into the product of the one of a smaller weight of
the alcove with a minuscule one or that of the highest short root.

## Main statements

* `Canon.LusztigSpecialisation.exists_hom_tensor_generator`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon.LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {k ℓ : ℕ} {s ζ : ℂˣ}

/-- Outside the minuscule weights and the highest short root `φ`, each weight `j` of the alcove of
the level has a weight `j'` of smaller pairing with `2ρ` and a weight `g` among these with a
non-zero morphism from `T(j)` to `T(j') ⊗ T(g)` modulo negligible morphisms. -/
theorem exists_hom_tensor_generator (hD : D.IsNormalisedSimple)
    (hk : D.dualCoxeterNumber ≤ k) (hℓ : ℓ = D.lacingNumber * k)
    (hs : IsPrimitiveRoot s (2 * (ℓ * D.weightDenominator))) (hsζ : s ^ D.weightDenominator = ζ)
    {φ : I →₀ ℤ} (hφ : D.IsHighestShortRoot φ)
    [(tiltingModules D ζ).IsMonoidal] [IsClosedUnderRightDuals (tiltingModules D ζ)]
    [BraidedCategory (tiltingModules D ζ).FullSubcategory] :
    letI := DualClosed.rightRigidCategory (tiltingModules D ζ)
    ∀ [RibbonCategory (tiltingModules D ζ).FullSubcategory],
    (RibbonCategory.pivotalCategory : PivotalCategory (tiltingModules D ζ).FullSubcategory) =
      (letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := ζ) hD.1.1)
       DualClosed.pivotalCategory (tiltingModules D ζ)) →
    ∀ (T : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} →
        (tiltingModules D ζ).FullSubcategory),
      (∀ n, IsHighestWeightTilting D ζ (T n).obj n.1) →
    ∀ j : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ},
      ¬(2 * D.weightPairing (fun i => (j.1 i : ℤ)) φ ≤ D.form φ φ ∨
          (fun i => (j.1 i : ℤ)) = D.weightLattice.rootHom φ) →
      ∃ j' : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ},
        (D.weightPairing (fun i => (j'.1 i : ℤ)) D.twoRho).toNat <
            (D.weightPairing (fun i => (j.1 i : ℤ)) D.twoRho).toNat ∧
        ∃ g : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ},
          (2 * D.weightPairing (fun i => (g.1 i : ℤ)) φ ≤ D.form φ φ ∨
            (fun i => (g.1 i : ℤ)) = D.weightLattice.rootHom φ) ∧
          ∃ f : (NegligibleQuotient.functor _).obj (T j) ⟶
              (NegligibleQuotient.functor _).obj (T j' ⊗ T g), f ≠ 0 := by
  let := DualClosed.rightRigidCategory (tiltingModules D ζ)
  intro R hpiv T hT j hj
  have hd : ∀ {z : I → ℤ}, z ∈ D.fundamentalAlcove ℓ → ∀ i, 0 ≤ z i := fun {z} hz i => by
    have := hz.1 i
    change 0 < z i + 1 at this
    omega
  have hne : (fun i => (j.1 i : ℤ)) ≠ 0 := fun e => hj <| Or.inl <| by
    rw [e]
    have h0 : D.weightPairing (0 : I → ℤ) φ = 0 := by
      have := CartanDatum.weightPairing_add_left (D := D) (0 : I → ℤ) 0 φ
      rw [add_zero] at this
      omega
    linarith [hD.1.1.form_self_pos hφ.mem_positiveRoots]
  obtain ⟨ν, κ, hν, hκ, hgen, hlt, w, hw, e⟩ :=
    hD.1.exists_generator_step ⟨k, hℓ⟩ hφ j.2 hne
  lift ν to I → ℕ using hd hν
  lift κ to I → ℕ using hd hκ
  have h0 := CartanDatum.weightPairing_twoRho_nonneg (D := D) (μ := fun i => (ν i : ℤ)) fun i =>
    hd hν i
  refine ⟨⟨ν, hν⟩, (Int.toNat_lt_toNat (lt_of_le_of_lt h0 hlt)).2 hlt, ⟨κ, hκ⟩, hgen, ?_⟩
  have hone := finrank_hom_tiltingQuotient_extremal hD hk hℓ hs hsζ hpiv hν hκ j.2 hw e
    (T ⟨ν, hν⟩) (T ⟨κ, hκ⟩) (T j) (hT _) (hT _) (hT _)
  have : Nontrivial ((NegligibleQuotient.functor _).obj (T j) ⟶
      (NegligibleQuotient.functor _).obj (T ⟨ν, hν⟩ ⊗ T ⟨κ, hκ⟩)) :=
    Module.nontrivial_of_finrank_eq_succ (n := 0) (R := ℂ) hone
  exact exists_ne 0

end Canon.LusztigSpecialisation

end
