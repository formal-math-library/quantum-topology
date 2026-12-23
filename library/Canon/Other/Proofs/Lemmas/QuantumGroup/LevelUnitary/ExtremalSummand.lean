import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.ExtremalFusion
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.AlcoveTilting
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.FusionRule

/-!
# Extremal summands in the level category

At a root of order `2 ℓ`, `ℓ = m k` with `k ≥ h^∨`, let `a`, `b` and `c = a + w b` be weights of the
fundamental alcove, `w` in the Weyl group. Modulo negligible morphisms `T(c)` occurs exactly once
in `T(a) ⊗ T(b)`.

## Main statements

* `Canon.LusztigSpecialisation.finrank_hom_tiltingQuotient_extremal`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon

namespace CartanDatum

variable {I : Type*} {D : CartanDatum I}

/-- The tensor multiplicities are symmetric. -/
theorem IsFiniteType.tensorMultiplicity_comm (h : D.IsFiniteType) (l m : I → ℤ) :
    D.tensorMultiplicity l m = D.tensorMultiplicity m l :=
  h.tensorMultiplicity_eq (h.tensorMultiplicity_spec m l).1
    (by rw [mul_comm]; exact (h.tensorMultiplicity_spec m l).2)

end CartanDatum

namespace LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {k ℓ : ℕ} {s ζ : ℂˣ}

/-- Modulo negligible morphisms the tilting module of `a + w b` occurs once in the tensor product
of those of `a` and `b`, all three weights lying in the alcove of the level. -/
theorem finrank_hom_tiltingQuotient_extremal (hD : D.IsNormalisedSimple)
    (hk : D.dualCoxeterNumber ≤ k) (hℓ : ℓ = D.lacingNumber * k)
    (hs : IsPrimitiveRoot s (2 * (ℓ * D.weightDenominator))) (hsζ : s ^ D.weightDenominator = ζ)
    [(tiltingModules D ζ).IsMonoidal]
    [IsClosedUnderRightDuals (tiltingModules D ζ)]
    [BraidedCategory (tiltingModules D ζ).FullSubcategory] :
    letI := DualClosed.rightRigidCategory (tiltingModules D ζ)
    ∀ [RibbonCategory (tiltingModules D ζ).FullSubcategory],
    (RibbonCategory.pivotalCategory : PivotalCategory
        (tiltingModules D ζ).FullSubcategory) =
      (letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement
          (ζ := ζ) hD.1.1)
       DualClosed.pivotalCategory (tiltingModules D ζ)) →
    ∀ {a b c : I → ℕ}, (fun i => (a i : ℤ)) ∈ D.fundamentalAlcove ℓ →
      (fun i => (b i : ℤ)) ∈ D.fundamentalAlcove ℓ →
      (fun i => (c i : ℤ)) ∈ D.fundamentalAlcove ℓ →
      ∀ {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}, w ∈ D.weightLattice.weylGroup →
      (fun i => (c i : ℤ)) = (fun i => (a i : ℤ)) + w (fun i => (b i : ℤ)) →
      ∀ A B C : (tiltingModules D ζ).FullSubcategory,
        IsHighestWeightTilting D ζ A.obj a →
        IsHighestWeightTilting D ζ B.obj b →
        IsHighestWeightTilting D ζ C.obj c →
        Module.finrank ℂ ((NegligibleQuotient.functor _).obj C ⟶
          (NegligibleQuotient.functor _).obj (A ⊗ B)) = 1 := by
  let := DualClosed.rightRigidCategory (tiltingModules D ζ)
  intro R hpiv a b c ha hb hc w hw e A B C hA hB hC
  -- generalise the pivotal structure, so as to replace it by that of `K_{2ρ}`
  suffices key : ∀ P : PivotalCategory (tiltingModules D ζ).FullSubcategory,
      P = (letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := ζ) hD.1.1)
        DualClosed.pivotalCategory (tiltingModules D ζ)) →
      ∀ _ : IsSpherical (tiltingModules D ζ).FullSubcategory,
      Module.finrank ℂ ((NegligibleQuotient.functor _).obj C ⟶
        (NegligibleQuotient.functor _).obj (A ⊗ B)) = 1 by
    exact key _ hpiv inferInstance
  intro P hP
  subst hP
  intro _
  let := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := ζ) hD.1.1)
  let := DualClosed.pivotalCategory (tiltingModules D ζ)
  have hfin := hD.1.1
  obtain ⟨word, hword⟩ := hfin.exists_isLongestWord
  have hℓ0 := level_pos hD hk hℓ
  have hL := D.weightDenominator_pos
  have hordg := orderOf_pow_symmetriserGcd hD hk hℓ hs hsζ
  have hl : CartanDatum.reducedOrder (2 * ℓ) = ℓ := by
    rw [CartanDatum.reducedOrder, Nat.gcd_eq_right (Dvd.intro _ rfl),
      Nat.mul_div_cancel_left _ two_pos]
  set S : Set (I → ℕ) := {n | (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} with hS
  have hweyl : ∀ n ∈ S, IsHighestWeightTilting D ζ (WeylModule D ζ n) n := fun n hn =>
    isHighestWeightTilting_weylModule_alcove hD hk hℓ hs hsζ hn
  have hex : ∀ n ∈ S, ∃ T : (tiltingModules D ζ).FullSubcategory,
      IsHighestWeightTilting D ζ T.obj n := fun n hn =>
    ⟨⟨weylModuleObject D ζ hfin n, isTypeOne_weylModule D ζ n, (hweyl n hn).1⟩, hweyl n hn⟩
  have hW : ∀ n ∈ S, ∀ T : (tiltingModules D ζ).FullSubcategory,
      IsHighestWeightTilting D ζ T.obj n →
      Nonempty (T.obj ≃ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n) := fun _ hn T hT =>
    nonempty_linearEquiv_weylModule_alcove hD hk hℓ hs hsζ hn T hT
  have hne : ∀ n ∈ S, ∀ T : (tiltingModules D ζ).FullSubcategory,
      IsHighestWeightTilting D ζ T.obj n → catDim T ≠ 0 := catDim_ne_zero_alcove hD hk hℓ hs hsζ
  have hneg := isNegligibleModule_outside_alcove hD hk hℓ hs hsζ
  have hzero : ∀ (n : I → ℕ) (T : (tiltingModules D ζ).FullSubcategory),
      IsIndecomposableModule (LusztigSpecialisation D ζ) T.obj →
      IsMaximalWeight D ζ T.obj (fun i => (n i : ℤ)) → n ∉ S → catDim T = 0 :=
    catDim_eq_zero_of_isMaximalWeight hfin S hneg
  have hwalls : ∀ n ∈ S, ∀ v ∈ D.weightLattice.weylGroup, ∀ i,
      |v ((fun i => (n i : ℤ)) + D.weylVector) i| < D.translationMultiple (2 * ℓ) i :=
    fun n hn v hv i => hD.1.abs_apply_lt_translationMultiple (by rwa [hl]) hv i
  have hfins : IsOfFinOrder s :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, hs.pow_eq_one⟩
  have hsum := finrank_hom_tiltingQuotient (l := 2 * ℓ) hfin S hex hne hzero hW hwalls c hc
    (fun n V hi hm hn => by
      have hV : IsTypeOne D ζ V.obj := V.property.1
      have h := finsum_weylMultiplicity_eq_zero_of_isNegligibleModule (s := s)
        (word := word) hfin hsζ hfins hV V.property.2.1 hi (fun ν => by
          have := finiteDimensional_weylModule (ζ := ζ) (n := ν) hfin
          exact exists_isRMatrixAction_commute_monodromy hfin hword hsζ hV
            (isTypeOne_weylModule D ζ ν))
        (hneg n hn V.obj hV (V.property.2.isHighestWeightTilting hfin hV hi hm))
        (fun i => (c i : ℤ))
      rwa [hordg] at h) C hC (A ⊗ B)
  have hext := hD.1.affineAlternatingSum_tensorMultiplicity_extremal (l := 2 * ℓ)
    (μ := fun i => (c i : ℤ)) (ν := fun i => (a i : ℤ)) (κ := fun i => (b i : ℤ))
    (fun i => Int.natCast_nonneg (b i)) (by rwa [hl]) (by rwa [hl]) hw e
  have hterm : ∀ κ, weylMultiplicity D ζ (A ⊗ B).obj κ =
      D.tensorMultiplicity (fun i => (b i : ℤ)) (fun i => (a i : ℤ)) κ := fun κ => by
    rw [hfin.tensorMultiplicity_comm]
    exact weylMultiplicity_tensor_eq_tensorMultiplicity hfin A.property.1 B.property.1
      (hW a ha A hA) (hW b hb B hB) κ
  exact_mod_cast hsum.trans
    ((finsum_congr fun v => congrArg (_ * ·) (hterm _)).trans hext)

end LusztigSpecialisation

end Canon

end
