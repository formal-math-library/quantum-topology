import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.Bounds
import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.WeylModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.NegligibleAlternatingSum
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuotientMultiplicity
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Dimension
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Modularity

/-!
# The fusion rules of the quotient of tilting modules

For a simple datum and a root of unity of odd order `ℓ`, suppose the indecomposable tilting modules
with a maximal weight outside the fundamental alcove at `ℓ` are negligible. Then the quotient of
tilting modules by negligible morphisms is a fusion category with the Weyl modules of the alcove as
simple objects, and its multiplicities are the alternating sums over the affine Weyl group of the
classical tensor multiplicities.

## Main statements

* `Canon.LusztigSpecialisation.exists_fusionRules_tiltingQuotient`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon.LusztigSpecialisation

variable {I : Type} {D : CartanDatum I} {ζ : ℂˣ}

variable [Fintype I] {s : ℂˣ} {word : List I} {ℓ : ℕ}

/-- The fusion rules of the quotient of tilting modules, given that the indecomposable tilting
modules with a maximal weight outside the alcove are negligible. -/
theorem exists_fusionRules_tiltingQuotient (hD : D.IsSimple) (hgcd : D.symmetriserGcd = 1)
    (hℓ : orderOf ζ = ℓ) (hodd : Odd ℓ) (hs : s ^ D.weightDenominator = ζ)
    (hword : D.IsLongestWord word)
    (hout : ∀ (n : I → ℕ) (V : FinDimModule ℂ (LusztigSpecialisation D ζ)),
      IsTypeOne D ζ V → IsTilting D ζ V → IsIndecomposableModule (LusztigSpecialisation D ζ) V →
      IsMaximalWeight D ζ V (fun i => (n i : ℤ)) →
      (fun i => (n i : ℤ)) ∉ D.fundamentalAlcove ℓ →
      IsNegligibleModule (isPivotalElement_pivotalElement (k := ℂ) (ζ := ζ) hD.1) V)
    [(tiltingModules D ζ).IsMonoidal] [IsClosedUnderRightDuals (tiltingModules D ζ)]
    [BraidedCategory (tiltingModules D ζ).FullSubcategory] :
    letI := DualClosed.rightRigidCategory (tiltingModules D ζ)
    ∀ [RibbonCategory (tiltingModules D ζ).FullSubcategory],
    (RibbonCategory.pivotalCategory : PivotalCategory (tiltingModules D ζ).FullSubcategory) =
      (letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := ζ) hD.1)
       DualClosed.pivotalCategory (tiltingModules D ζ)) →
    ∃ (_ : IsNormalMonoCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (_ : IsNormalEpiCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (_ : HasFiniteProducts (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (_ : HasKernels (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (_ : HasCokernels (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (L : LeftRigidCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory)),
      letI : Abelian (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) := {}
      letI : RigidCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) :=
        { L with }
      ∃ (_ : IsFusionCategory ℂ (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
        (T : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} →
          (tiltingModules D ζ).FullSubcategory)
        (_ : ∀ n, Simple
          ((NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory).obj (T n))),
        (∀ n, IsHighestWeightTilting D ζ (T n).obj n.1) ∧
        Function.Bijective (fun n =>
          SimpleClass.mk
            ((NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory).obj (T n))) ∧
        ∀ a b c : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ},
          let dot : D.affineWeylGroup ℓ → I → ℤ :=
            fun w => w.1 ((fun i => (c.1 i : ℤ)) + D.weylVector) - D.weylVector
          let term : D.affineWeylGroup ℓ → ℤ := fun w =>
            (LinearEquiv.det w.1.linear : ℤ) *
              D.tensorMultiplicity (fun i => (a.1 i : ℤ)) (fun i => (b.1 i : ℤ)) (dot w)
          (Function.support term).Finite ∧
          (multiplicity ℂ
            ((NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory).obj (T a) ⊗
              (NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory).obj (T b))
            (SimpleClass.mk
              ((NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory).obj
                (T c))) : ℤ) = ∑ᶠ w, term w := by
  let := DualClosed.rightRigidCategory (tiltingModules D ζ)
  intro R hpiv
  -- generalise the pivotal structure, so as to replace it by that of `K_{2ρ}`
  suffices key : ∀ P : PivotalCategory (tiltingModules D ζ).FullSubcategory,
      P = (letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := ζ) hD.1)
        DualClosed.pivotalCategory (tiltingModules D ζ)) →
      ∀ _ : IsSpherical (tiltingModules D ζ).FullSubcategory,
      ∃ (_ : IsNormalMonoCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (_ : IsNormalEpiCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (_ : HasFiniteProducts (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (_ : HasKernels (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (_ : HasCokernels (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (L : LeftRigidCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory)),
      letI : Abelian (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) := {}
      letI : RigidCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) :=
        { L with }
      ∃ (_ : IsFusionCategory ℂ (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
        (T : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} →
          (tiltingModules D ζ).FullSubcategory)
        (_ : ∀ n, Simple
          ((NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory).obj (T n))),
        (∀ n, IsHighestWeightTilting D ζ (T n).obj n.1) ∧
        Function.Bijective (fun n =>
          SimpleClass.mk
            ((NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory).obj (T n))) ∧
        ∀ a b c : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ},
          let dot : D.affineWeylGroup ℓ → I → ℤ :=
            fun w => w.1 ((fun i => (c.1 i : ℤ)) + D.weylVector) - D.weylVector
          let term : D.affineWeylGroup ℓ → ℤ := fun w =>
            (LinearEquiv.det w.1.linear : ℤ) *
              D.tensorMultiplicity (fun i => (a.1 i : ℤ)) (fun i => (b.1 i : ℤ)) (dot w)
          (Function.support term).Finite ∧
          (multiplicity ℂ
            ((NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory).obj (T a) ⊗
              (NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory).obj (T b))
            (SimpleClass.mk
              ((NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory).obj
                (T c))) : ℤ) = ∑ᶠ w, term w by
    exact key _ hpiv inferInstance
  intro P hP
  subst hP
  intro _
  let := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := ζ) hD.1)
  let := DualClosed.pivotalCategory (tiltingModules D ζ)
  have hC := tiltingModules_isAdditiveSpherical (k := ℂ) (ζ := ζ) hD.1
  -- the parameters
  have hred : CartanDatum.reducedOrder ℓ = ℓ := by
    rw [CartanDatum.reducedOrder, Nat.coprime_iff_gcd_eq_one.1 hodd.coprime_two_right, Nat.div_one]
  have hord : orderOf (ζ ^ D.symmetriserGcd) = ℓ := by rw [hgcd, pow_one, hℓ]
  have hsq : orderOf (ζ ^ 2) = ℓ := by rw [orderOf_pow' ζ two_ne_zero, hℓ]; exact hred
  have hfin : IsOfFinOrder s := by
    refine IsOfFinOrder.of_pow (n := D.weightDenominator) ?_ D.weightDenominator_pos.ne'
    rw [hs]
    exact orderOf_pos_iff.1 (hℓ ▸ hodd.pos)
  set A : Set (I → ℕ) := {n | (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} with hA
  have : Finite A := (hD.finite_natCast_mem_fundamentalAlcove ℓ).to_subtype
  have := Fintype.ofFinite A
  -- the modules of the alcove are Weyl modules
  have hWT : ∀ n ∈ A, IsHighestWeightTilting D ζ (WeylModule D ζ n) n := fun n hn =>
    isHighestWeightTilting_weylModule_of_mem_fundamentalAlcove hD hs hword
      (by rwa [hord, hred])
  let T₀ : A → (tiltingModules D ζ).FullSubcategory := fun n =>
    ⟨weylModuleObject D ζ hD.1 n.1, isTypeOne_weylModule D ζ n.1, (hWT n.1 n.2).1⟩
  have hex : ∀ n ∈ A, ∃ T : (tiltingModules D ζ).FullSubcategory,
      IsHighestWeightTilting D ζ T.obj n := fun n hn => ⟨T₀ ⟨n, hn⟩, hWT n hn⟩
  have hW : ∀ n ∈ A, ∀ T : (tiltingModules D ζ).FullSubcategory,
      IsHighestWeightTilting D ζ T.obj n →
      Nonempty (T.obj ≃ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n) := fun n hn T hT =>
    have := finiteDimensional_weylModule (ζ := ζ) (n := n) hD.1
    hT.nonempty_linearEquiv hD.1 T.property.1 (isTypeOne_weylModule D ζ n) (hWT n hn)
  have hne : ∀ n ∈ A, ∀ T : (tiltingModules D ζ).FullSubcategory,
      IsHighestWeightTilting D ζ T.obj n → catDim T ≠ 0 := fun n hn T hT =>
    catDim_ne_zero_of_linearEquiv_weylModule hD hgcd T (hW n hn T hT).some (by rwa [hsq])
  have hzero : ∀ (n : I → ℕ) (T : (tiltingModules D ζ).FullSubcategory),
      IsIndecomposableModule (LusztigSpecialisation D ζ) T.obj →
      IsMaximalWeight D ζ T.obj (fun i => (n i : ℤ)) → n ∉ A → catDim T = 0 :=
    fun n T hi hm hn => catDim_eq_zero_of_isNegligibleModule hD.1 T
      (hout n T.obj T.property.1 T.property.2 hi hm hn)
  obtain ⟨T, hT, hs'⟩ := exists_isSplittingFamily_tiltingQuotient hD.1 A hex hne hzero
  obtain ⟨hNM, hNE, hFP, hK, hCK, L, hF⟩ := exists_isFusionCategory_tiltingQuotient hD.1 T hs'
  let F := NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory
  have hsimple : ∀ n, Simple (F.obj (T n)) := hs'.simple
  let : Abelian (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) := {}
  let : RigidCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) := { L with }
  refine ⟨hNM, hNE, hFP, hK, hCK, L, hF, T, hsimple, hT, hs'.bijective_simpleClass_mk,
    fun a b c => ?_⟩
  have hterm : ∀ κ, weylMultiplicity D ζ (T a ⊗ T b).obj κ =
      D.tensorMultiplicity (fun i => (a.1 i : ℤ)) (fun i => (b.1 i : ℤ)) κ :=
    weylMultiplicity_tensor_eq_tensorMultiplicity hD.1 (T a).property.1 (T b).property.1
      (hW _ a.2 _ (hT a)) (hW _ b.2 _ (hT b))
  refine ⟨hD.1.finite_support_affineAlternatingSum _ _, ?_⟩
  rw [multiplicity_mk_eq_finrank_hom]
  refine (finrank_hom_tiltingQuotient (l := ℓ) hD.1 A hex hne hzero hW
    (fun n hn w hw i => hD.abs_apply_lt_translationMultiple (by rwa [hred]) hw i) c.1 c.2
    (fun n V hi hm hn => ?_) (T c) (hT c) (T a ⊗ T b)).trans
    (finsum_congr fun w => by rw [hterm])
  have hV : IsTypeOne D ζ V.obj := V.property.1
  have h := finsum_weylMultiplicity_eq_zero_of_isNegligibleModule (s := s) (word := word) hD.1 hs
    hfin hV V.property.2.1 hi (fun ν => by
      have := finiteDimensional_weylModule (ζ := ζ) (n := ν) hD.1
      exact exists_isRMatrixAction_commute_monodromy hD.1 hword hs hV
        (isTypeOne_weylModule D ζ ν))
    (hout n V.obj hV V.property.2 hi hm hn) (fun i => (c.1 i : ℤ))
  rw [hord] at h
  exact h

end Canon.LusztigSpecialisation

end
