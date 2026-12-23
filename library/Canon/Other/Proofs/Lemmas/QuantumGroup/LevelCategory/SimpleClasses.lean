import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.WeylModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelCategory.PositiveTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelExistence.Structure
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuotientMultiplicity
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.LevelClasses
import Canon.Other.Proofs.Lemmas.QuantumGroup.SimpleAlcoveNegligible
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Dimension
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Modularity

/-!
# The simple objects of a level category and their dimensions

A category equivalent to `G_k`, at a multiple `ℓ` of the lacing number that is at least the lacing
number times the dual Coxeter number, is split by one object for each weight of the alcove, and
the dimension of each of them is a positive real.

## Main results

* `Canon.LusztigSpecialisation.exists_pos_dim_splittingFamily_alcove`
* `Canon.LusztigSpecialisation.exists_pos_dim_splittingFamily_of_isLevelCategory`
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon.LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {ℓ : ℕ}

/-- The parameter `q` of the level `ℓ` is `exp (π i / ℓ)`. -/
lemma val_levelRoot_pow_weightDenominator :
    ((D.levelRoot ℓ ^ D.weightDenominator : ℂˣ) : ℂ) = Complex.exp (Real.pi * Complex.I / ℓ) := by
  rw [Units.val_pow_eq_pow_val, CartanDatum.levelRoot, Units.val_mk0, ← Complex.exp_nat_mul]
  congr 1
  have : (D.weightDenominator : ℂ) ≠ 0 := Nat.cast_ne_zero.2 D.weightDenominator_pos.ne'
  field_simp

omit [Fintype I] in
/-- The dimension of a tilting module isomorphic to a Weyl module is the trace of `K_{2ρ}` on the
latter. -/
theorem catDim_eq_trace_of_linearEquiv_weylModule {ζ : ℂˣ} (hD : D.IsFiniteType)
    [(tiltingModules D ζ).IsMonoidal] [IsClosedUnderRightDuals (tiltingModules D ζ)]
    (X : (tiltingModules D ζ).FullSubcategory) {n : I → ℕ}
    (e : X.obj ≃ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n) :
    letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := ζ) hD)
    letI := DualClosed.rightRigidCategory (tiltingModules D ζ)
    letI := DualClosed.pivotalCategory (tiltingModules D ζ)
    catDim X = LinearMap.trace ℂ (WeylModule D ζ n)
      (Algebra.lsmul ℂ ℂ (WeylModule D ζ n) (pivotalElement D ζ)) • 𝟙 _ := by
  let := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := ζ) hD)
  let := DualClosed.rightRigidCategory (tiltingModules D ζ)
  let := DualClosed.pivotalCategory (tiltingModules D ζ)
  rw [← catTrace_id]
  refine ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext
    (LinearMap.ext_ring ?_)))
  have h : LinearMap.trace ℂ X.obj (X.obj.action (pivotalElement D ζ)) =
      LinearMap.trace ℂ (WeylModule D ζ n)
        (Algebra.lsmul ℂ ℂ (WeylModule D ζ n) (pivotalElement D ζ)) := by
    rw [← LinearMap.trace_conj' _ (e.restrictScalars ℂ)]
    congr 1
    ext w
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact (LinearMap.map_smul e.toLinearMap (pivotalElement D ζ) (e.symm w)).trans
      (congrArg (fun z => pivotalElement D ζ • z) (e.apply_symm_apply w))
  refine Eq.trans ((FGModuleCatPivotal.catTrace_eq_trace ℂ X.obj.toFGModuleCat
      (𝟙 _ ≫ FGModuleCat.ofHom (X.obj.action (pivotalElement D ζ)))).trans h) ?_
  show (_ : ℂ) = _ * (1 : ℂ)
  exact (mul_one _).symm

variable [(tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).IsMonoidal]
  [IsClosedUnderRightDuals (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator))]
  [BraidedCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory]

/-- The Weyl modules of the alcove split the quotient by negligible morphisms, and their
dimensions are positive reals. -/
theorem exists_pos_dim_splittingFamily_alcove (hD : D.IsNormalisedSimple)
    (hdvd : D.lacingNumber ∣ ℓ) (hle : D.lacingNumber * D.dualCoxeterNumber ≤ ℓ) :
    letI := DualClosed.rightRigidCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator))
    ∀ [RibbonCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory],
    (∀ word : List I, D.IsLongestWord word →
      ∀ X Y : (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory,
      IsRMatrixCommutor D (D.levelRoot ℓ ^ D.weightDenominator) (D.levelRoot ℓ) word X.obj Y.obj
        (β_ X Y).hom.hom.hom.hom.hom) →
    (∀ word : List I, D.IsLongestWord word →
      ∀ X : (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory,
      IsInverseRibbonAction D (D.levelRoot ℓ ^ D.weightDenominator) (D.levelRoot ℓ) word X.obj
        (RibbonCategory.twist X).hom.hom.hom.hom.hom) →
    ∃ T : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} →
        (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory,
      IsSplittingFamily ℂ (fun a => (NegligibleQuotient.functor
        (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory).obj (T a)) ∧
      ∀ a, ∃ r : ℝ, 0 < r ∧ catDim (T a) = (r : ℂ) • 𝟙 _ := by
  set ζ := D.levelRoot ℓ ^ D.weightDenominator with hζdef
  let := DualClosed.rightRigidCategory (tiltingModules D ζ)
  intro R hβ htw
  obtain ⟨word, hword⟩ := hD.1.1.exists_isLongestWord
  have hpiv := pivotalCategory_eq_of_isInverseRibbonAction hD.1.1 hword hζdef.symm (hβ word hword)
    (htw word hword)
  suffices key : ∀ P : PivotalCategory (tiltingModules D ζ).FullSubcategory,
      P = (letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := ζ) hD.1.1)
        DualClosed.pivotalCategory (tiltingModules D ζ)) →
      ∃ T : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} →
          (tiltingModules D ζ).FullSubcategory,
        IsSplittingFamily ℂ (fun a => (NegligibleQuotient.functor
          (tiltingModules D ζ).FullSubcategory).obj (T a)) ∧
        ∀ a, ∃ r : ℝ, 0 < r ∧ catDim (T a) = (r : ℂ) • 𝟙 _ by
    exact key _ hpiv
  intro P hP
  subst hP
  let := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := ζ) hD.1.1)
  let := DualClosed.pivotalCategory (tiltingModules D ζ)
  have h0 := hD.1.zero_mem_fundamentalAlcove hdvd hle
  have hℓ : ℓ ≠ 0 := by
    rintro rfl
    obtain ⟨θ, hθ⟩ := hD.1.exists_isHighestRoot
    have := hD.weightPairing_lt_level hdvd h0 hθ.1
    omega
  have hord : orderOf (ζ ^ 2) = ℓ := D.orderOf_levelRoot_pow_sq hℓ
  have hg := hD.symmetriserGcd_eq_one
  have hW : ∀ n : I → ℕ, (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ →
      IsHighestWeightTilting D ζ (WeylModule D ζ n) n := fun n hn =>
    isHighestWeightTilting_weylModule_of_mem_fundamentalAlcove hD.1 hζdef.symm hword (by
      rw [hg, pow_one, CartanDatum.reducedOrder, ← orderOf_pow' ζ two_ne_zero, hord]
      exact hn)
  set A : Set (I → ℕ) := {n | (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}
  have hequiv : ∀ (n : I → ℕ) (U : (tiltingModules D ζ).FullSubcategory), n ∈ A →
      IsHighestWeightTilting D ζ U.obj n →
      Nonempty (U.obj ≃ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n) := fun n U hn hU =>
    have := finite_weylModule_of_isFiniteType (ζ := ζ) hD.1.1 n
    hU.nonempty_linearEquiv hD.1.1 U.property.1 (isTypeOne_weylModule D ζ n) (hW n hn)
  obtain ⟨T, hT, hs⟩ := exists_isSplittingFamily_tiltingQuotient hD.1.1 A
    (fun n hn => ⟨⟨weylModuleObject D ζ hD.1.1 n, isTypeOne_weylModule D ζ n, (hW n hn).1⟩,
      hW n hn⟩)
    (fun n hn U hU => catDim_ne_zero_of_linearEquiv_weylModule hD.1 hg U (hequiv n U hn hU).some
      (by rwa [hord]))
    (fun n U hi hm hn => catDim_eq_zero_of_isMaximalWeight hD.1.1 A
      (fun m hm' V hV hVm => isNegligibleModule_of_notMem_fundamentalAlcove hD hord
        (fun h => absurd hdvd h) (fun _ => hle) hm' hV hVm) n U hi hm hn)
  refine ⟨T, hs, fun a => ?_⟩
  obtain ⟨r, hr, e⟩ := exists_pos_trace_pivotalElement_weylModule hD hdvd h0
    (hζdef ▸ val_levelRoot_pow_weightDenominator) a.2
  exact ⟨r, hr, (catDim_eq_trace_of_linearEquiv_weylModule hD.1.1 (T a)
    (hequiv _ _ a.2 (hT a)).some).trans (by rw [e])⟩

omit [(tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).IsMonoidal]
  [IsClosedUnderRightDuals (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator))]
  [BraidedCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory] in
/-- A category of a normalised simple datum at a level, with all weights, is split by one object
for each weight of the alcove, each of positive real dimension. -/
theorem exists_pos_dim_splittingFamily_of_isLevelCategory {C : Type 1} [Category.{0} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [RibbonCategory C] (hD : D.IsNormalisedSimple) (hdvd : D.lacingNumber ∣ ℓ)
    (hle : D.lacingNumber * D.dualCoxeterNumber ≤ ℓ) (h : IsLevelCategory D ℓ Set.univ C) :
    ∃ s : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} → C,
      IsSplittingFamily ℂ s ∧ ∀ a, ∃ r : ℝ, 0 < r ∧ catDim (s a) = (r : ℂ) • 𝟙 (𝟙_ C) := by
  obtain ⟨-, -, -, -, h1, h2, hB, hT, hR, hθ, F, hM, hF, hFa, hFl, hFf, hFt, hess⟩ := h
  let P := tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)
  let := DualClosed.rightRigidCategory P
  obtain ⟨T, hs, hd⟩ := exists_pos_dim_splittingFamily_alcove hD hdvd hle hR hθ
  choose r hr hd using hd
  let Q := NegligibleQuotient.functor P.FullSubcategory
  have : F.EssSurj := ⟨fun Y => (hess Y).2 ⟨Y.as, fun _ _ => trivial, ⟨Iso.refl _⟩⟩⟩
  have : F.IsEquivalence := {}
  have hQ (a) : catDim (Q.obj (T a)) = (r a : ℂ) • 𝟙 (𝟙_ _) := by
    refine Eq.trans (NegligibleQuotient.isRibbonFunctor_functor.map_catDim (T a)).symm ?_
    rw [hd a, NegligibleQuotient.map_smul]
    simp only [Linear.smul_comp, Linear.comp_smul]
    exact congrArg _ (Functor.Monoidal.ε_η (F := Q))
  obtain ⟨s, hs1, hs2, -⟩ := hF.exists_splittingFamily hs hQ
  exact ⟨s, hs1, fun a => ⟨r a, hr a, hs2 a⟩⟩

end Canon.LusztigSpecialisation

end
