import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.Bounds
import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.WeylModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelExistence.Structure
import Canon.Other.Proofs.Lemmas.QuantumGroup.SimpleAlcoveNegligible
import Canon.Other.Proofs.Lemmas.QuantumGroup.SimplyLacedAlcove
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Dimension
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Modularity
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightReflection
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightsIn

/-!
# The alcove family of a simply laced datum at a level

For a simply laced simple datum at `q = exp (π i / ℓ)`, `ℓ ≠ 30`, the Weyl modules of the
fundamental alcove split the quotient of tilting modules by negligible morphisms. Their weights lie
in one coset of the root lattice each, which grades the non-zero morphisms between their tensor
products, and a non-zero morphism from the unit bounds the weights of a dual.

## Main statements

* `Canon.LusztigSpecialisation.exists_isSplittingFamily_alcove`
* `Canon.LusztigSpecialisation.weight_sub_mem_rootWeights_of_hom`
* `Canon.LusztigSpecialisation.exists_rootHom_of_hom_unit`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {ℓ : ℕ}

section Weights

variable {ζ : ℂˣ} [(tiltingModules D ζ).IsMonoidal] [IsClosedUnderRightDuals (tiltingModules D ζ)]

omit [Fintype I] [IsClosedUnderRightDuals (tiltingModules D ζ)] in
/-- A non-zero morphism into a tensor product relates the greatest weights modulo the root
lattice. -/
theorem weight_sub_mem_rootWeights_of_hom {X Y Z : (tiltingModules D ζ).FullSubcategory}
    {a b c : I → ℤ} (hX : IsGreatestWeight D ζ X.obj a) (hY : IsGreatestWeight D ζ Y.obj b)
    (hZ : IsGreatestWeight D ζ Z.obj c) {f : Z ⟶ X ⊗ Y} (hf : f ≠ 0) :
    c - a - b ∈ D.rootWeights := by
  obtain ⟨μ, hμ, hμ'⟩ : ∃ μ, weightSpace D ζ Z.obj μ ≠ ⊥ ∧
      weightSpace D ζ (X ⊗ Y).obj μ ≠ ⊥ := by
    by_contra! h
    refine hf (hom_eq_zero_of_weightsIn (S := {μ | weightSpace D ζ (X ⊗ Y).obj μ ≠ ⊥})
      (fun μ hμ => by_contra fun h' => hμ (h μ h')) (fun μ hμ => hμ) f)
  obtain ⟨α, β, hα, hβ, rfl⟩ := exists_add_eq_of_weightSpace_tensorObj hμ'
  obtain ⟨x, -, rfl⟩ := hX.2.2 α hα
  obtain ⟨y, -, rfl⟩ := hY.2.2 β hβ
  obtain ⟨z, -, rfl⟩ := hZ.2.2 _ hμ
  rw [show α + β + D.weightLattice.rootHom z - (α + D.weightLattice.rootHom x) -
      (β + D.weightLattice.rootHom y) = D.weightLattice.rootHom (z - x - y) by
    rw [map_sub, map_sub]; abel]
  exact D.rootHom_mem_rootWeights _

omit [Fintype I] [(tiltingModules D ζ).IsMonoidal]
  [IsClosedUnderRightDuals (tiltingModules D ζ)] in
/-- A non-zero morphism to a simple module reaches all of its weights. -/
theorem weightSpace_ne_bot_of_hom {X Y : (tiltingModules D ζ).FullSubcategory} {b : I → ℤ}
    [IsSimpleModule (LusztigSpecialisation D ζ) Y.obj]
    (hY : weightSpace D ζ Y.obj b ≠ ⊥) {g : X ⟶ Y} (hg : g ≠ 0) :
    weightSpace D ζ X.obj b ≠ ⊥ := by
  have hsurj : Function.Surjective g.hom.hom.hom.hom := by
    let φ : X.obj →ₗ[LusztigSpecialisation D ζ] Y.obj :=
      { toFun := g.hom.hom.hom.hom
        map_add' := map_add _
        map_smul' := fun h x => FinDimModule.comm_apply g.hom h x }
    refine (LinearMap.surjective_or_eq_zero φ).resolve_right fun h0 => hg ?_
    exact ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext
      (LinearMap.ext fun x => LinearMap.congr_fun h0 x)))
  intro h0
  refine (mem_of_weightSpace_ne_bot (S := {ν | ν ≠ b}) (fun y => ?_) hY : b ≠ b) rfl
  obtain ⟨x, rfl⟩ := hsurj y
  have hx : x ∈ ⨆ ν, weightSpace D ζ X.obj ν := by rw [X.property.1]; trivial
  induction hx using Submodule.iSup_induction' with
  | mem ν x hx =>
    rcases eq_or_ne ν b with rfl | hν
    · rw [h0, Submodule.mem_bot] at hx
      rw [hx, map_zero]
      exact zero_mem _
    · exact Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem (show ν ∈ _ from hν)
        (hom_mem_weightSpace g.hom hx))
  | zero => rw [map_zero]; exact zero_mem _
  | add x x' _ _ h h' => rw [map_add]; exact add_mem h h'

omit [Fintype I] in
/-- If a simple module `Y` of greatest weight `b` pairs non-trivially with `X`, every Weyl
conjugate of `-b` lies below the greatest weight of `X`. -/
theorem exists_rootHom_of_hom_unit (hD : D.IsFiniteType)
    {X Y : (tiltingModules D ζ).FullSubcategory}
    {a b : I → ℤ} (hX : IsGreatestWeight D ζ X.obj a) (hY : IsGreatestWeight D ζ Y.obj b)
    [IsSimpleModule (LusztigSpecialisation D ζ) Y.obj]
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ D.weightLattice.weylGroup) :
    letI := DualClosed.rightRigidCategory (tiltingModules D ζ)
    ∀ f : 𝟙_ (tiltingModules D ζ).FullSubcategory ⟶ X ⊗ Y, f ≠ 0 →
      ∃ x : I →₀ ℤ, 0 ≤ x ∧ a = w (-b) + D.weightLattice.rootHom x := by
  let := DualClosed.rightRigidCategory (tiltingModules D ζ)
  intro f hf
  let g := (tensorLeftHomEquiv (𝟙_ _) X Xᘁ Y).symm f
  have hg : g ≠ 0 := fun h0 => hf <| by
    rw [← (tensorLeftHomEquiv (𝟙_ _) X Xᘁ Y).apply_symm_apply f]
    show (tensorLeftHomEquiv (𝟙_ _) X Xᘁ Y) g = 0
    rw [h0]
    simp [tensorLeftHomEquiv]
  let g' : Xᘁ ⟶ Y := (ρ_ Xᘁ).inv ≫ g
  have hg' : g' ≠ 0 := fun h0 => hg <| by
    rw [← cancel_epi (ρ_ Xᘁ).inv, Limits.comp_zero]
    exact h0
  have hb := weightSpace_ne_bot_of_hom hY.2.1 hg'
  exact hX.2.2 _ (weightSpace_weylGroup_ne_bot hw
    (weightSpace_ne_bot_of_rightDual hD X.property.1 hb))

end Weights

/-- The Weyl module of a weight of the alcove is simple and an indecomposable tilting module. -/
theorem isSimpleModule_of_alcove (hD : D.IsSimple) (hd : ∀ i, D.d i = 1) (hℓ : ℓ ≠ 0)
    {n : I → ℕ} (hn : (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ) :
    IsSimpleModule (LusztigSpecialisation D (D.levelRoot ℓ ^ D.weightDenominator)) (WeylModule D
        (D.levelRoot ℓ ^ D.weightDenominator) n) ∧
      IsHighestWeightTilting D (D.levelRoot ℓ ^ D.weightDenominator) (WeylModule D (D.levelRoot ℓ ^
          D.weightDenominator) n) n := by
  obtain ⟨word, hword⟩ := hD.1.exists_isLongestWord
  obtain ⟨i⟩ := hD.2.1
  have hgcd : D.symmetriserGcd = 1 := CartanDatum.symmetriserGcd_eq_one i (hd i)
  have hr : CartanDatum.reducedOrder (orderOf ((D.levelRoot ℓ ^ D.weightDenominator) ^
      D.symmetriserGcd)) = ℓ := by
    rw [hgcd, pow_one, CartanDatum.reducedOrder,
      ← orderOf_pow' (D.levelRoot ℓ ^ D.weightDenominator) two_ne_zero, D.orderOf_levelRoot_pow_sq
          hℓ]
  exact ⟨isSimpleModule_weylModule_of_mem_fundamentalAlcove hD rfl hword (hr.symm ▸ hn),
    isHighestWeightTilting_weylModule_of_mem_fundamentalAlcove hD rfl hword (hr.symm ▸ hn)⟩

/-- A tilting module outside the alcove is negligible. -/
theorem isNegligibleModule_of_not_alcove (hD : D.IsSimple) (hd : ∀ i, D.d i = 1) (hℓ : ℓ ≠ 0)
    (h0 : (0 : I → ℤ) ∈ D.fundamentalAlcove ℓ) {n : I → ℕ}
    (hn : (fun i => (n i : ℤ)) ∉ D.fundamentalAlcove ℓ)
    {T : FinDimModule ℂ (LusztigSpecialisation D (D.levelRoot ℓ ^ D.weightDenominator))} (hT :
        IsTypeOne D (D.levelRoot ℓ ^ D.weightDenominator) T)
    (hTn : IsHighestWeightTilting D (D.levelRoot ℓ ^ D.weightDenominator) T n) :
    IsNegligibleModule (isPivotalElement_pivotalElement (k := ℂ) (ζ := (D.levelRoot ℓ ^
        D.weightDenominator)) hD.1) T := by
  refine isNegligibleModule_of_notMem_fundamentalAlcove (hD.isNormalisedSimple hd)
    (D.orderOf_levelRoot_pow_sq hℓ) (fun h => absurd (one_dvd ℓ) (hD.lacingNumber_eq_one hd ▸ h))
    (fun _ => ?_) hn hT hTn
  obtain ⟨θ, hθ⟩ := hD.exists_isHighestRoot
  have hθd := hθ.coroot_nonneg hD.1
  have h2 := hθ.two_mul_weightPairing_weylVector
  have hφ := (hD.isHighestRoot_of_coroot_nonneg hd hθ.1 hθd).2
  have hlt := h0.2 θ θ hφ (by
    rw [CartanDatum.IsAlcoveWallRoot, hD.lacingNumber_eq_one hd, if_pos (one_dvd ℓ)]; exact hθ)
  rw [zero_add, h2, CartanDatum.form_self_eq_two hd hθ.1] at hlt
  rw [hD.lacingNumber_eq_one hd, one_mul]
  omega

variable [(tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).IsMonoidal]
    [IsClosedUnderRightDuals (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator))]
  [BraidedCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory]

/-- The Weyl modules of the alcove split the quotient by negligible morphisms. -/
theorem exists_isSplittingFamily_alcove (hD : D.IsSimple) (hd : ∀ i, D.d i = 1) (hℓ : ℓ ≠ 0)
    (h0 : (0 : I → ℤ) ∈ D.fundamentalAlcove ℓ) :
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
    ∃ w : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} →
        (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory,
      IsSplittingFamily ℂ (fun a =>
        (NegligibleQuotient.functor (tiltingModules D (D.levelRoot ℓ ^
            D.weightDenominator)).FullSubcategory).obj (w a)) ∧
      ∀ a, IsGreatestWeight D (D.levelRoot ℓ ^ D.weightDenominator) (w a).obj (fun i => (a.1 i :
          ℤ)) ∧
        IsSimpleModule (LusztigSpecialisation D (D.levelRoot ℓ ^ D.weightDenominator)) (w a).obj :=
            by
  let := DualClosed.rightRigidCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator))
  intro R hβ htw
  obtain ⟨word, hword⟩ := hD.1.exists_isLongestWord
  have hpiv := pivotalCategory_eq_of_isInverseRibbonAction hD.1 hword rfl (hβ word hword)
    (htw word hword)
  -- generalise the pivotal structure, so as to replace it by that of `K_{2ρ}`
  suffices key : ∀ P : PivotalCategory (tiltingModules D (D.levelRoot ℓ ^
      D.weightDenominator)).FullSubcategory,
      P = (letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := (D.levelRoot
          ℓ ^ D.weightDenominator)) hD.1)
        DualClosed.pivotalCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator))) →
      ∃ w : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} →
          (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory,
        IsSplittingFamily ℂ (fun a =>
          (NegligibleQuotient.functor (tiltingModules D (D.levelRoot ℓ ^
              D.weightDenominator)).FullSubcategory).obj (w a)) ∧
        ∀ a, IsGreatestWeight D (D.levelRoot ℓ ^ D.weightDenominator) (w a).obj (fun i => (a.1 i :
            ℤ)) ∧
          IsSimpleModule (LusztigSpecialisation D (D.levelRoot ℓ ^ D.weightDenominator)) (w a).obj
              by
    exact key _ hpiv
  intro P hP
  subst hP
  let := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := (D.levelRoot ℓ ^
      D.weightDenominator)) hD.1)
  let := DualClosed.pivotalCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator))
  obtain ⟨i⟩ := hD.2.1
  have hgcd : D.symmetriserGcd = 1 := CartanDatum.symmetriserGcd_eq_one i (hd i)
  set A : Set (I → ℕ) := {n | (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} with hA
  have hW : ∀ n ∈ A, ∀ T : (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory,
      IsHighestWeightTilting D (D.levelRoot ℓ ^ D.weightDenominator) T.obj n →
      Nonempty (T.obj ≃ₗ[LusztigSpecialisation D (D.levelRoot ℓ ^ D.weightDenominator)] WeylModule
          D (D.levelRoot ℓ ^ D.weightDenominator) n) := fun n hn T hT =>
    have := finiteDimensional_weylModule (ζ := (D.levelRoot ℓ ^ D.weightDenominator)) (n := n) hD.1
    hT.nonempty_linearEquiv hD.1 T.property.1 (isTypeOne_weylModule D (D.levelRoot ℓ ^
        D.weightDenominator) n)
      (isSimpleModule_of_alcove hD hd hℓ hn).2
  obtain ⟨T, hT, hs⟩ := exists_isSplittingFamily_tiltingQuotient hD.1 A
    (fun n hn => ⟨⟨weylModuleObject D (D.levelRoot ℓ ^ D.weightDenominator) hD.1 n,
        isTypeOne_weylModule D (D.levelRoot ℓ ^ D.weightDenominator) n,
      (isSimpleModule_of_alcove hD hd hℓ hn).2.1⟩, (isSimpleModule_of_alcove hD hd hℓ hn).2⟩)
    (fun n hn T hT => catDim_ne_zero_of_linearEquiv_weylModule hD hgcd T (hW n hn T hT).some
      (by rwa [D.orderOf_levelRoot_pow_sq hℓ]))
    (fun n T hi hm hn => catDim_eq_zero_of_isMaximalWeight hD.1 _
      (fun m hm' V hV hVm => isNegligibleModule_of_not_alcove hD hd hℓ h0 hm' hV hVm)
      n T hi hm hn)
  refine ⟨T, hs, fun a => ⟨(hT a).2.2, ?_⟩⟩
  have := (isSimpleModule_of_alcove hD hd hℓ a.2).1
  exact IsSimpleModule.congr (hW _ a.2 _ (hT a)).some

end Canon.LusztigSpecialisation

end
