import Canon.CategoryTheory.Monoidal.AlgebraObject.Commutative
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.SignAlgebra
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.TensorCat.RigidAlgebra

/-!
# Tests for rigid algebras

For a connected commutative algebra of a ribbon category the notion is
`CategoryTheory.MonObj.IsRigid`.  In the representations of the group with two elements:

* the trivial line is a rigid algebra, and so is `𝟙 ⊕ sign` with `sign · sign = 1`;
* with the parity as twist the latter has dimension zero and is not rigid;
* multiplication by `2`, which is no ribbon structure, makes no algebra rigid, not even the
  trivial line;
* with `sign · sign = 0` the pairing degenerates;
* the split algebra on two trivial lines is not connected;
* in super vector spaces the Clifford algebra `𝟙 ⊕ f` is not commutative.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj BraidRep FrobeniusSchur

namespace TensorCat.RigidAlgebraSanity

section Link

universe w v u

/-- For a connected commutative algebra of a category with a ribbon structure this is rigidity
`CategoryTheory.MonObj.IsRigid`, whose pairing uses the only left inverse of the unit: a self-dual
connected algebra has one only. -/
theorem isRigidAlgebra_iff_isRigid {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    (hθ : ∀ X : C, θ.hom.app X = (BalancedCategory.twist X).hom)
    (hU : Function.Bijective (algebraMap k (End (𝟙_ C)))) (A : C) [MonObj A] [IsCommMonObj A]
    (hA : Module.finrank k (𝟙_ C ⟶ A) = 1) :
    IsRigidAlgebra k θ A ↔ MonObj.IsRigid A := by
  have hr : IsRibbon θ := by
    refine ⟨fun X Y => ?_, fun X => ?_⟩
    · rw [hθ, hθ, hθ]
      exact BalancedCategory.twist_tensor X Y
    · change rightAdjointMate (θ.hom.app X) = θ.hom.app (Xᘁ : C)
      rw [hθ, hθ]
      exact (RibbonCategory.twist_rightDual X).symm
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := id_ne_zero_of_injective_algebraMap (k := k) hU.1
  have hd : RibbonCategory.dim A = ribbonDim θ A := by
    simp only [RibbonCategory.dim, RibbonCategory.canonicalPivotal, ribbonDim, ribbonTrace,
      quantumTraceB, drinfeldMorphism, Category.id_comp, hθ]
  have hdim : ribbonScalarDim k θ A ≠ 0 ↔ RibbonCategory.dim A ≠ 0 := by
    obtain ⟨c, hc⟩ := hU.2 (RibbonCategory.dim A)
    rw [ribbonScalarDim, ← hd, ← hc, algebraMap_end_apply, endScalar_smul_id k h1]
    refine not_congr ⟨fun h => by rw [h, zero_smul], fun h => ?_⟩
    exact (smul_eq_zero.1 h).resolve_right h1
  have huniq : ∀ (P : ExactPairing A A) (f g : A ⟶ 𝟙_ C),
      η[A] ≫ f = 𝟙 _ → η[A] ≫ g = 𝟙 _ → f = g := by
    intro P f g hf hg
    let _ := P
    have hη : η[A] ≠ 0 := fun h => h1 (by rw [← hf, h, zero_comp])
    have key : ∀ f : A ⟶ 𝟙_ C, ∃ c : k, η_ A A ≫ A ◁ f ≫ (ρ_ A).hom = c • η[A] := fun f =>
      ((finrank_eq_one_iff_of_nonzero' η[A] hη).1 hA _).imp fun _ h => h.symm
    have hinj : ∀ f : A ⟶ 𝟙_ C,
        A ◁ (η_ A A ≫ A ◁ f ≫ (ρ_ A).hom) ≫ ε_ A A = (ρ_ A).hom ≫ f := by
      intro f
      calc A ◁ (η_ A A ≫ A ◁ f ≫ (ρ_ A).hom) ≫ ε_ A A
          = A ◁ η_ A A ≫ (α_ A A A).inv ≫ (A ⊗ A) ◁ f ≫ ε_ A A ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom := by
            simp
        _ = (A ◁ η_ A A ≫ (α_ A A A).inv ≫ ε_ A A ▷ A) ≫ (𝟙_ C ◁ f) ≫ (ρ_ (𝟙_ C)).hom := by
            rw [whisker_exchange_assoc]; simp only [Category.assoc]
        _ = _ := by
            rw [ExactPairing.coevaluation_evaluation, ← unitors_equal]; simp
    obtain ⟨c, hc⟩ := key f
    obtain ⟨d, hd'⟩ := key g
    have e1 := hinj f
    have e2 := hinj g
    rw [hc, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp] at e1
    rw [hd', MonoidalLinear.whiskerLeft_smul, Linear.smul_comp] at e2
    have e1' : f = c • ((ρ_ A).inv ≫ A ◁ η[A] ≫ ε_ A A) := by
      rw [← Linear.comp_smul, e1, Iso.inv_hom_id_assoc]
    have e2' : g = d • ((ρ_ A).inv ≫ A ◁ η[A] ≫ ε_ A A) := by
      rw [← Linear.comp_smul, e2, Iso.inv_hom_id_assoc]
    have hcd : c = d := by
      have h : (c - d) • (η[A] ≫ (ρ_ A).inv ≫ A ◁ η[A] ≫ ε_ A A) = 0 := by
        rw [sub_smul, ← Linear.comp_smul, ← e1', hf, ← Linear.comp_smul, ← e2', hg, sub_self]
      rcases smul_eq_zero.1 h with h | h
      · exact sub_eq_zero.1 h
      · exfalso
        rw [e1', Linear.comp_smul, h, smul_zero] at hf
        exact h1 hf.symm
    rw [e1', e2', hcd]
  constructor
  · rintro ⟨-, -, -, ⟨e, P, he, hP⟩, hD⟩
    refine ⟨⟨P, hP.trans ?_⟩, hdim.1 hD⟩
    have hex : ∃! f : A ⟶ 𝟙_ C, η[A] ≫ f = 𝟙 (𝟙_ C) := ⟨e, he, fun f hf => huniq P f e hf he⟩
    rw [pairing, augmentation, dif_pos hex]
    rw [huniq P _ e hex.exists.choose_spec he]
  · rintro ⟨⟨P, hP⟩, hD⟩
    refine ⟨hr, inferInstance, hA, ?_, hdim.2 hD⟩
    by_cases hex : ∃! f : A ⟶ 𝟙_ C, η[A] ≫ f = 𝟙 (𝟙_ C)
    · refine ⟨_, P, hex.exists.choose_spec, hP.trans ?_⟩
      rw [pairing, augmentation, dif_pos hex]
    · exfalso
      rw [pairing, augmentation, dif_neg hex, comp_zero] at hP
      let _ := P
      have hz := ExactPairing.evaluation_coevaluation A A
      rw [show ε_ A A = 0 from hP] at hz
      simp only [MonoidalPreadditive.whiskerLeft_zero, comp_zero] at hz
      have hid : 𝟙 A = 0 := by
        rw [← cancel_epi (λ_ A).hom, ← cancel_mono (ρ_ A).inv]
        simpa using hz.symm
      have : Subsingleton (𝟙_ C ⟶ A) := ⟨fun a b => by
        rw [← Category.comp_id a, ← Category.comp_id b, hid, comp_zero, comp_zero]⟩
      rw [Module.finrank_zero_of_subsingleton] at hA
      exact zero_ne_one hA

end Link

open SignAlgebra CyclicAlgebra

/-- The trivial line is a rigid algebra. -/
theorem isRigidAlgebra_unit : IsRigidAlgebra ℂ (Iso.refl (𝟭 SVec.Rep)) (𝟙_ SVec.Rep) := by
  refine ⟨isRibbon_refl_of_symmetric, inferInstance, ?_, ⟨𝟙 _, exactPairingUnit, Category.comp_id _, ?_⟩, ?_⟩
  · rw [finrank_eq_one_iff_of_nonzero' (𝟙 (𝟙_ SVec.Rep)) id_unit_ne_zero]
    exact fun f => (exists_scalar f).imp fun _ h => h.symm
  · change (ρ_ (𝟙_ SVec.Rep)).hom = (λ_ (𝟙_ SVec.Rep)).hom ≫ 𝟙 _
    rw [Category.comp_id, unitors_equal]
  · rw [fdRep_ribbonScalarDim_refl ℂ (Multiplicative (ZMod 2))]
    rw [show Module.finrank ℂ (𝟙_ SVec.Rep : SVec.Rep) = 1 from Module.finrank_self ℂ]
    norm_num

/-- `𝟙 ⊕ sign` with `sign · sign = 1` is a rigid algebra. -/
theorem isRigidAlgebra_square :
    letI := squareMonObj
    IsRigidAlgebra ℂ (Iso.refl (𝟭 SVec.Rep)) (obj sign 1) := by
  obtain ⟨P, hP⟩ := exists_exactPairing_obj_one squareIso squareIso_central
  exact ⟨isRibbon_refl_of_symmetric, isCommMonObj sign 1 _ braiding_sign (squareMap_central squareIso_central),
    finrank_hom_obj, ⟨proj sign 1 0, P, incl_proj_self sign 1 0, hP⟩,
    by rw [ribbonScalarDim_obj.1]; norm_num⟩

/-- With the parity as twist its dimension is zero, and it is not rigid. -/
theorem not_isRigidAlgebra_parityTwist :
    letI := squareMonObj
    ¬ IsRigidAlgebra ℂ parityTwist (obj sign 1) :=
  fun h => h.2.2.2.2 ribbonScalarDim_obj.2

/-- Multiplication by `2` is not a ribbon structure, and the trivial line is not rigid for it. -/
theorem not_isRigidAlgebra_smulAut :
    ¬ IsRigidAlgebra ℂ (smulAut ℂ SVec.Rep (Units.mk0 2 two_ne_zero)) (𝟙_ SVec.Rep) := by
  rintro ⟨hr, -⟩
  refine not_isTwist_smulAut id_unit_ne_zero ?_ hr.1
  intro h
  simpa using congrArg Units.val h

/-- With `sign · sign = 0` the pairing degenerates. -/
theorem not_isRigidAlgebra_nil :
    letI := nilMonObj
    ¬ IsRigidAlgebra ℂ (Iso.refl (𝟭 SVec.Rep)) (obj sign 1) := by
  let _ := nilMonObj
  rintro ⟨-, -, -, ⟨ε, P, -, hP⟩, -⟩
  let i₀ : 𝟙_ SVec.Rep ⟶ obj sign 1 := incl sign 1 0
  let i₁ : sign ⊗ 𝟙_ SVec.Rep ⟶ obj sign 1 := incl sign 1 1
  let p₁ : obj sign 1 ⟶ sign ⊗ 𝟙_ SVec.Rep := proj sign 1 1
  let i : sign ⟶ obj sign 1 := (ρ_ sign).inv ≫ i₁
  have hi : i ≫ ε = 0 := hom_eq_zero.2 _
  have hone : i₀ ▷ obj sign 1 ≫ μ[obj sign 1] = (λ_ (obj sign 1)).hom :=
    unit_whiskerRight_mul sign 1 0
  have hw1 : sign ◁ i₁ ≫ shift sign 1 0 = 0 :=
    (whiskerLeft_incl_shift sign 1 0 1).trans ((shiftComp_last sign 1 0).trans zero_comp)
  have hw1' : sign ◁ i₁ ≫ shift sign 1 0 ≫ ε = (0 : sign ⊗ sign ⊗ 𝟙_ SVec.Rep ⟶ 𝟙_ SVec.Rep) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ε) hw1).trans zero_comp)
  have hgen : i₁ ▷ obj sign 1 ≫ μ[obj sign 1] =
      (α_ sign (𝟙_ SVec.Rep) (obj sign 1)).hom ≫ sign ◁ (λ_ (obj sign 1)).hom ≫ shift sign 1 0 :=
    incl_whiskerRight_mul sign 1 0 1
  have hpair : obj sign 1 ◁ i ≫ μ[obj sign 1] ≫ ε = 0 := by
    refine hom_ext_whiskerRight sign 1 fun j => ?_
    rw [comp_zero]
    fin_cases j
    · change i₀ ▷ sign ≫ _ = 0
      rw [← whisker_exchange_assoc, reassoc_of% hone, leftUnitor_naturality_assoc, hi, comp_zero]
    · change i₁ ▷ sign ≫ _ = 0
      rw [← whisker_exchange_assoc, reassoc_of% hgen]
      simp only [i, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [associator_naturality_right_assoc, associator_naturality_right_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc (f := 𝟙_ SVec.Rep ◁ i₁), leftUnitor_naturality,
        MonoidalCategory.whiskerLeft_comp_assoc, hw1', comp_zero, comp_zero, comp_zero]
  rw [← hP] at hpair
  have h0 : i = 0 := by
    have h := @ExactPairing.evaluation_coevaluation SVec.Rep _ _ (obj sign 1) (obj sign 1) P
    have h1 := congrArg (fun g => 𝟙_ SVec.Rep ◁ i ≫ g) h
    rw [whisker_exchange_assoc, associator_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp, hpair, MonoidalPreadditive.whiskerLeft_zero,
      comp_zero, comp_zero, leftUnitor_naturality_assoc] at h1
    rw [← cancel_epi (λ_ sign).hom, comp_zero, ← cancel_mono (ρ_ (obj sign 1)).inv, zero_comp,
      Category.assoc]
    exact h1.symm
  have h1 : i ≫ p₁ ≫ (ρ_ sign).hom = 𝟙 sign := by
    rw [Category.assoc, reassoc_of% (show i₁ ≫ p₁ = 𝟙 _ from incl_proj_self sign 1 1),
      Iso.inv_hom_id]
  rw [h0, zero_comp] at h1
  exact SVec.id_fermion_ne_zero h1.symm

/-- Two trivial lines with the product of `ℂ × ℂ` are not connected. -/
theorem not_isRigidAlgebra_split :
    letI := splitMonObj
    ¬ IsRigidAlgebra ℂ (Iso.refl (𝟭 SVec.Rep)) (obj (𝟙_ SVec.Rep) 1) := by
  let _ := splitMonObj
  rintro ⟨-, -, h, -, -⟩
  let i₀ : 𝟙_ SVec.Rep ⟶ obj (𝟙_ SVec.Rep) 1 := incl (𝟙_ SVec.Rep) 1 0
  let p₀ : obj (𝟙_ SVec.Rep) 1 ⟶ 𝟙_ SVec.Rep := proj (𝟙_ SVec.Rep) 1 0
  let i₁ : 𝟙_ SVec.Rep ⊗ 𝟙_ SVec.Rep ⟶ obj (𝟙_ SVec.Rep) 1 := incl (𝟙_ SVec.Rep) 1 1
  let p₁ : obj (𝟙_ SVec.Rep) 1 ⟶ 𝟙_ SVec.Rep ⊗ 𝟙_ SVec.Rep := proj (𝟙_ SVec.Rep) 1 1
  have h00 : i₀ ≫ p₀ = 𝟙 _ := incl_proj_self _ 1 0
  have h11 : i₁ ≫ p₁ = 𝟙 _ := incl_proj_self _ 1 1
  have h01 : i₀ ≫ p₁ = 0 := incl_proj_ne _ 1 (by decide)
  have hi : i₀ ≠ 0 := fun e => id_unit_ne_zero (by rw [← h00, e, zero_comp])
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' i₀ hi).1 h
    ((ρ_ (𝟙_ SVec.Rep)).inv ≫ i₁)
  have h1 := congrArg (fun f => f ≫ p₁ ≫ (ρ_ (𝟙_ SVec.Rep)).hom) hc
  simp only [Linear.smul_comp, Category.assoc, reassoc_of% h01, reassoc_of% h11, zero_comp,
    smul_zero, Iso.inv_hom_id] at h1
  exact id_unit_ne_zero h1.symm

/-- The Clifford algebra of an odd vector is not commutative, whatever the twist. -/
theorem not_isRigidAlgebra_clifford (θ : 𝟭 SVec.1 ≅ 𝟭 SVec.1) :
    letI := cliffordMonObj
    ¬ IsRigidAlgebra ℂ θ (obj SVec.fermion 1) := by
  let _ := cliffordMonObj
  rintro ⟨-, h, -, -, -⟩
  let i : SVec.fermion ⟶ obj SVec.fermion 1 := (ρ_ SVec.fermion).inv ≫ incl SVec.fermion 1 1
  let i₀ : 𝟙_ SVec.1 ⟶ obj SVec.fermion 1 := incl SVec.fermion 1 0
  let p₀ : obj SVec.fermion 1 ⟶ 𝟙_ SVec.1 := proj SVec.fermion 1 0
  have hg : (i ⊗ₘ i) ≫ μ[obj SVec.fermion 1] ≫ p₀ = oddSquareIso.hom := by
    have h1 : i ▷ SVec.fermion ≫ obj SVec.fermion 1 ◁ i ≫ μ[obj SVec.fermion 1] =
        oddSquareIso.hom ≫ i₀ := gen_tensor_gen_mul oddSquareIso.hom
    rw [MonoidalCategory.tensorHom_def, Category.assoc, reassoc_of% h1,
      show i₀ ≫ p₀ = 𝟙 _ from incl_proj_self _ 1 0, Category.comp_id]
  have h2 := hg
  rw [← IsCommMonObj.mul_comm (obj SVec.fermion 1), Category.assoc,
    BraidedCategory.braiding_naturality_assoc, hg, SVec.braiding_fermion_fermion,
    Preadditive.neg_comp, Category.id_comp] at h2
  have h3 : oddSquareIso.hom = 0 := by
    have h4 : (2 : ℂ) • oddSquareIso.hom = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h2]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
  have h4 : 𝟙 (𝟙_ SVec.1) = 0 := by rw [← oddSquareIso.inv_hom_id, h3, comp_zero]
  exact id_unit_ne_zero h4

end TensorCat.RigidAlgebraSanity

end
