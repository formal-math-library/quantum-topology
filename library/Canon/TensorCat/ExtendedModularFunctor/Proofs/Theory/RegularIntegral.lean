/-
The integral of the coend of a modular category.
-/
import Canon.DGGPR.Proofs.ScalarsAndTrace
import Canon.Lemmas.FrobeniusSchur.Bantay
import Canon.Lemmas.TensorCat.FactorizableIntegral
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.Shimizu.Consequences
import Canon.Lemmas.TensorCat.SimpleClassDecomposition
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory.RegularElement

/-!
# The regular element is the integral

In a modular category every two-sided integral of the coend `∫ X ⊗ ᘁX` is a multiple of the
regular element, so this is an integral, and its twist values are the two Gauss sums.

## Main results

* `BordismPresentation.ModularFunctor.isTwoSidedIntegral_regularElement`.
* `BordismPresentation.ModularFunctor.regularElement_twist`,
  `BordismPresentation.ModularFunctor.regularElement_inv_twist`: the twist values.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TensorCat

noncomputable section

universe v

namespace BordismPresentation.ModularFunctor

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsFusion k C]

omit [BraidedCategory C] [IsAlgClosed k] [MonoidalLinear k C] in
/-- Morphisms out of the coend that agree on the legs at the chosen simple objects are equal. -/
theorem coend_ext_of_out (k : Type v) [Field k] [Linear k C] [IsFusion k C] {F Z : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : IsDualCoend (𝟭 C) F i) {f g : F ⟶ Z}
    (h : ∀ a : TensorCat.SimpleClass C, i a.out ≫ f = i a.out ≫ g) : f = g := by
  refine hF.hom_ext fun X => ?_
  obtain ⟨n, s, b, ⟨hb⟩, ⟨e⟩⟩ := exists_bilimit_simpleClass_out (C := C) X
  have hid : 𝟙 X = ∑ j, (e.inv ≫ b.π j) ≫ b.ι j ≫ e.hom := by
    conv_lhs => rw [← e.inv_hom_id, ← Category.id_comp e.hom, ← IsBilimit.total hb]
    simp [Preadditive.sum_comp, Preadditive.comp_sum]
  have hsum : ∀ a : F ⟶ Z, i X ≫ a = ∑ j, (e.inv ≫ b.π j) ▷ (ᘁX : C) ≫
      (s j).out ◁ (ᘁ(b.ι j ≫ e.hom)) ≫ i (s j).out ≫ a := fun a => by
    conv_lhs => rw [← Category.id_comp (i X), ← id_whiskerRight, hid]
    rw [sum_whiskerRight, Preadditive.sum_comp, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [comp_whiskerRight, Category.assoc, Category.assoc]
    have hd : (b.ι j ≫ e.hom) ▷ (ᘁX : C) ≫ i X = (s j).out ◁ (ᘁ(b.ι j ≫ e.hom)) ≫ i (s j).out :=
      hF.1 (b.ι j ≫ e.hom)
    rw [reassoc_of% hd]
  simp only [hsum, h]

variable {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : IsDualCoend (𝟭 C) F i) {w : F ⊗ F ⟶ 𝟙_ C}

/-- The form of the regular element on the leg at a simple object. -/
theorem out_comp_form_regularElement (h : IsModular k θ) (hw : IsLeftCoendPairing F i w)
    (b : TensorCat.SimpleClass C) [Decidable (b = TensorCat.SimpleClass.unit k C)] :
    i b.out ≫ (λ_ F).inv ≫ regularElement k θ i ▷ F ≫ w =
      (if b = TensorCat.SimpleClass.unit k C then premodularDim k θ else 0) •
        ε_ (ᘁb.out : C) b.out := by
  obtain ⟨G, hG, hGΛ⟩ := DGGPR.exists_monodromyForm hw b.out
  obtain ⟨L, hL⟩ := DGGPR.exists_loop (i := i) ((λ_ F).inv ≫ regularElement k θ i ▷ F ≫ w) b.out
  rw [hL]
  have h0 : L = (if b = TensorCat.SimpleClass.unit k C then premodularDim k θ else 0) •
      𝟙 b.out := by
    rw [← hGΛ _ L hL]
    refine Eq.trans ?_ ((sum_dim_smul_encircleLeft_out k h b).trans ?_)
    · simp only [regularElement, sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
        Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul,
        comp_whiskerRight, Category.assoc, hG, form_dualUnit]
    · congr 1
      split_ifs <;> rfl
  rw [h0, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Category.id_comp]

variable {m : F ⊗ F ⟶ F} {ε : F ⟶ 𝟙_ C}

include hF in
/-- **The regular element is a two-sided integral.** -/
theorem isTwoSidedIntegral_regularElement (h : IsModular k θ)
    (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    (hu : IsDistinguishedInvertible (𝟙_ C)) (hw : IsLeftCoendPairing F i w)
    (hnd : IsNondegeneratePairing w) (hm : IsDualCoendMul (𝟭 C) hF m)
    (hε : IsCoendCounit (𝟭 C) F i ε) :
    regularElement k θ i ≠ 0 ∧ IsTwoSidedIntegral m ε (regularElement k θ i) := by
  classical
  obtain ⟨Λ, hΛ0, hΛ⟩ : ∃ Λ : 𝟙_ C ⟶ F, Λ ≠ 0 ∧ IsTwoSidedIntegral m ε Λ := by
    have := Lyubashenko.isTensor hC h1
    have := hC.2
    obtain ⟨a, ha⟩ := hC.2.abelian
    subst ha
    exact exists_twoSidedIntegral_of_isNondegeneratePairing k h.1.2 hF hw.2 hnd hm
      fun X => by simpa using hε.2 X
  obtain ⟨t, ht0, ht, -⟩ := DGGPR.exists_projectiveTrace hC h1 h.1.2 hu
  obtain ⟨ζ, -, hcut⟩ := DGGPR.exists_cutting hC h1 hu ht ht0 hF hw hnd hm hε hΛ0 hΛ
  have hform : ∀ {Λ₁ Λ₂ : 𝟙_ C ⟶ F},
      (λ_ F).inv ≫ Λ₁ ▷ F ≫ w = (λ_ F).inv ≫ Λ₂ ▷ F ≫ w → Λ₁ = Λ₂ := fun e =>
    hnd.hom_ext ((cancel_epi (λ_ F).inv).1 e)
  obtain ⟨L, hL⟩ := DGGPR.exists_loop (i := i) ((λ_ F).inv ≫ Λ ▷ F ≫ w)
    (TensorCat.SimpleClass.unit k C).out
  obtain ⟨c, hc⟩ := exists_smul_id_eq
    (IsLocallyFinite.bijective_algebraMap_end k (TensorCat.SimpleClass.unit k C).out) L
  have hN : premodularDim k θ ≠ 0 := h.premodularDim_ne_zero
  have hprop : Λ = (c / premodularDim k θ) • regularElement k θ i := by
    refine hform (coend_ext_of_out k hF fun b => ?_)
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
      out_comp_form_regularElement h hw b, smul_smul]
    split_ifs with hb
    · subst hb
      rw [hL, ← hc, div_mul_cancel₀ _ hN, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
        Linear.smul_comp, Category.id_comp]
    · obtain ⟨L', hL'⟩ := DGGPR.exists_loop (i := i) ((λ_ F).inv ≫ Λ ▷ F ≫ w) b.out
      have hP : isProjective C b.out := projective_of_isSemisimple_of_isLocallyFinite k b.out
      have h0 : ∀ g : 𝟙_ C ⟶ b.out, g = 0 := fun g => by
        obtain ⟨e⟩ := TensorCat.SimpleClass.nonempty_unit_out_iso (k := k) (C := C)
        rw [← cancel_epi e.hom, comp_zero]
        exact hom_eq_zero_of_ne k (fun e' => hb e'.symm) _
      have : Subsingleton (𝟙_ C ⟶ b.out) := ⟨fun f g => (h0 f).trans (h0 g).symm⟩
      rw [hL', hcut ⟨b.out, hP⟩ L' hL' (Module.Basis.empty (ι := PEmpty.{v + 1}) _)
        (fun a => a.elim) fun a => a.elim]
      simp
  have hμ : c / premodularDim k θ ≠ 0 := fun h0 => hΛ0 (by rw [hprop, h0, zero_smul])
  have hR : regularElement k θ i = (c / premodularDim k θ)⁻¹ • Λ := by
    rw [hprop, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  refine ⟨fun h0 => hΛ0 (by rw [hprop, h0, smul_zero]), ?_, ?_⟩ <;>
    rw [hR] <;>
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul, hΛ.1, hΛ.2]

variable {θF : F ≅ F}

omit [IsAlgClosed k] [IsFusion k C] [Linear k C] [MonoidalLinear k C] [Preadditive C]
    [MonoidalPreadditive C]
  [Fintype (TensorCat.SimpleClass C)] in
/-- The element `[U]` followed by the counit is the dimension. -/
theorem dualUnit_comp_leg_comp_counit (hε : IsCoendCounit (𝟭 C) F i ε) (θ : 𝟭 C ≅ 𝟭 C) (U : C) :
    dualUnit θ U ≫ i U ≫ ε = ribbonDim θ U := by
  rw [show i U ≫ ε = ε_ (ᘁU : C) U by simpa using hε.2 U, dualUnit_comp_evaluation]

/-- The twist value of the regular element is `τ⁺`. -/
theorem regularElement_twist (h : IsPremodular k θ) (hε : IsCoendCounit (𝟭 C) F i ε)
    (hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X) :
    regularElement k θ i ≫ θF.hom ≫ ε = gaussSum k θ 1 • 𝟙 (𝟙_ C) := by
  rw [show gaussSum k θ 1 = gaussSumAux k θ 1 from if_pos h, gaussSumAux,
    finsum_eq_sum_of_fintype, Finset.sum_smul, regularElement, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Linear.smul_comp, Category.assoc, reassoc_of% hθF a.out,
    ← twistScalar_smul_id (k := k) θ (IsLocallyFinite.bijective_algebraMap_end k a.out),
    MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, dualUnit_comp_leg_comp_counit hε,
    ← endScalar_smul_id_eq (IsFusion.unit_end (k := k) (C := C)) (ribbonDim θ a.out),
    smul_smul, smul_smul]
  congr 1
  simp only [Units.val_one, zpow_one, ribbonScalarDim]
  ring

/-- The inverse twist value of the regular element is `τ⁻`. -/
theorem regularElement_inv_twist (h : IsPremodular k θ) (hε : IsCoendCounit (𝟭 C) F i ε)
    (hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X) :
    regularElement k θ i ≫ θF.inv ≫ ε = gaussSum k θ (-1) • 𝟙 (𝟙_ C) := by
  have hinv : ∀ X : C, i X ≫ θF.inv = ((θ.inv.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X := fun X => by
    rw [Iso.comp_inv_eq, Category.assoc, hθF, ← comp_whiskerRight_assoc]
    simp
  rw [show gaussSum k θ (-1) = gaussSumAux k θ (-1) from if_pos h, gaussSumAux,
    finsum_eq_sum_of_fintype, Finset.sum_smul, regularElement, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Linear.smul_comp, Category.assoc, reassoc_of% hinv a.out, inv_app_out (k := k) θ a,
    MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, dualUnit_comp_leg_comp_counit hε,
    ← endScalar_smul_id_eq (IsFusion.unit_end (k := k) (C := C)) (ribbonDim θ a.out),
    smul_smul, smul_smul]
  congr 1
  simp only [Units.val_neg, Units.val_one, zpow_neg, zpow_one, ribbonScalarDim]
  ring

end BordismPresentation.ModularFunctor

end
