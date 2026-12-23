import Canon.Lemmas.ModularExtension.Sixteen.Std
import Canon.Lemmas.StandardForms.SixteenFold.Invariance
import Canon.Lemmas.StandardForms.SixteenFold.IsingKind
import Canon.Lemmas.StandardForms.SixteenFold.Parameters
import Canon.Lemmas.StandardForms.SixteenFold.PointedKind
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.IsingFPdim
import Canon.Lemmas.TensorCat.PositiveSpherical
import Canon.StandardForms.SixteenFold

/-!
# The two series of the sixteen-fold way and the braiding invariant

A category is some `I_ζ` exactly when it is a minimal extension of super vector spaces with
invariant `ξ`, `ξ ^ 8 = -1`, and then `ξ = ε ζ⁻¹`; it is some `C(G_κ, q_κ)` exactly when it is
one with invariant `κ`, `κ ^ 8 = 1`.
-/

universe v u v' u'

namespace StandardForms.SixteenFold

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.Sixteen

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

open Classical in
/-- For `ζ ^ 8 = -1` the number `ε` of the Ising category is the sign of `ζ ^ 2 + ζ ^ (-2)`. -/
theorem ite_sign_eq {ζ ε : ℂ} (h : ζ ^ 8 = -1) (hε : ε = 1 ∨ ε = -1)
    (he : ζ ^ 2 + (ζ ^ 2)⁻¹ = ε * (Real.sqrt 2 : ℝ)) :
    (if ζ ^ 2 + ζ ^ (-2 : ℤ) = (Real.sqrt 2 : ℂ) then (1 : ℂ) else -1) = ε := by
  obtain ⟨δ, hδ, he', hiff⟩ := exists_sign h
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  obtain rfl : δ = ε := mul_right_cancel₀ hs (he'.symm.trans he)
  rw [zpow_neg, zpow_ofNat]
  rcases hδ with rfl | rfl
  · rw [if_pos (hiff.2 rfl)]
  · rw [if_neg fun h' => by have := hiff.1 h'; norm_num at this]

/-- A category `I_ζ` is a minimal extension of super vector spaces, `ζ ^ 8 = -1`, and its
braiding invariant is `ε ζ⁻¹`. -/
theorem IsIsingCategory.exists_minimalExtension {ζ : ℂ} (h : IsIsingCategory C ζ) :
    ∃ (ι : SVec.1 ⥤ C) (_ : ι.Braided), IsMinimalExtension ι ∧ ζ ^ 8 = -1 ∧
      ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ζ ^ 2 + (ζ ^ 2)⁻¹ = ε * (Real.sqrt 2 : ℝ) ∧
        IsInvariant ι (ε * ζ⁻¹) := by
  obtain ⟨hF, hI, ψ, σ, hψ, hσ, hψ1, b, ⟨hb⟩, e, he⟩ := h
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := IsLocallyFinite.hasKernels ℂ C
  obtain ⟨h1s, δ, X, hδ, hX, hδ1, hall, ⟨dd⟩, hδX, hXδ, b', ⟨hb'⟩, ⟨t⟩⟩ :=
    (isIsing_iff_FPdimCat_eq_four ℂ).2 hI
  -- `σ` is the non-invertible simple object and `ψ` the invertible one
  have hns : ¬ Simple b.pt := fun hs => by
    have : Mono b.inl := (SplitMono.mk b.fst b.inl_fst).mono
    have hne0 : b.inl ≠ 0 := fun h0 => id_nonzero (𝟙_ C) (by rw [← b.inl_fst, h0, zero_comp])
    have hiso : IsIso b.inl := (Simple.mono_isIso_iff_nonzero _).mpr hne0
    have h0 : b.snd = 0 := by rw [← cancel_epi b.inl, b.inl_snd, comp_zero]
    exact id_nonzero ψ (by rw [← b.inr_snd, h0, comp_zero])
  obtain ⟨i⟩ : Nonempty (σ ≅ X) := by
    rcases hall σ hσ with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ | h'
    · exact absurd (Simple.of_iso (e.symm ≪≫ (i ⊗ᵢ i) ≪≫ λ_ (𝟙_ C))) hns
    · exact absurd (Simple.of_iso (e.symm ≪≫ (i ⊗ᵢ i) ≪≫ dd)) hns
    · exact h'
  obtain ⟨j⟩ : Nonempty (ψ ≅ δ) := by
    let g : ψ ⟶ b'.pt := (b.inr ≫ e.inv) ≫ (i ⊗ᵢ i).hom ≫ t.hom
    have hg : g ≠ 0 := fun h0 => by
      apply id_nonzero ψ
      have h3 : b.inr = g ≫ t.inv ≫ (i ⊗ᵢ i).inv ≫ e.hom := by simp [g]
      rw [← b.inr_snd, h3, h0, zero_comp, zero_comp]
    by_cases hz : g ≫ b'.snd = 0
    · exfalso
      apply hg
      have h1 : g ≫ b'.fst = 0 := by
        by_contra h1
        have := isIso_of_hom_simple h1
        exact hψ1.false (asIso (g ≫ b'.fst))
      calc g = g ≫ (b'.fst ≫ b'.inl + b'.snd ≫ b'.inr) := by
            rw [IsBilimit.binary_total hb', Category.comp_id]
        _ = 0 := by
            rw [Preadditive.comp_add, ← Category.assoc, h1, ← Category.assoc, hz]
            simp
    · have := isIso_of_hom_simple hz
      exact ⟨asIso (g ≫ b'.snd)⟩
  have hall' : ∀ Y : C, Simple Y →
      Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ ψ) ∨ Nonempty (Y ≅ σ) := fun Y hY => by
    rcases hall Y hY with h' | ⟨⟨u⟩⟩ | ⟨⟨u⟩⟩
    · exact Or.inl h'
    · exact Or.inr (Or.inl ⟨u ≪≫ j.symm⟩)
    · exact Or.inr (Or.inr ⟨u ≪≫ i.symm⟩)
  have hβ : e.inv ≫ (β_ σ σ).hom =
      (ζ • (b.fst ≫ b.inl) + ζ ^ (-3 : ℤ) • (b.snd ≫ b.inr)) ≫ e.inv := by
    rw [← he, Category.assoc, Category.assoc, e.hom_inv_id, Category.comp_id]
  have h₁ : (b.inl ≫ e.inv) ≫ (β_ σ σ).hom = ζ • (b.inl ≫ e.inv) := by
    rw [Category.assoc, hβ]
    simp
  have h₂ : (b.inr ≫ e.inv) ≫ (β_ σ σ).hom = ζ ^ (-3 : ℤ) • (b.inr ≫ e.inv) := by
    rw [Category.assoc, hβ]
    simp
  obtain ⟨ι, hB, hι, ⟨φ⟩, hinv⟩ := exists_minimalExtension_of_ising hψ hσ hψ1 hall'
    ⟨(j ⊗ᵢ j) ≪≫ dd⟩ ⟨(j ⊗ᵢ i) ≪≫ hδX.some ≪≫ i.symm⟩
    ⟨(i ⊗ᵢ j) ≪≫ hXδ.some ≪≫ i.symm⟩ b hb e h₁ h₂
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  have hξ := hinv ((ζ + ζ ^ (-3 : ℤ)) / (Real.sqrt 2 : ℝ)) (div_mul_cancel₀ _ hs)
  generalize (ζ + ζ ^ (-3 : ℤ)) / (Real.sqrt 2 : ℝ) = ξ at hξ
  -- the invariant is a primitive sixteenth root of unity
  have h8 : ξ ^ 8 = -1 := by
    rcases hι.exists_ising_or_pointed with
      ⟨σ', a1, a2, a3, a4, a5, a6, a7⟩ | ⟨a, -, -, -, -, -, hall'', hinva⟩
    · exact (hι.isIsingType_of_isInvariant hξ a1 a2 a3 a4 a5 a6 a7).1
    · refine (hI.2 fun Y hY => ?_).elim
      obtain ⟨dψ⟩ := nonempty_map_fermion_tensor_iso_unit ι
      have hψinv : IsInvertible (ι.obj SVec.fermion) :=
        (exists_exactPairing_isIso_iff _).2 ⟨_, ⟨dψ⟩, ⟨dψ⟩⟩
      rcases hall'' Y hY with ⟨⟨u⟩⟩ | ⟨⟨u⟩⟩ | ⟨⟨u⟩⟩ | ⟨⟨u⟩⟩
      · exact IsInvertible.unit.of_iso u.symm
      · exact hψinv.of_iso u.symm
      · exact hinva.of_iso u.symm
      · exact (hψinv.tensor hinva).of_iso u.symm
  obtain ⟨σ', hσ', hσ'1, hσ'ψ, hall'', -, -, c, hc, t', hc₁, -⟩ := exists_isingData hι hξ h8
  obtain ⟨w⟩ : Nonempty (σ ≅ σ') := by
    rcases hall'' σ hσ with ⟨⟨u⟩⟩ | ⟨⟨u⟩⟩ | h'
    · exact absurd (Simple.of_iso (e.symm ≪≫ (u ⊗ᵢ u) ≪≫ λ_ (𝟙_ C))) hns
    · exact absurd (Simple.of_iso
        (e.symm ≪≫ (u ⊗ᵢ u) ≪≫ (nonempty_map_fermion_tensor_iso_unit ι).some)) hns
    · exact h'
  have hi : b.inl ≫ e.inv ≠ 0 := fun h0 => by
    apply id_nonzero (𝟙_ C)
    have h3 : b.inl = (b.inl ≫ e.inv) ≫ e.hom := by simp
    rw [← b.inl_fst, h3, h0, zero_comp, zero_comp]
  have hi' : c.inl ≫ t'.inv ≠ 0 := fun h0 => by
    apply id_nonzero (𝟙_ C)
    have h3 : c.inl = (c.inl ≫ t'.inv) ≫ t'.hom := by simp
    rw [← c.inl_fst, h3, h0, zero_comp, zero_comp]
  have hζ : ζ = (ξ - ξ ^ 5) / (Real.sqrt 2 : ℝ) := eq_of_comp_eq_smul (c.inl ≫ t'.inv)
    (exists_eq_smul_inl_comp c hc t' (IsLocallyFinite.bijective_algebraMap_end ℂ (𝟙_ C))
      hι.hom_unit_fermion_eq_zero) (β_ σ' σ').hom (comp_tensorHom_ne_zero w hi) hi'
    (comp_tensorHom_comp_braiding w h₁) hc₁
  obtain ⟨ε, hε, hεξ, -⟩ := exists_sign h8
  rw [(rSymbols_eq h8 hε hεξ).1] at hζ
  subst hζ
  obtain ⟨h8', hsum⟩ := pow_eight_of_sign h8 hε
  refine ⟨ι, hB, hι, h8', ε, hε, hsum.trans hεξ, ?_⟩
  have : ε * (ε * ξ⁻¹)⁻¹ = ξ := by
    rcases hε with rfl | rfl <;> simp [inv_neg]
  rwa [this]

/-- A minimal extension of super vector spaces with invariant `ξ`, `ξ ^ 8 = -1`, is the
category `I_ζ` for `ζ = ε ξ⁻¹`. -/
theorem isIsingCategory_of_isInvariant {ι : SVec.1 ⥤ C} [ι.Braided] (hι : IsMinimalExtension ι)
    {ξ ε : ℂ} (h : IsInvariant ι ξ) (h8 : ξ ^ 8 = -1) (hε : ε = 1 ∨ ε = -1)
    (hεξ : ξ ^ 2 + (ξ ^ 2)⁻¹ = ε * (Real.sqrt 2 : ℝ)) : IsIsingCategory C (ε * ξ⁻¹) := by
  have hF := hι.isFusion
  have hψ := hι.simple_fermion
  have h1s : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  obtain ⟨σ, hσ, -, -, hall, hψσ, hσψ, b, hb, t, h₁, h₂⟩ := exists_isingData hι h h8
  obtain ⟨dψ⟩ := nonempty_map_fermion_tensor_iso_unit ι
  refine ⟨hF, (isIsing_iff_FPdimCat_eq_four ℂ).1 ⟨h1s, _, σ, hψ, hσ,
    hι.isEmpty_fermion_iso_unit, hall, ⟨dψ⟩, hψσ, hσψ, b, ⟨hb⟩, ⟨t⟩⟩,
    ι.obj SVec.fermion, σ, hψ, hσ, hι.isEmpty_fermion_iso_unit, b, ⟨hb⟩, t, ?_⟩
  obtain ⟨e₁, e₂⟩ := rSymbols_eq h8 hε hεξ
  rw [e₁] at h₁
  rw [e₂, ← zpow_natCast, ← zpow_neg] at h₂
  rw [Category.assoc] at h₁ h₂
  calc t.inv ≫ (β_ σ σ).hom ≫ t.hom
      = (b.fst ≫ b.inl + b.snd ≫ b.inr) ≫ t.inv ≫ (β_ σ σ).hom ≫ t.hom := by
        rw [IsBilimit.binary_total hb, Category.id_comp]
    _ = _ := by
        rw [Preadditive.add_comp, Category.assoc, Category.assoc, reassoc_of% h₁,
          reassoc_of% h₂]
        simp

/-- **For every `ζ` with `ζ ^ 8 = -1` there is a category `I_ζ`.** -/
theorem exists_isIsingCategory {ζ : ℂ} (hζ : ζ ^ 8 = -1) :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : BraidedCategory C) (_ : RightRigidCategory C),
      IsIsingCategory C ζ := by
  obtain ⟨ε, hε, he, -⟩ := exists_sign hζ
  obtain ⟨hξ, hsum⟩ := pow_eight_of_sign hζ hε
  obtain ⟨E, hE⟩ : ∃ E : ModularExtension SVec.1, IsInvariant E.ι (ε * ζ⁻¹) :=
    ⟨std ⟨ε * ζ⁻¹, by rw [show (ε * ζ⁻¹) ^ 16 = ((ε * ζ⁻¹) ^ 8) ^ 2 by ring, hξ]; norm_num⟩,
      (hasType_std _).isInvariant⟩
  refine ⟨E.carrier, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (IsMultitensor.rigidCategory ℂ E.carrier).toRightRigidCategory, ?_⟩
  have h := isIsingCategory_of_isInvariant E.isMinimalExtension hE hξ hε (hsum.trans he)
  rwa [show ε * (ε * ζ⁻¹)⁻¹ = ζ by rcases hε with rfl | rfl <;> simp [inv_neg]] at h

/-- **The category `I_ζ` is unique up to braided equivalence.** -/
theorem IsIsingCategory.isBraidedEquivalent {D : Type u'} [Category.{v'} D] [Preadditive D]
    [Linear ℂ D] [MonoidalCategory D] [BraidedCategory D] {ζ : ℂ} (h : IsIsingCategory C ζ)
    (h' : IsIsingCategory D ζ) : IsBraidedEquivalent ℂ C D := by
  obtain ⟨ι, hB, hι, h8, ε, hε, he, hx⟩ := h.exists_minimalExtension
  obtain ⟨ι', hB', hι', h8', ε', hε', he', hx'⟩ := h'.exists_minimalExtension
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  obtain rfl : ε = ε' := mul_right_cancel₀ hs (he.symm.trans he')
  obtain ⟨F, hF, h₁, h₂, -⟩ := exists_equivalence_of_invariant_eq hι hι' hx hx'
  exact ⟨F, hF, h₁, h₂⟩

section Pointed

variable [RightRigidCategory C]

/-- A category `C(G_κ, q_κ)` is a minimal extension of super vector spaces with fermion at the
object of `u`; its twist is positive, its invariant is `κ` and `κ ^ 8 = 1`. -/
theorem IsPointedCategory.exists_minimalExtension {κ : ℂ} {θ : 𝟭 C ≅ 𝟭 C} {ψ : C}
    (h : IsPointedCategory κ θ ψ) :
    IsPositiveTwist (RingHom.id ℂ) θ ∧
      ∃ (ι : SVec.1 ⥤ C) (_ : ι.Braided), IsMinimalExtension ι ∧
        Nonempty (ι.obj SVec.fermion ≅ ψ) ∧ IsInvariant ι κ ∧ κ ^ 8 = 1 := by
  obtain ⟨hmod, G, _, x, u, w, hx, -, hG, hu, -, ⟨i⟩, hd, -, htu, htw, htuw⟩ := h
  obtain ⟨hpos, ι, hB, hι, ⟨φ⟩, hinv⟩ :=
    exists_minimalExtension_of_pointed hmod hx hG hu hd htu htw htuw
  refine ⟨hpos, ι, hB, hι, ⟨φ ≪≫ i⟩, hinv, ?_⟩
  have := hι.isFusion
  have := IsLocallyFinite.hasKernels ℂ C
  have h16 := hι.pow_sixteen_of_isInvariant hinv
  rcases pow_cases_of_pow_sixteen h16 with h8 | h4 | h4
  · exfalso
    obtain ⟨σ, hσ, -, -, -, -, -, b, hb, t, -⟩ := exists_isingData hι hinv h8
    have h1s : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
    have hψ := hι.simple_fermion
    have : Simple (σ ⊗ σ) := (hx.isPointed σ hσ).simple_tensor_left ℂ σ
    have hi : b.inl ≫ t.inv ≠ 0 := fun h0 => by
      apply id_nonzero (𝟙_ C)
      have h3 : b.inl = (b.inl ≫ t.inv) ≫ t.hom := by simp
      rw [← b.inl_fst, h3, h0, zero_comp, zero_comp]
    have hj : b.inr ≫ t.inv ≠ 0 := fun h0 => by
      apply id_nonzero (ι.obj SVec.fermion)
      have h3 : b.inr = (b.inr ≫ t.inv) ≫ t.hom := by simp
      rw [← b.inr_snd, h3, h0, zero_comp, zero_comp]
    have := isIso_of_hom_simple hi
    have := isIso_of_hom_simple hj
    exact hι.isEmpty_fermion_iso_unit.false
      (asIso (b.inr ≫ t.inv) ≪≫ (asIso (b.inl ≫ t.inv)).symm)
  · rw [show κ ^ 8 = (κ ^ 4) ^ 2 by ring, h4]; norm_num
  · rw [show κ ^ 8 = (κ ^ 4) ^ 2 by ring, h4]; norm_num

/-- A minimal extension of super vector spaces with invariant `κ`, `κ ^ 8 = 1`, is the
category `C(G_κ, q_κ)` for its positive twist, with `u` at the image of the fermion. -/
theorem isPointedCategory_of_isInvariant {ι : SVec.1 ⥤ C} [ι.Braided]
    (hι : IsMinimalExtension ι) {κ : ℂ} (h : IsInvariant ι κ) (h8 : κ ^ 8 = 1)
    {θ : 𝟭 C ≅ 𝟭 C} (hpos : IsPositiveTwist (RingHom.id ℂ) θ) :
    IsPointedCategory κ θ (ι.obj SVec.fermion) := by
  have hF := hι.isFusion
  have hmod := hpos.isModular hι.hasTrivialMugerCenter
  have hθ : IsTwist θ := hpos.1.2.1
  have := hι.additive
  have hψ := hι.simple_fermion
  have h1s : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  have hU : Function.Bijective (algebraMap ℂ (End (𝟙_ C))) := IsTensor.unit_end
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨e⟩ := nonempty_map_fermion_tensor_iso_unit ι
  rcases hι.exists_ising_or_pointed with
    ⟨σ, a1, a2, a3, a4, a5, a6, a7⟩ | ⟨a, ha, ho, ha1, haψ, hψa, hall, hinv⟩
  · exfalso
    have h8' := (hι.isIsingType_of_isInvariant h a1 a2 a3 a4 a5 a6 a7).1
    rw [h8] at h8'
    norm_num at h8'
  have hne := hι.isEmpty_fermion_iso_unit
  obtain ⟨hS, -, -⟩ := four_simples_complete e hne ha1 haψ hψa hall
  have hψinv : IsInvertible (ι.obj SVec.fermion) :=
    (exists_exactPairing_isIso_iff _).2 ⟨_, ⟨e⟩, ⟨e⟩⟩
  have hd : ∀ X : C, Simple X → IsInvertible X → ribbonScalarDim ℂ θ X = 1 := by
    intro X hX hXi
    obtain ⟨r, hr, hr'⟩ := hpos.2 (TensorCat.SimpleClass.mk X)
    obtain ⟨u⟩ := TensorCat.SimpleClass.nonempty_out_mk_iso X
    have h1 : FPdim X = 1 := (FrobeniusPerron.isInvertible_iff_FPdim_eq_one ℂ X).1 hXi
    have h2 := hpos.map_ribbonScalarDim_eq_FPdim (TensorCat.SimpleClass.mk X)
    rw [RingHom.id_apply, ribbonScalarDim_eq_of_iso ℂ θ u,
      FrobeniusPerron.FPdim_eq_of_iso u, h1] at h2
    rw [h2, Complex.ofReal_one]
  have hdψ := hd _ hψ hψinv
  have hda := hd a ha hinv
  have htψ : twistScalar ℂ θ (ι.obj SVec.fermion) = -1 := by
    have h' := braiding_self_scalar_mul_dim_sq hθ hι.bijective_algebraMap_end_fermion (q := -1)
      (by rw [braiding_map_fermion ι, neg_smul, one_smul])
    rw [hdψ] at h'
    linear_combination -h'
  have hta : twistScalar ℂ θ a = κ := smul_id_injective ℂ
    (have := hinv.simple_tensor_left ℂ a; id_nonzero (a ⊗ a))
    ((hθ.braiding_self_eq_twistScalar_smul hinv hda).symm.trans
      (hι.braiding_self_eq_smul_of_isInvariant h ho hinv))
  obtain ⟨-, htb, hsq⟩ := pointed_twists_of_fermion hmod.1 e
    (fun X hX h' => hι.nonempty_iso_of_centralize_fermion hX h') ha1 haψ htψ hda hinv
  have hone : twistScalar ℂ θ (𝟙_ C) = 1 := by
    have h' := hθ.braiding_self_eq_twistScalar_smul (IsInvertible.unit (C := C))
      (hθ.ribbonScalarDim_unit ℂ (id_nonzero _))
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id] at h'
    exact smul_id_injective ℂ (have := hU; fun h0 => id_nonzero (𝟙_ C) (by
      rw [← (λ_ (𝟙_ C)).inv_hom_id, ← Category.id_comp (λ_ (𝟙_ C)).hom, h0, zero_comp,
        comp_zero])) (h'.symm.trans (one_smul ℂ _).symm)
  -- the conclusion for any identification of the group
  have key : ∀ (G : Type) (_ : CommGroup G) (x : G → C) (u w : G), IsGroupOfSimples x →
      Nat.card G = 4 → (∀ g, g = 1 ∨ g = u ∨ g = w ∨ g = u * w) → u ^ 2 = 1 →
      w ^ 2 = (@ite G (κ ^ 4 = -1) (Classical.propDecidable _) u 1) →
      Nonempty (x u ≅ ι.obj SVec.fermion) → Nonempty (x w ≅ a) →
      IsPointedCategory κ θ (ι.obj SVec.fermion) := by
    intro G _ x u w hx hcard hG hu hw ⟨iu⟩ ⟨iw⟩
    refine ⟨hmod, G, inferInstance, x, u, w, hx, hcard, hG, hu, hw, ⟨iu⟩,
      fun g => hd _ (hx.simple g) (hx.isPointed _ (hx.simple g)), ?_, ?_, ?_, ?_⟩
    · rw [twistScalar_eq_of_iso ℂ θ (hx.unit_iso h1s).some, hone]
    · rw [twistScalar_eq_of_iso ℂ θ iu, htψ]
    · rw [twistScalar_eq_of_iso ℂ θ iw, hta]
    · rw [← twistScalar_eq_of_iso ℂ θ (hx.tensor_iso u w).some,
        twistScalar_eq_of_iso ℂ θ (iu ⊗ᵢ iw), htb, hta]
  rw [hta] at hsq
  rcases hsq with ⟨⟨eaa⟩, h4⟩ | ⟨⟨eaa⟩, h4⟩
  · obtain ⟨hx, hu⟩ := isGroupOfSimples_klein e hne ha1 haψ hψa hall eaa
    refine key _ inferInstance _ (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1)) hx
      (by simp) (by decide) (by decide) ?_ hu ?_
    · rw [if_neg (by rw [h4]; norm_num)]
      decide
    · exact ⟨(λ_ _) ≪≫ ρ_ a⟩
  · obtain ⟨hx, hu⟩ := isGroupOfSimples_zmod_four e hne ha1 haψ hψa hall eaa
    refine key _ inferInstance _ (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 1) hx
      (by simp) (by decide) (by decide) ?_ hu ?_
    · rw [if_pos h4]
      decide
    · exact ⟨ρ_ a⟩

end Pointed

end StandardForms.SixteenFold
