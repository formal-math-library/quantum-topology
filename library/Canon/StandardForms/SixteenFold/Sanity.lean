import Canon.StandardForms.SixteenFold
import Canon.Lemmas.StandardForms.SixteenFold.IsingKind
import Canon.Lemmas.StandardForms.SixteenFold.Parameters
import Canon.Lemmas.StandardForms.SixteenFold.PointedKind
import Canon.Lemmas.ModularExtension.SixteenFold
import Canon.Lemmas.ModularExtension.Sixteen.PositiveTwist
import Canon.Lemmas.ModularExtension.Sixteen.Std
import Canon.Lemmas.ModularExtension.Sixteen.TypeInvariant
import Canon.Lemmas.TensorCat.IsingBraiding
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.IsingFPdim
import Canon.Lemmas.TensorCat.PointedBraided.Transport
import Canon.Lemmas.TensorCat.PositiveSpherical
import Canon.TensorCat.PreMetricGroupCategory
import Canon.TensorCat.ToricCode.Sanity

/-!
# Tests for the categories of the sixteen-fold way

* `IsIsingCategory`: for each `ζ` with `ζ⁸ = -1` the matrix model of the Ising data is an
  example; the toric code is none; an `I_ζ` has the Ising fusion rules, the scalar on every
  morphism `𝟙 ⟶ σ ⊗ σ` is `ζ`, `ζ⁸ = -1`, and `ζ` is determined by the category.
* `IsPointedCategory`: the matrix model of the cyclic data is `C(G_κ, q_κ)` for `κ⁴ = -1`, the
  type of the group `ℤ/4`; the toric code is `C(G_1, q_1)` and the three-fermion category is
  `C(G_{-1}, q_{-1})`; the toric code is no other one with its twist; the category is then the
  category of a pre-metric group with four elements; `ψ` is a simple object of twist `-1` and
  dimension `1` that squares to the unit, and not the unit; for `κ⁴ = -1` some simple object
  squares to `ψ`, and otherwise every one squares to the unit; `κ⁸ = 1`.
* `IsToricCode`: the toric code is one and the three-fermion category is none; it is the same
  as being equivalent to the model, and the anyons form `ℤ/2 × ℤ/2` with one fermion.
-/

namespace StandardForms.SixteenFold.Tests

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.ToricCodeSanity
  groupCohomology

universe v u

section Ising

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] {ζ : ℂ}

/-- An `I_ζ` has the Ising fusion rules. -/
theorem isIsing_of_isIsingCategory (h : IsIsingCategory C ζ) : IsIsing C := by
  obtain ⟨hF, hI, -⟩ := h
  exact (isIsing_iff_FPdimCat_eq_four ℂ).2 hI

/-- An `I_ζ` has simple objects `ψ` and `σ` that are, with the unit, all the simple objects;
the braiding of `ψ` with itself is `-1`, and that of `σ` with itself is `ζ` on the morphisms
from the unit and `ζ⁻³` on those from `ψ`. -/
theorem exists_scalars (h : IsIsingCategory C ζ) :
    ∃ ψ σ : C, Simple ψ ∧ Simple σ ∧ IsEmpty (ψ ≅ 𝟙_ C) ∧
      (∀ Y : C, Simple Y → Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ ψ) ∨ Nonempty (Y ≅ σ)) ∧
      (β_ ψ ψ).hom = (-1 : ℂ) • 𝟙 (ψ ⊗ ψ) ∧
      (∀ f : 𝟙_ C ⟶ σ ⊗ σ, f ≫ (β_ σ σ).hom = ζ • f) ∧
      (∀ g : ψ ⟶ σ ⊗ σ, g ≫ (β_ σ σ).hom = (ζ ^ 3)⁻¹ • g) ∧
      ζ ≠ 0 ∧ ((ζ ^ 3)⁻¹) ^ 2 = -ζ ^ 2 := by
  have hIs := isIsing_of_isIsingCategory h
  obtain ⟨hF, -, ψ, σ, hψ, hσ, hψ1, b, ⟨hb⟩, e, he⟩ := h
  obtain ⟨h1s, δ, X, hδ, hX, hδ1, hall, hδδ, hδX, hXδ, b', ⟨hb'⟩, ⟨e'⟩⟩ := hIs
  have := IsLocallyFinite.hasKernels ℂ C
  have hns : ∀ {W : C} (d : BinaryBicone (𝟙_ C) W), Simple W → ¬ Simple d.pt := by
    intro W d hW hs
    have : Mono d.inl := (SplitMono.mk d.fst d.inl_fst).mono
    have hne0 : d.inl ≠ 0 := fun h0 => id_nonzero (𝟙_ C) (by rw [← d.inl_fst, h0, zero_comp])
    have hiso : IsIso d.inl := (Simple.mono_isIso_iff_nonzero _).mpr hne0
    have h0 : d.snd = 0 := by rw [← cancel_epi d.inl, d.inl_snd, comp_zero]
    exact id_nonzero W (by rw [← d.inr_snd, h0, comp_zero])
  obtain ⟨dd⟩ := hδδ
  have hX1 : IsEmpty (X ≅ 𝟙_ C) :=
    ⟨fun i => hns b' hδ (Simple.of_iso (e'.symm ≪≫ (i ⊗ᵢ i) ≪≫ λ_ _))⟩
  have hXδ' : IsEmpty (X ≅ δ) :=
    ⟨fun i => hns b' hδ (Simple.of_iso (e'.symm ≪≫ (i ⊗ᵢ i) ≪≫ dd))⟩
  obtain ⟨s⟩ : Nonempty (σ ≅ X) := by
    rcases hall σ hσ with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ | hi
    · exact (hns b hψ (Simple.of_iso (e.symm ≪≫ (i ⊗ᵢ i) ≪≫ λ_ _))).elim
    · exact (hns b hψ (Simple.of_iso (e.symm ≪≫ (i ⊗ᵢ i) ≪≫ dd))).elim
    · exact hi
  obtain ⟨p⟩ : Nonempty (ψ ≅ δ) := by
    rcases hall ψ hψ with ⟨⟨i⟩⟩ | hi | ⟨⟨i⟩⟩
    · exact (hψ1.false i).elim
    · exact hi
    · exfalso
      let f : ψ ⟶ b'.pt := b.inr ≫ e.inv ≫ (s ⊗ᵢ s).hom ≫ e'.hom
      have hf1 : f ≫ b'.fst = 0 := by
        by_contra hne
        have := isIso_of_hom_simple hne
        exact hX1.false (i.symm ≪≫ asIso (f ≫ b'.fst))
      have hf2 : f ≫ b'.snd = 0 := by
        by_contra hne
        have := isIso_of_hom_simple hne
        exact hXδ'.false (i.symm ≪≫ asIso (f ≫ b'.snd))
      have hf : f = 0 := by
        rw [← Category.comp_id f, ← IsBilimit.binary_total hb', Preadditive.comp_add,
          reassoc_of% hf1, reassoc_of% hf2, zero_comp, zero_comp, add_zero]
      refine id_nonzero ψ ?_
      have hr : b.inr = f ≫ e'.inv ≫ (s ⊗ᵢ s).inv ≫ e.hom := by simp [f]
      rw [← b.inr_snd, hr, hf, zero_comp, zero_comp]
  have hσ1 : IsEmpty (σ ≅ 𝟙_ C) := ⟨fun i => hX1.false (s.symm ≪≫ i)⟩
  have hσψ : IsEmpty (σ ≅ ψ) := ⟨fun i => hXδ'.false (s.symm ≪≫ i ≪≫ p)⟩
  have hall' : ∀ Y : C, Simple Y →
      Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ ψ) ∨ Nonempty (Y ≅ σ) := fun Y hY =>
    (hall Y hY).imp id (Or.imp (fun ⟨i⟩ => ⟨i ≪≫ p.symm⟩) fun ⟨i⟩ => ⟨i ≪≫ s.symm⟩)
  obtain ⟨hψψ, -, r, r', hr0, hr2, hr, hr'⟩ := exists_isingBraidingScalars ℂ hψ hσ hψ1 hσ1 hσψ
    hall' ⟨(p ⊗ᵢ p) ≪≫ dd⟩ ⟨(p ⊗ᵢ s) ≪≫ hδX.some ≪≫ s.symm⟩
    ⟨(s ⊗ᵢ p) ≪≫ hXδ.some ≪≫ s.symm⟩ ⟨b, ⟨hb⟩, ⟨e⟩⟩
  have he' : e.inv ≫ (β_ σ σ).hom =
      (ζ • (b.fst ≫ b.inl) + ζ ^ (-3 : ℤ) • (b.snd ≫ b.inr)) ≫ e.inv := by
    rw [← he]
    simp
  have h1 : b.inl ≫ e.inv ≠ 0 := fun h0 => id_nonzero (𝟙_ C) (by
    rw [← b.inl_fst, show b.inl = (b.inl ≫ e.inv) ≫ e.hom by simp, h0, zero_comp, zero_comp])
  have h2 : b.inr ≫ e.inv ≠ 0 := fun h0 => id_nonzero ψ (by
    rw [← b.inr_snd, show b.inr = (b.inr ≫ e.inv) ≫ e.hom by simp, h0, zero_comp, zero_comp])
  have er : r = ζ := smul_left_injective ℂ h1 (by
    change r • (b.inl ≫ e.inv) = ζ • (b.inl ≫ e.inv)
    rw [← hr, Category.assoc, he']
    simp)
  have er' : r' = (ζ ^ 3)⁻¹ := smul_left_injective ℂ h2 (by
    change r' • (b.inr ≫ e.inv) = (ζ ^ 3)⁻¹ • (b.inr ≫ e.inv)
    rw [← hr', Category.assoc, he']
    simp [zpow_neg, zpow_ofNat])
  subst er er'
  exact ⟨ψ, σ, hψ, hσ, hψ1, hall', hψψ, hr, hr', hr0, hr2⟩

/-- The parameter of an `I_ζ` satisfies `ζ⁸ = -1`. -/
theorem pow_eight_of_isIsingCategory (h : IsIsingCategory C ζ) : ζ ^ 8 = -1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h0, h2⟩ := exists_scalars h
  field_simp at h2
  linear_combination h2

/-- A category is `I_ζ` for at most one `ζ`. -/
theorem isIsingCategory_unique {ζ' : ℂ} (h : IsIsingCategory C ζ) (h' : IsIsingCategory C ζ') :
    ζ = ζ' := by
  have h8 := pow_eight_of_isIsingCategory h'
  obtain ⟨ψ, σ, -, -, -, hall, hψψ, hσ, -⟩ := exists_scalars h
  obtain ⟨hF, -, ψ', σ', -, hσ', -, b, -, e, he⟩ := h'
  have := IsFusion.simple_unit ℂ C
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have hβ : (b.inl ≫ e.inv) ≫ (β_ σ' σ').hom = ζ' • (b.inl ≫ e.inv) := by
    rw [← cancel_mono e.hom]
    simp only [Category.assoc, Linear.smul_comp, he, Iso.inv_hom_id, Category.comp_id]
    simp
  have h0 : b.inl ≫ e.inv ≠ 0 := fun h0 => id_nonzero (𝟙_ C) (by
    rw [← b.inl_fst, show b.inl = (b.inl ≫ e.inv) ≫ e.hom by simp, h0, zero_comp, zero_comp])
  -- transport of the scalar along an isomorphism of `σ'` with another object
  have key : ∀ {X : C} (i : σ' ≅ X) {s : ℂ},
      (∀ f : 𝟙_ C ⟶ X ⊗ X, f ≫ (β_ X X).hom = s • f) → ζ' = s := by
    intro X i s hs
    refine smul_left_injective ℂ (?_ : (b.inl ≫ e.inv) ≫ (i ⊗ᵢ i).hom ≠ 0) ?_
    · exact fun hz => h0 (by rw [← cancel_mono (i ⊗ᵢ i).hom, hz, zero_comp])
    · change ζ' • _ = s • ((b.inl ≫ e.inv) ≫ (i ⊗ᵢ i).hom)
      rw [← hs, ← Linear.smul_comp, ← hβ]
      simp
  rcases hall σ' hσ' with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
  · exfalso
    have h1 := key i (s := (1 : ℂ)) fun f => by
      rw [one_smul, braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, Category.comp_id]
    rw [h1] at h8
    norm_num at h8
  · exfalso
    have h1 := key i (s := (-1 : ℂ)) fun f => by
      rw [hψψ, Linear.comp_smul, Category.comp_id]
    rw [h1] at h8
    norm_num at h8
  · exact (key i hσ).symm

end Ising

/-- For each `ζ` with `ζ⁸ = -1` there is an `I_ζ`. -/
theorem exists_isIsingCategory {ζ : ℂ} (h : ζ ^ 8 = -1) :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : BraidedCategory C), IsIsingCategory C ζ := by
  obtain ⟨ε, hε, hs, -⟩ := exists_sign h
  obtain ⟨h8, hs'⟩ := pow_eight_of_sign h hε
  have h16 : (ε * ζ⁻¹) ^ 16 = 1 := by
    rw [show (ε * ζ⁻¹) ^ 16 = ((ε * ζ⁻¹) ^ 8) ^ 2 by ring, h8]
    norm_num
  let E := Sixteen.std ⟨_, h16⟩
  obtain ⟨σ, hσ, -, -, hall, hl, hr, b, hb, t, e₁, e₂⟩ := exists_isingData
    E.isMinimalExtension (Sixteen.hasType_std ⟨_, h16⟩).isInvariant h8
  obtain ⟨a₁, a₂⟩ := rSymbols_eq h8 hε (hs'.trans hs)
  have hinv : ε * (ε * ζ⁻¹)⁻¹ = ζ := by rcases hε with rfl | rfl <;> simp
  rw [a₁, hinv] at e₁
  rw [a₂, hinv] at e₂
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := E.carrier)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := E.carrier)
  have hψ := E.isMinimalExtension.simple_fermion
  refine ⟨E.carrier, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    E.isFusion, (isIsing_iff_FPdimCat_eq_four ℂ).1 ⟨IsFusion.simple_unit ℂ _, _, σ, hψ, hσ,
      E.isMinimalExtension.isEmpty_fermion_iso_unit, hall,
      nonempty_map_fermion_tensor_iso_unit E.ι, hl, hr, b, ⟨hb⟩, ⟨t⟩⟩,
    _, σ, hψ, hσ, E.isMinimalExtension.isEmpty_fermion_iso_unit, b, ⟨hb⟩, t, ?_⟩
  rw [← Category.id_comp (t.inv ≫ (β_ σ σ).hom ≫ t.hom), ← IsBilimit.binary_total hb]
  have k₁ := congrArg (fun f => b.fst ≫ f ≫ t.hom) e₁
  have k₂ := congrArg (fun f => b.snd ≫ f ≫ t.hom) e₂
  simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul, Iso.inv_hom_id,
    Category.comp_id] at k₁ k₂
  rw [Preadditive.add_comp, Category.assoc, Category.assoc, k₁, k₂]
  simp [zpow_neg, zpow_ofNat]

/-- The toric code, which is pointed, is no Ising category. -/
theorem not_isIsingCategory_toricCode (ζ : ℂ) : ¬ IsIsingCategory ToricCode.1 ζ := by
  rintro ⟨_, ⟨-, hnp⟩, -⟩
  obtain ⟨-, -, -, hp, -⟩ := toricCode_modular_data
  exact hnp hp

section Pointed

/-- For `κ⁴ = -1`, say `κ = exp(πi/4)`, the matrix model of the cyclic data is a
`C(G_κ, q_κ)`, with `ψ` the image of the fermion. -/
theorem exists_isPointedCategory_cyclic {κ : ℂ} (h : κ ^ 4 = -1) :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : BraidedCategory C) (_ : RightRigidCategory C)
      (θ : 𝟭 C ≅ 𝟭 C) (ψ : C), IsPointedCategory κ θ ψ := by
  have h8 : κ ^ 8 = 1 := by
    rw [show κ ^ 8 = (κ ^ 4) ^ 2 by ring, h]
    norm_num
  have h16 : κ ^ 16 = 1 := by
    rw [show κ ^ 16 = (κ ^ 8) ^ 2 by ring, h8]
    norm_num
  let E := Sixteen.std ⟨κ, h16⟩
  have := E.isFusion
  let _ : RightRigidCategory E.carrier :=
    (IsMultitensor.rigidCategory ℂ E.carrier).toRightRigidCategory
  have hι := E.isMinimalExtension
  have hinvκ := (Sixteen.hasType_std ⟨κ, h16⟩).isInvariant
  obtain ⟨θ, hθ⟩ := hι.exists_isPositiveTwist
  have hmod := hθ.isModular hι.hasTrivialMugerCenter
  have hT : IsTwist θ := hθ.1.2.1
  have h1s : Simple (𝟙_ E.carrier) := IsFusion.simple_unit ℂ _
  have hU : Function.Bijective (algebraMap ℂ (End (𝟙_ E.carrier))) := IsTensor.unit_end
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := E.carrier)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := E.carrier)
  have hψ := hι.simple_fermion
  obtain ⟨e⟩ := nonempty_map_fermion_tensor_iso_unit E.ι
  rcases hι.exists_ising_or_pointed with
    ⟨σ, a1, a2, a3, a4, a5, a6, a7⟩ | ⟨a, ha, ho, ha1, haψ, hψa, hall, hinv⟩
  · have h8' := (hι.isIsingType_of_isInvariant hinvκ a1 a2 a3 a4 a5 a6 a7).1
    rw [h8] at h8'
    norm_num at h8'
  have hne := hι.isEmpty_fermion_iso_unit
  have hd : ∀ X : E.carrier, Simple X → IsInvertible X → ribbonScalarDim ℂ θ X = 1 := by
    intro X hX hXi
    obtain ⟨u⟩ := TensorCat.SimpleClass.nonempty_out_mk_iso X
    have h1 : FPdim X = 1 := (FrobeniusPerron.isInvertible_iff_FPdim_eq_one ℂ X).1 hXi
    have h2 := hθ.map_ribbonScalarDim_eq_FPdim (TensorCat.SimpleClass.mk X)
    rw [RingHom.id_apply, ribbonScalarDim_eq_of_iso ℂ θ u,
      FrobeniusPerron.FPdim_eq_of_iso u, h1] at h2
    rw [h2, Complex.ofReal_one]
  have hψinv : IsInvertible (E.ι.obj SVec.fermion) :=
    (exists_exactPairing_isIso_iff _).2 ⟨_, ⟨e⟩, ⟨e⟩⟩
  have htψ : twistScalar ℂ θ (E.ι.obj SVec.fermion) = -1 := by
    have h' := braiding_self_scalar_mul_dim_sq hT hι.bijective_algebraMap_end_fermion (q := -1)
      (by rw [braiding_map_fermion E.ι, neg_smul, one_smul])
    rw [hd _ hψ hψinv] at h'
    linear_combination -h'
  have hta : twistScalar ℂ θ a = κ := smul_id_injective ℂ
    (have := hinv.simple_tensor_left ℂ a; id_nonzero (a ⊗ a))
    ((hT.braiding_self_eq_twistScalar_smul hinv (hd a ha hinv)).symm.trans
      (hι.braiding_self_eq_smul_of_isInvariant hinvκ ho hinv))
  obtain ⟨-, htb, hsq⟩ := pointed_twists_of_fermion hmod.1 e
    (fun X hX h' => hι.nonempty_iso_of_centralize_fermion hX h') ha1 haψ htψ (hd a ha hinv) hinv
  have hone : twistScalar ℂ θ (𝟙_ E.carrier) = 1 := by
    have h' := hT.braiding_self_eq_twistScalar_smul (IsInvertible.unit (C := E.carrier))
      (hT.ribbonScalarDim_unit ℂ (id_nonzero _))
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id] at h'
    exact smul_id_injective ℂ (have := hU; fun h0 => id_nonzero (𝟙_ E.carrier) (by
      rw [← (λ_ (𝟙_ E.carrier)).inv_hom_id, ← Category.id_comp (λ_ (𝟙_ E.carrier)).hom, h0,
        zero_comp, comp_zero])) (h'.symm.trans (one_smul ℂ _).symm)
  rcases hsq with ⟨-, h4⟩ | ⟨⟨eaa⟩, -⟩
  · rw [hta, h] at h4
    norm_num at h4
  obtain ⟨hx, ⟨iu⟩⟩ := isGroupOfSimples_zmod_four e hne ha1 haψ hψa hall eaa
  refine ⟨E.carrier, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, θ, E.ι.obj SVec.fermion, hmod, _, inferInstance, _, Multiplicative.ofAdd 2,
    Multiplicative.ofAdd 1, hx, by simp, by decide, by decide, ?_, ⟨iu⟩,
    fun g => hd _ (hx.simple g) (hx.isPointed _ (hx.simple g)), ?_, ?_, ?_, ?_⟩
  · rw [if_pos h]
    decide
  · rw [twistScalar_eq_of_iso ℂ θ (hx.unit_iso h1s).some, hone]
  · exact (twistScalar_eq_of_iso ℂ θ iu).trans htψ
  · exact (twistScalar_eq_of_iso ℂ θ (ρ_ a)).trans hta
  · exact (twistScalar_eq_of_iso ℂ θ ((hx.tensor_iso (Multiplicative.ofAdd (2 : ZMod 4))
      (Multiplicative.ofAdd 1)).some.symm ≪≫ (iu ⊗ᵢ ρ_ a))).trans (htb.trans hta)

/-- The toric code, with its twist and the fermion of index `(1, 1)`, is `C(G_1, q_1)`. -/
theorem isPointedCategory_toricCode :
    ∃ ψ, IsPointedCategory 1 ToricCode.twist ψ := by
  obtain ⟨x, hm, -, -, hx, hd, ht, -, -⟩ := toricCode_modular_data
  refine ⟨x (Multiplicative.ofAdd (1, 1)), hm, _, inferInstance, x,
    Multiplicative.ofAdd (1, 1), Multiplicative.ofAdd (1, 0), hx, ?_, by decide, by decide, ?_,
    ⟨Iso.refl _⟩, hd, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]
    decide
  · rw [if_neg (by norm_num)]
    decide
  all_goals rw [ht]
  all_goals first | rw [if_pos (by decide)] | rw [if_neg (by decide)]

/-- The three-fermion category, with its twist, is `C(G_{-1}, q_{-1})`. -/
theorem isPointedCategory_threeFermion :
    ∃ ψ, IsPointedCategory (-1) ThreeFermion.twist ψ := by
  obtain ⟨x, hm, -, -, hx, hd, ht, -, -⟩ := threeFermion_modular_data
  refine ⟨x (Multiplicative.ofAdd (1, 1)), hm, _, inferInstance, x,
    Multiplicative.ofAdd (1, 1), Multiplicative.ofAdd (1, 0), hx, ?_, by decide, by decide, ?_,
    ⟨Iso.refl _⟩, hd, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]
    decide
  · rw [if_neg (by norm_num)]
    decide
  all_goals rw [ht]
  all_goals first | rw [if_pos (by decide)] | rw [if_neg (by decide)]

/-- With its twist the toric code is `C(G_κ, q_κ)` for no `κ` other than `1`. -/
theorem eq_one_of_isPointedCategory_toricCode {κ : ℂ} {ψ : ToricCode.1}
    (h : IsPointedCategory κ ToricCode.twist ψ) : κ = 1 := by
  obtain ⟨-, G, _, y, u, w, hy, hcard, hG, hu, hw, -, -, -, hyu, hyw, hyuw⟩ := h
  obtain ⟨x, -, -, -, hx, -, ht, -, -⟩ := toricCode_modular_data
  obtain ⟨a, ⟨ea⟩, -⟩ := hx.2.1 (y u) (hy.1 u)
  obtain ⟨c, ⟨ec⟩, -⟩ := hx.2.1 (y w) (hy.1 w)
  rw [twistScalar_eq_of_iso ℂ _ ec, ht] at hyw
  rw [twistScalar_eq_of_iso ℂ _ ea, ht] at hyu
  by_cases hc : c = Multiplicative.ofAdd (1, 1)
  · exfalso
    by_cases ha : a = Multiplicative.ofAdd (1, 1)
    · have huw : u = w := by
        obtain ⟨g, -, hg⟩ := hy.2.1 (y u) (hy.1 u)
        exact (hg u ⟨Iso.refl _⟩).trans
          (hg w ⟨ea ≪≫ eqToIso (by rw [ha, hc]) ≪≫ ec.symm⟩).symm
      have hall : ∀ g : G, g = 1 ∨ g = u := fun g => by
        rcases hG g with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact Or.inr (h.trans huw.symm)
        · exact Or.inl (by rw [h, ← huw, ← sq, hu])
      have := Nat.finite_of_card_ne_zero (α := G) (by omega)
      have h2 : Nat.card G ≤ Nat.card (Fin 2) :=
        Nat.card_le_card_of_surjective (fun i : Fin 2 => if i = 0 then (1 : G) else u)
          fun g => (hall g).elim (fun h => ⟨0, by simp [h]⟩) fun h => ⟨1, by simp [h]⟩
      rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fin] at h2
      omega
    · rw [if_neg ha] at hyu
      norm_num at hyu
  · rw [if_neg hc] at hyw
    exact hyw.symm

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]

/-- A `C(G_κ, q_κ)` is the category of a pre-metric group of four elements. -/
theorem exists_isPreMetricGroupCategory {κ : ℂ} {θ : 𝟭 C ≅ 𝟭 C} {ψ : C}
    (h : IsPointedCategory κ θ ψ) :
    ∃ (G : Type) (_ : CommGroup G) (q : G → ℂˣ), Nat.card G = 4 ∧
      IsPreMetricGroupCategory ℂ θ q := by
  obtain ⟨hm, G, _, x, -, -, hx, hcard, -, -, -, -, hd, -, -, -, -⟩ := h
  have hF : IsFusion ℂ C := hm.1.1
  obtain ⟨q, hq⟩ := hx.exists_units_braiding_self (k := ℂ)
  refine ⟨G, inferInstance, q, hcard, hm.1, hx.isPointed, x, hx.1, hx.2.1, hx.2.2.1,
    fun g => hq g (x g) ⟨Iso.refl _⟩, fun g => ?_⟩
  have := hx.1 g
  have hb := IsLocallyFinite.bijective_algebraMap_end ℂ (x g)
  have hq' := braiding_self_scalar_mul_dim_sq hm.1.2.1 hb (hq g (x g) ⟨Iso.refl _⟩)
  rw [hd, mul_one, mul_one, mul_one] at hq'
  rw [hq']
  exact (twistScalar_smul_id ℂ θ hb).symm

/-- For `κ⁴ ≠ -1` every simple object of a `C(G_κ, q_κ)` squares to the unit. -/
theorem tensor_self_iso_unit {κ : ℂ} {θ : 𝟭 C ≅ 𝟭 C} {ψ : C}
    (h : IsPointedCategory κ θ ψ) (hκ : κ ^ 4 ≠ -1) (X : C) (hX : Simple X) :
    Nonempty (X ⊗ X ≅ 𝟙_ C) := by
  obtain ⟨hm, G, _, x, u, w, hx, -, hG, hu, hw, -⟩ := h
  have hF : IsFusion ℂ C := hm.1.1
  rw [if_neg hκ] at hw
  obtain ⟨g, ⟨e⟩, -⟩ := hx.2.1 X hX
  have hg : g * g = 1 := by
    rw [← sq]
    rcases hG g with rfl | rfl | rfl | rfl
    · exact one_pow 2
    · exact hu
    · exact hw
    · rw [mul_pow, hu, hw, one_mul]
  obtain ⟨i⟩ := hx.2.2.1 g g
  obtain ⟨j⟩ := IsGroupOfSimples.unit_iso hx (IsFusion.simple_unit ℂ C)
  exact ⟨(e ⊗ᵢ e) ≪≫ i ≪≫ eqToIso (by rw [hg]) ≪≫ j⟩

/-- The object `ψ` of a `C(G_κ, q_κ)` is simple, not the unit, of twist `-1` and dimension
`1`, and squares to the unit; the other two simple objects have twist `κ`. -/
theorem fermion_properties {κ : ℂ} {θ : 𝟭 C ≅ 𝟭 C} {ψ : C} (h : IsPointedCategory κ θ ψ) :
    Simple ψ ∧ IsEmpty (ψ ≅ 𝟙_ C) ∧ twistScalar ℂ θ ψ = -1 ∧ ribbonScalarDim ℂ θ ψ = 1 ∧
      Nonempty (ψ ⊗ ψ ≅ 𝟙_ C) ∧
      ∀ X : C, Simple X → IsEmpty (X ≅ 𝟙_ C) → IsEmpty (X ≅ ψ) → twistScalar ℂ θ X = κ := by
  obtain ⟨hm, G, _, x, u, w, hx, -, hG, hu, -, ⟨e⟩, hd, ht1, htu, htw, htuw⟩ := h
  have hF : IsFusion ℂ C := hm.1.1
  obtain ⟨j⟩ := IsGroupOfSimples.unit_iso hx (IsFusion.simple_unit ℂ C)
  refine ⟨have := hx.1 u; Simple.of_iso e.symm, ⟨fun i => ?_⟩,
    by rw [← twistScalar_eq_of_iso ℂ θ e, htu],
    by rw [← ribbonScalarDim_eq_of_iso ℂ θ e, hd], ?_, fun X hX h1 hψ => ?_⟩
  · rw [twistScalar_eq_of_iso ℂ θ (e ≪≫ i ≪≫ j.symm), ht1] at htu
    norm_num at htu
  · obtain ⟨i⟩ := hx.2.2.1 u u
    exact ⟨(e.symm ⊗ᵢ e.symm) ≪≫ i ≪≫ eqToIso (by rw [← sq, hu]) ≪≫ j⟩
  · obtain ⟨g, ⟨i⟩, -⟩ := hx.2.1 X hX
    rw [twistScalar_eq_of_iso ℂ θ i]
    rcases hG g with rfl | rfl | rfl | rfl
    · exact (h1.false (i ≪≫ j)).elim
    · exact (hψ.false (i ≪≫ e)).elim
    · exact htw
    · exact htuw

/-- For `κ⁴ = -1` some simple object of a `C(G_κ, q_κ)` squares to `ψ`, as in `ℤ/4`. -/
theorem exists_tensor_self_iso_fermion {κ : ℂ} {θ : 𝟭 C ≅ 𝟭 C} {ψ : C}
    (h : IsPointedCategory κ θ ψ) (hκ : κ ^ 4 = -1) :
    ∃ X : C, Simple X ∧ Nonempty (X ⊗ X ≅ ψ) := by
  obtain ⟨-, G, _, x, u, w, hx, -, -, -, hw, ⟨e⟩, -⟩ := h
  rw [if_pos hκ] at hw
  obtain ⟨i⟩ := hx.2.2.1 w w
  exact ⟨x w, hx.1 w, ⟨i ≪≫ eqToIso (by rw [← sq, hw]) ≪≫ e⟩⟩

/-- In a `C(G_κ, q_κ)` the parameter satisfies `κ⁸ = 1`: it is a fourth root of `1` if the
objects of `v` square to the unit and a fourth root of `-1` if they square to `ψ`. -/
theorem pow_eight_of_isPointedCategory {κ : ℂ} {θ : 𝟭 C ≅ 𝟭 C} {ψ : C}
    (h : IsPointedCategory κ θ ψ) : κ ^ 8 = 1 := by
  obtain ⟨hm, G, _, x, u, w, hx, hcard, hG, hu, -, -, hd, -, htu, htw, htuw⟩ := h
  have hF : IsFusion ℂ C := hm.1.1
  obtain ⟨-, ι, _, hι, ⟨φ⟩, -⟩ := exists_minimalExtension_of_pointed hm hx hG hu hd htu htw htuw
  have h1s : Simple (𝟙_ C) := hx.simple_unit
  have := Nat.finite_of_card_ne_zero (α := G) (by omega)
  have hbij : Function.Bijective ![1, u, w, u * w] :=
    (Nat.bijective_iff_surjective_and_card _).2 ⟨fun g => by
      rcases hG g with h | h | h | h
      exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩, ⟨3, h.symm⟩], by simp [hcard]⟩
  have hw1 : w ≠ 1 := hbij.1.ne (show (2 : Fin 4) ≠ 0 by decide)
  have hwu : w ≠ u := hbij.1.ne (show (2 : Fin 4) ≠ 1 by decide)
  have := hι.simple_fermion
  have := hx.simple w
  obtain ⟨-, -, hsq⟩ := pointed_twists_of_fermion hm.1
    (nonempty_map_fermion_tensor_iso_unit ι).some
    (fun X hX h' => hι.nonempty_iso_of_centralize_fermion hX h') (a := x w)
    ⟨fun j => hw1 (hx.eq_of_iso (j ≪≫ (hx.unit_iso h1s).some.symm))⟩
    ⟨fun j => hwu (hx.eq_of_iso (j ≪≫ φ))⟩
    ((twistScalar_eq_of_iso ℂ θ φ).trans htu) (hd w) (hx.isPointed _ (hx.simple w))
  rw [htw] at hsq
  rw [show κ ^ 8 = (κ ^ 4) ^ 2 by ring]
  rcases hsq with ⟨-, h4⟩ | ⟨-, h4⟩ <;> rw [h4] <;> norm_num

end Pointed

/-- The toric code is the Drinfeld centre of the `ℤ/2`-graded vector spaces. -/
theorem isToricCode_toricCode : IsToricCode ToricCode.1 :=
  toricCode_isBraidedEquivalent_drinfeldCenter

/-- The three-fermion category is no toric code. -/
theorem not_isToricCode_threeFermion : ¬ IsToricCode ThreeFermion.1 := fun h =>
  not_isBraidedEquivalent_toricCode_threeFermion (isToricCode_toricCode.trans h.symm)

/-- A category is a toric code exactly when it is braided equivalent to the model
`ToricCode.1` on the vector spaces graded by `ℤ/2 × ℤ/2`. -/
theorem isToricCode_iff_isBraidedEquivalent {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] :
    IsToricCode C ↔ IsBraidedEquivalent ℂ C ToricCode.1 :=
  ⟨fun h => h.trans isToricCode_toricCode.symm, fun h => h.trans isToricCode_toricCode⟩

/-- The anyons of a toric code: the classes of its simple objects form the group
`ℤ/2 × ℤ/2`, one of them is a fermion, braiding with itself by `-1`, and the other three braid
with themselves by `1`. -/
theorem exists_anyons_of_isToricCode {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] (h : IsToricCode C) :
    ∃ y : Multiplicative (ZMod 2 × ZMod 2) → C, IsGroupOfSimples y ∧
      ∀ g, (β_ (y g) (y g)).hom =
        (if g = Multiplicative.ofAdd (1, 1) then (-1 : ℂ) else 1) • 𝟙 (y g ⊗ y g) := by
  obtain ⟨F, hB, hF, hE⟩ := (isToricCode_iff_isBraidedEquivalent.1 h).symm
  have := hF.additive
  have := hF.linear
  obtain ⟨x, hm, -, -, hx, hd, ht, -, -⟩ := toricCode_modular_data
  refine ⟨fun g => F.obj (x g), hx.map_of_isEquivalence F, fun g => ?_⟩
  refine map_braiding_self_eq_smul F ?_
  rw [← ht g]
  have hF' : IsFusion ℂ ToricCode.1 := hm.1.1
  have hT : IsTwist ToricCode.twist := hm.1.2.1
  have := hx.simple g
  exact hT.braiding_self_eq_twistScalar_smul (hx.isPointed _ (hx.simple g)) (hd g)

end StandardForms.SixteenFold.Tests
