import Canon.Other.Proofs.Category.QuantumDimension
import Canon.Other.Proofs.Lemmas.Category.Pivotal
import Canon.Other.Proofs.QuantumInvariant.StateSum.BarrettWestbury
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.DirectSum.TensorProduct

/-!
# Complete families of simple objects

In a finite semisimple spherical category the members of a complete family have scalar
endomorphisms and no morphisms between one another, every object with scalar endomorphisms is
isomorphic to one of them, and so two complete families agree up to isomorphism and have the same
sum of squared dimensions. In an additive spherical category a finite complete family forces the
trace pairing to be non-degenerate.
-/

open CategoryTheory MonoidalCategory TensorProduct

namespace Canon

universe w v u i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C]

theorem StateSum.finrank_hom_comm [IsFiniteSemisimpleSpherical k C] (X Y : C) :
    Module.finrank k (X ⟶ Y) = Module.finrank k (Y ⟶ X) := by
  have h := (LinearEquiv.ofBijective _
    (StateSum.homTracePairing_flip_bijective k X Y)).finrank_eq
  rw [h, Subspace.dual_finrank_eq]

namespace IsCompleteSimpleFamily

variable {ι : Type i} [Fintype ι] [DecidableEq ι] {J : ι → C}
  (hJ : IsCompleteSimpleFamily k J)

include hJ

section AdditiveSpherical

variable [IsAdditiveSpherical k C]

theorem finrank_hom (X Y : C) :
    Module.finrank k (X ⟶ Y) =
      ∑ a, Module.finrank k (X ⟶ J a) * Module.finrank k (J a ⟶ Y) := by
  rw [← (LinearEquiv.ofBijective _ (hJ.composition_bijective X Y)).finrank_eq]
  rw [((DirectSum.linearEquivFunOnFintype k ι fun a => (X ⟶ J a) ⊗[k] (J a ⟶ Y))).finrank_eq,
    Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun a _ => Module.finrank_tensorProduct

theorem finrank_end (a : ι) : Module.finrank k (J a ⟶ J a) = 1 := by
  have hle : Module.finrank k (J a ⟶ J a) * Module.finrank k (J a ⟶ J a) ≤
      Module.finrank k (J a ⟶ J a) := by
    conv_rhs => rw [hJ.finrank_hom (J a) (J a)]
    exact Finset.single_le_sum (f := fun b => Module.finrank k (J a ⟶ J b) *
      Module.finrank k (J b ⟶ J a)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have : Nontrivial (J a ⟶ J a) := ⟨⟨_, _, hJ.id_ne_zero a⟩⟩
  have hpos : 0 < Module.finrank k (J a ⟶ J a) := Module.finrank_pos
  exact le_antisymm (Nat.le_of_mul_le_mul_left (hle.trans (mul_one _).ge) hpos) hpos

theorem hasScalarEnd (a : ι) : HasScalarEnd_o k (J a) :=
  HasScalarEnd_o.of_finrank k (hJ.finrank_end a)

theorem hom_eq_zero {a b : ι} (h : a ≠ b) (f : J a ⟶ J b) : f = 0 := by
  have hle : ∑ c ∈ {a, b}, Module.finrank k (J a ⟶ J c) * Module.finrank k (J c ⟶ J b) ≤
      Module.finrank k (J a ⟶ J b) := by
    rw [hJ.finrank_hom (J a) (J b)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_pair h, hJ.finrank_end a, hJ.finrank_end b, one_mul, mul_one] at hle
  exact ((finrank_zero_iff_forall_zero (K := k)).1 (by omega)) f

theorem exists_iso {X : C} [HasScalarEnd_o k X] : ∃ a, Nonempty (X ≅ J a) := by
  have hX : (𝟙 X : X ⟶ X) ≠ 0 := fun h => one_ne_zero
    ((HasScalarEnd_o.bijective_smul_id (k := k) (X := X)).1
      (show (1 : k) • 𝟙 X = (0 : k) • 𝟙 X by rw [h, smul_zero, smul_zero]))
  obtain ⟨a, f, g, hfg⟩ : ∃ a, ∃ (f : X ⟶ J a) (g : J a ⟶ X), f ≫ g ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨z, hz⟩ := (hJ.composition_bijective X X).2 (𝟙 X)
    apply hX
    rw [← hz]
    suffices h : (DirectSum.toModule k ι (X ⟶ X) fun i =>
        TensorProduct.lift (Linear.comp X (J i) X :
          (X ⟶ J i) →ₗ[k] (J i ⟶ X) →ₗ[k] (X ⟶ X))) = 0 by rw [h]; rfl
    exact DirectSum.linearMap_ext k fun i => TensorProduct.ext' fun f g => by
      simpa using hcon i f g
  have := hJ.hasScalarEnd a
  set c := endScalar k (f ≫ g) with hc
  have hfg' : f ≫ g = c • 𝟙 X := (endScalar_smul_id (k := k) _).symm
  have hc0 : c ≠ 0 := fun h => hfg (by rw [hfg', h, zero_smul])
  have hgf' : g ≫ f = endScalar k (g ≫ f) • 𝟙 (J a) := (endScalar_smul_id (k := k) _).symm
  set d := endScalar k (g ≫ f)
  have hdc : d = c := by
    have h1 : (c - d) • f = 0 := by
      rw [sub_smul, sub_eq_zero]
      calc c • f = (f ≫ g) ≫ f := by rw [hfg', Linear.smul_comp, Category.id_comp]
        _ = d • f := by rw [Category.assoc, hgf', Linear.comp_smul, Category.comp_id]
    rcases smul_eq_zero.1 h1 with h | h
    · exact (sub_eq_zero.1 h).symm
    · exact absurd (by rw [h, Limits.zero_comp]) hfg
  exact ⟨a, ⟨{
    hom := f
    inv := c⁻¹ • g
    hom_inv_id := by rw [Linear.comp_smul, hfg', smul_smul, inv_mul_cancel₀ hc0, one_smul]
    inv_hom_id := by
      rw [Linear.smul_comp, hgf', hdc, smul_smul, inv_mul_cancel₀ hc0, one_smul] }⟩⟩

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C] [IsAdditiveSpherical k C] [Fintype ι] in
/-- Over a complete family, a morphism killed by all morphisms out of the members into its source
is zero. -/
theorem eq_zero_of_forall_comp_left {X Y : C} {f : X ⟶ Y}
    (h : ∀ (a : ι) (p : J a ⟶ X), p ≫ f = 0) : f = 0 := by
  obtain ⟨z, hz⟩ := (hJ.composition_bijective X X).2 (𝟙 X)
  have h0 : (Linear.rightComp k X f).comp (DirectSum.toModule k ι (X ⟶ X) fun i =>
      TensorProduct.lift (Linear.comp X (J i) X :
        (X ⟶ J i) →ₗ[k] (J i ⟶ X) →ₗ[k] (X ⟶ X))) = 0 :=
    DirectSum.linearMap_ext k fun i => TensorProduct.ext' fun u w => by
      simp [h i w]
  have h1 := LinearMap.congr_fun h0 z
  rw [LinearMap.comp_apply, hz] at h1
  simpa using h1

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C] [IsAdditiveSpherical k C] [Fintype ι] in
/-- Over a complete family, a morphism killed by all morphisms from its target into the members is
zero. -/
theorem eq_zero_of_forall_comp_right {X Y : C} {f : X ⟶ Y}
    (h : ∀ (a : ι) (q : Y ⟶ J a), f ≫ q = 0) : f = 0 := by
  obtain ⟨z, hz⟩ := (hJ.composition_bijective Y Y).2 (𝟙 Y)
  have h0 : (Linear.leftComp k Y f).comp (DirectSum.toModule k ι (Y ⟶ Y) fun i =>
      TensorProduct.lift (Linear.comp Y (J i) Y :
        (Y ⟶ J i) →ₗ[k] (J i ⟶ Y) →ₗ[k] (Y ⟶ Y))) = 0 :=
    DirectSum.linearMap_ext k fun i => TensorProduct.ext' fun u w => by
      simp [← Category.assoc, h i u]
  have h1 := LinearMap.congr_fun h0 z
  rw [LinearMap.comp_apply, hz] at h1
  simpa using h1

/-- A member of a complete family in an additive spherical category has non-zero dimension. -/
theorem catTrace_id_ne_zero (a : ι) : catTrace (𝟙 (J a)) ≠ 0 := by
  intro hdim
  have := hJ.hasScalarEnd a
  have : HasScalarEnd_o k (𝟙_ C) := ⟨IsAdditiveSpherical.unit_bijective⟩
  obtain ⟨b, ⟨e⟩⟩ := hJ.exists_iso (X := 𝟙_ C)
  have hη : (η_ (J a) (J a)ᘁ) ≠ 0 := fun h => by
    refine hJ.id_ne_zero a ((cancel_epi (λ_ (J a)).hom).1 ((cancel_mono (ρ_ (J a)).inv).1 ?_))
    have h2 := ExactPairing.evaluation_coevaluation (J a) (J a)ᘁ
    simp only [h, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp] at h2
    simpa using h2.symm
  refine hη (hJ.eq_zero_of_forall_comp_right fun c q => ?_)
  by_cases hc : b = c
  · subst hc
    set f := tensorRightHomEquiv (J a) (J a)ᘁ (J a)ᘁᘁ (𝟙_ C) (q ≫ e.inv) with hf
    set g := f ≫ (λ_ _).hom ≫ (PivotalCategory.pivotalIso (J a)).inv with hg
    have hw : q ≫ e.inv = (g ≫ (PivotalCategory.pivotalIso (J a)).hom) ▷ (J a)ᘁ ≫
        ε_ (J a)ᘁ (J a)ᘁᘁ := by
      rw [← (tensorRightHomEquiv (J a) (J a)ᘁ (J a)ᘁᘁ (𝟙_ C)).symm_apply_apply (q ≫ e.inv), ← hf,
        hg]
      simp [tensorRightHomEquiv]
      monoidal
    have htr : η_ (J a) (J a)ᘁ ≫ q ≫ e.inv = catTrace g := by rw [hw]; rfl
    have hg' : catTrace g = 0 := by
      rw [← endScalar_smul_id (k := k) g, catTrace_smul, hdim, smul_zero]
    exact (cancel_mono e.inv).1 (by rw [Category.assoc, htr, hg', Limits.zero_comp])
  · rw [← cancel_epi e.inv, Limits.comp_zero]
    exact hJ.hom_eq_zero hc _

/-- A finite complete family makes the trace pairing of an additive spherical category
non-degenerate. -/
theorem isNondegenerateSpherical : IsNondegenerateSpherical C := by
  intro X Y f hf
  refine hJ.eq_zero_of_forall_comp_left fun a p => hJ.eq_zero_of_forall_comp_right fun b q => ?_
  by_cases hab : a = b
  · subst hab
    have := hJ.hasScalarEnd a
    have h : catTrace ((p ≫ f) ≫ q) = 0 := by
      rw [catTrace_comp_comm, ← Category.assoc]; exact hf (q ≫ p)
    rw [← endScalar_smul_id (k := k) ((p ≫ f) ≫ q), catTrace_smul] at h
    rw [← endScalar_smul_id (k := k) ((p ≫ f) ≫ q),
      (smul_eq_zero.1 h).resolve_right (hJ.catTrace_id_ne_zero a), zero_smul]
  · exact hJ.hom_eq_zero hab _

/-- Two complete families of simple objects agree up to a bijection and isomorphisms. -/
theorem exists_equiv {ι' : Type*} [Fintype ι'] [DecidableEq ι'] {J' : ι' → C}
    (hJ' : IsCompleteSimpleFamily k J') : ∃ e : ι ≃ ι', ∀ a, Nonempty (J a ≅ J' (e a)) := by
  have h : ∀ a, ∃ b, Nonempty (J a ≅ J' b) := fun a =>
    have := hJ.hasScalarEnd a; hJ'.exists_iso
  choose e he using h
  refine ⟨Equiv.ofBijective e ⟨fun a a' haa => ?_, fun b => ?_⟩, he⟩
  · by_contra hne
    exact (hJ.not_iso a a' hne).false
      ((he a).some ≪≫ eqToIso (congrArg J' haa) ≪≫ (he a').some.symm)
  · have := hJ'.hasScalarEnd b
    obtain ⟨a, ⟨i⟩⟩ := hJ.exists_iso (X := J' b)
    refine ⟨a, by_contra fun hne => ?_⟩
    exact (hJ'.not_iso _ _ hne).false ((he a).some.symm ≪≫ i.symm)

end AdditiveSpherical

variable [IsFiniteSemisimpleSpherical k C]

theorem familyDimension_eq {ι' : Type*} [Fintype ι'] [DecidableEq ι'] {J' : ι' → C}
    (hJ' : IsCompleteSimpleFamily k J') :
    StateSum.familyDimension k J = StateSum.familyDimension k J' := by
  obtain ⟨e, he⟩ := hJ.exists_equiv hJ'
  refine Fintype.sum_equiv e _ _ fun a => ?_
  rw [qdim, qdim, catDim_congr (he a).some]

end IsCompleteSimpleFamily

end Canon
