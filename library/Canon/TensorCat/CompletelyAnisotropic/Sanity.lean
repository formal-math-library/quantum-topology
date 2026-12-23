import Canon.Lemmas.TensorCat.VecG.SingleBraiding
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.TensorCat.CompletelyAnisotropic
import Canon.TensorCat.Condensable.Sanity
import Canon.TensorCat.EtaleAlgebra.Sanity
import Canon.TensorCat.LagrangianAlgebra.Sanity

/-!
# Tests for completely anisotropic braided categories

* A category is completely anisotropic exactly when the unit of each connected étale algebra is
  an isomorphism, and then its only possible Lagrangian algebra has dimension `1`: a completely
  anisotropic category with a Lagrangian algebra has dimension `1`.
* Examples: finite-dimensional vector spaces; the semion category, a non-degenerate category
  with a non-trivial simple object; super vector spaces, which are degenerate.
* Non-examples: the toric code, whose boson gives a connected étale algebra of dimension `2`,
  and the Tannakian category of representations of the group with two elements, whose algebra
  of functions is connected étale without being Lagrangian.
-/

namespace TensorCat

namespace CompletelyAnisotropicSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj groupCohomology VecG

universe w v u

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- Property. A category is completely anisotropic exactly when the unit morphism of every
connected étale algebra is an isomorphism. -/
theorem isCompletelyAnisotropic_iff_isIso_one :
    IsCompletelyAnisotropic k C ↔
      ∀ (A : C) [MonObj A], IsCondensable k A → IsIso η[A] := by
  refine ⟨fun h A _ hA => ?_, fun h A _ hA => ?_⟩
  · obtain ⟨e, he⟩ := h A hA
    have h1 : η[A] ≫ e.hom = 𝟙 _ := IsMonHom.one_hom e.hom
    have h2 : η[A] = e.inv := by
      rw [← Category.comp_id η[A], ← e.hom_inv_id, ← Category.assoc, h1, Category.id_comp]
    rw [h2]
    infer_instance
  · have := h A hA
    refine ⟨(asIso η[A]).symm, ⟨by simp, ?_⟩⟩
    have key : (η[A] ⊗ₘ η[A]) ≫ μ[A] = (λ_ (𝟙_ C)).hom ≫ η[A] := by
      rw [tensorHom_def', Category.assoc, MonObj.one_mul, leftUnitor_naturality]
    rw [Iso.symm_hom, asIso_inv, ← cancel_epi (η[A] ⊗ₘ η[A]), ← Category.assoc, key,
      Category.assoc, IsIso.hom_inv_id, tensorHom_comp_tensorHom_assoc, IsIso.hom_inv_id,
      id_tensorHom_id, Category.id_comp, Category.comp_id]
    rfl

/-- Property. In a completely anisotropic category every connected étale algebra has the
dimension of the unit object, so a Lagrangian algebra forces dimension `1`. -/
theorem FPdimCat_eq_one_of_isLagrangianAlgebra [IsAlgClosed k] [IsFusion k C]
    (h : IsCompletelyAnisotropic k C) {A : C} [MonObj A] (hA : IsLagrangianAlgebra k A) :
    FPdimCat k C = 1 := by
  obtain ⟨e, -⟩ := h A hA.1
  rw [← hA.2, FrobeniusPerron.FPdim_eq_of_iso e, FrobeniusPerron.FPdim_unit k, one_pow]

end General

section Criterion

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Lemma for the examples.  A connected separable algebra that is the sum of the unit object
and of summands whose pairwise products all vanish is the unit object. -/
theorem isIso_one_of_mul_eq_zero {A : C} [MonObj A] (hsep : IsSeparableAlgebra A)
    (hconn : Module.finrank k (𝟙_ C ⟶ A) = 1) (ε : A ⟶ 𝟙_ C) (hε : η[A] ≫ ε = 𝟙 _)
    {ι : Type} [Fintype ι] {S : ι → C} (p : ∀ i, A ⟶ S i) (f : ∀ i, S i ⟶ A)
    (hid : ε ≫ η[A] + ∑ i, p i ≫ f i = 𝟙 A) (hfε : ∀ i, f i ≫ ε = 0)
    (hmul : ∀ i j, (f i ⊗ₘ f j) ≫ μ[A] = 0) : IsIso η[A] := by
  obtain ⟨σ, hσ, hl, hr⟩ := hsep
  have hone : 𝟙 (𝟙_ C) ≠ 0 := fun h0 => by
    have : Subsingleton (𝟙_ C ⟶ A) := ⟨fun a b => by
      rw [← Category.id_comp a, h0, ← Category.id_comp b, h0, zero_comp, zero_comp]⟩
    rw [Module.finrank_zero_of_subsingleton] at hconn
    exact zero_ne_one hconn
  have hηne : η[A] ≠ 0 := fun h0 => hone (by rw [← hε, h0, zero_comp])
  -- the summands pair to zero with all of `A`
  have h1 : ∀ i, f i ▷ A ≫ μ[A] ≫ ε = 0 := fun i => by
    have hu : A ◁ η[A] ≫ μ[A] = (ρ_ A).hom := MonObj.mul_one A
    have key : A ◁ (ε ≫ η[A] + ∑ j, p j ≫ f j) = 𝟙 (A ⊗ A) := by
      rw [hid, MonoidalCategory.whiskerLeft_id]
    rw [← Category.id_comp (μ[A] ≫ ε), ← key]
    simp only [MonoidalPreadditive.whiskerLeft_add, whiskerLeft_sum, Preadditive.add_comp,
      Preadditive.comp_add, Preadditive.sum_comp, Preadditive.comp_sum,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% hu, ← whisker_exchange_assoc, rightUnitor_naturality_assoc, hfε, comp_zero,
      comp_zero, zero_add]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← whisker_exchange_assoc, ← tensorHom_def_assoc, reassoc_of% hmul i j, zero_comp,
      comp_zero]
  -- the two actions on the separability element
  have hleft : ∀ i, f i ≫ σ ≫ ε ▷ A ≫ (λ_ A).hom = 0 := fun i => by
    have e1 : f i = (ρ_ (S i)).inv ≫ f i ▷ 𝟙_ C ≫ A ◁ η[A] ≫ μ[A] := by
      rw [MonObj.mul_one, rightUnitor_naturality, Iso.inv_hom_id_assoc]
    rw [e1]
    simp only [Category.assoc]
    rw [← reassoc_of% hl, ← MonoidalCategory.whiskerLeft_comp_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      Category.assoc, h1, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero, comp_zero,
      comp_zero]
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' η[A] hηne).1 hconn
    (η[A] ≫ σ ≫ ε ▷ A ≫ (λ_ A).hom)
  have hright : ∀ i, f i ≫ σ ≫ ε ▷ A ≫ (λ_ A).hom = c • f i := fun i => by
    have e1 : f i = (λ_ (S i)).inv ≫ 𝟙_ C ◁ f i ≫ η[A] ▷ A ≫ μ[A] := by
      rw [MonObj.one_mul, leftUnitor_naturality, Iso.inv_hom_id_assoc]
    conv_lhs => rw [e1]
    simp only [Category.assoc]
    have htail : (α_ A A A).hom ≫ A ◁ μ[A] ≫ ε ▷ A ≫ (λ_ A).hom =
        ε ▷ A ▷ A ≫ (λ_ A).hom ▷ A ≫ μ[A] := by
      rw [whisker_exchange_assoc, leftUnitor_naturality, ← associator_naturality_left_assoc]
      monoidal
    rw [← reassoc_of% hr, htail, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc]
    simp only [Category.assoc]
    rw [← hc, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      Linear.comp_smul, MonObj.one_mul, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  have hc0 : c ≠ 0 := fun h0 => by
    rw [h0, zero_smul] at hc
    have e1 : η[A] ≫ σ ≫ ε ▷ A = 0 := by
      rw [← cancel_mono (λ_ A).hom, zero_comp]
      simpa only [Category.assoc] using hc.symm
    have key : (ε ≫ η[A] + ∑ j, p j ≫ f j) ▷ A = 𝟙 (A ⊗ A) := by
      rw [hid, MonoidalCategory.id_whiskerRight]
    apply hone
    rw [← hε, ← Category.id_comp ε, ← hσ, Category.assoc, ← Category.id_comp (μ[A] ≫ ε), ← key]
    simp only [MonoidalPreadditive.add_whiskerRight, sum_whiskerRight, Preadditive.add_comp,
      Preadditive.comp_add, Preadditive.sum_comp, Preadditive.comp_sum, comp_whiskerRight,
      Category.assoc]
    rw [reassoc_of% e1, zero_comp, zero_add]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [h1, comp_zero, comp_zero, comp_zero]
  have hf : ∀ i, f i = 0 := fun i => by
    have := (hright i).symm.trans (hleft i)
    rwa [smul_eq_zero_iff_right hc0] at this
  refine ⟨ε, hε, ?_⟩
  rw [← hid]
  simp [hf]

end Criterion

section Lines

variable {k : Type} [Field k] [CharZero k] {G : Type} [CommGroup G] [Finite G]
  (ζ : mulAbelianCocycles₃ G kˣ)

/-- Lemma for the examples.  A braided category of graded vector spaces is completely
anisotropic when the multiplication of every connected étale algebra vanishes on pairs of
non-unit lines. -/
theorem isCompletelyAnisotropic_vecG
    (hmul : ∀ (A : VecG k (mulAbelianCocycles₃.toCocycle ζ)) [MonObj A], IsCondensable k A →
      ∀ a b : G, a ≠ 1 → b ≠ 1 →
        ∀ (u : single k (mulAbelianCocycles₃.toCocycle ζ) a ⟶ A)
          (v : single k (mulAbelianCocycles₃.toCocycle ζ) b ⟶ A), (u ⊗ₘ v) ≫ μ[A] = 0) :
    IsCompletelyAnisotropic k (VecG k (mulAbelianCocycles₃.toCocycle ζ)) := by
  rw [isCompletelyAnisotropic_iff_isIso_one]
  intro A _ hA
  have hfus : IsFusion k (VecG k (mulAbelianCocycles₃.toCocycle ζ)) := VecG.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := k)
    (C := VecG k (mulAbelianCocycles₃.toCocycle ζ))
  have := IsMultitensor.monoidalLinear (k := k) (C := VecG k (mulAbelianCocycles₃.toCocycle ζ))
  have hη : η[A] ≠ 0 := CondensableSanity.one_ne_zero_of_isCondensable hA
  have hi : ∃ i, η[A] ≫ proj A i ≠ 0 := by
    by_contra! h
    apply hη
    rw [← Category.comp_id η[A], ← proj_incl_total A, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [← Category.assoc, h i, zero_comp]
  obtain ⟨i, hi⟩ := hi
  have hd : A.deg i = 1 := by
    by_contra hne
    exact hi (single_hom_eq_zero (g := 1) (Ne.symm hne) _)
  let ε₀ : A ⟶ 𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)) :=
    proj A i ≫ eqToHom (congrArg (single k (mulAbelianCocycles₃.toCocycle ζ)) hd)
  obtain ⟨r, hr⟩ := (VecG.unit_end (k := k) (ω := mulAbelianCocycles₃.toCocycle ζ)).2
    (η[A] ≫ ε₀)
  rw [Algebra.algebraMap_eq_smul_one] at hr
  have hr0 : r ≠ 0 := fun h0 => hi (by
    rw [h0, zero_smul] at hr
    rw [← cancel_mono (eqToHom (congrArg (single k (mulAbelianCocycles₃.toCocycle ζ)) hd)),
      zero_comp, Category.assoc]
    exact hr.symm)
  let ε : A ⟶ 𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)) := r⁻¹ • ε₀
  have hε : η[A] ≫ ε = 𝟙 _ := by
    rw [Linear.comp_smul, ← hr, smul_smul, inv_mul_cancel₀ hr0, one_smul]
    rfl
  refine isIso_one_of_mul_eq_zero hA.2.1 hA.2.2 ε hε (fun j => proj A j)
    (fun j => incl A j ≫ (𝟙 A - ε ≫ η[A])) ?_ ?_ ?_
  · simp only [← Category.assoc, ← Preadditive.sum_comp, proj_incl_total, Category.id_comp,
      add_sub_cancel]
  · intro j
    rw [Category.assoc, Preadditive.sub_comp, Category.id_comp, Category.assoc, hε,
      Category.comp_id, sub_self, comp_zero]
  · intro j l
    have hzero : ∀ a : G, a = 1 → ∀ u : single k (mulAbelianCocycles₃.toCocycle ζ) a ⟶ A,
        u ≫ (𝟙 A - ε ≫ η[A]) = 0 := by
      rintro a rfl u
      obtain ⟨c, hc⟩ := CondensableSanity.exists_smul_one_eq_of_isCondensable hA
        (C := VecG k (mulAbelianCocycles₃.toCocycle ζ)) u
      rw [← hc]
      change (c • η[A]) ≫ (𝟙 A - ε ≫ η[A]) = 0
      rw [Linear.smul_comp, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hε,
        Category.id_comp, sub_self, smul_zero]
    by_cases hj : A.deg j = 1
    · rw [hzero _ hj (incl A j)]
      simp [MonoidalPreadditive.zero_tensor]
    · by_cases hl : A.deg l = 1
      · rw [hzero _ hl (incl A l)]
        simp [MonoidalPreadditive.tensor_zero]
      · exact hmul A hA _ _ hj hl _ _

end Lines

section Examples

/-- Example. The semion category is completely anisotropic. -/
theorem isCompletelyAnisotropic_semion :
    IsCompletelyAnisotropic ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) := by
  refine isCompletelyAnisotropic_vecG semion fun A _ hA a b ha hb u v => ?_
  obtain rfl : a = genTwo := (eq_one_or_eq_genTwo a).resolve_left ha
  obtain rfl : b = genTwo := (eq_one_or_eq_genTwo b).resolve_left hb
  have := hA.1
  have key : ∀ p q : single ℂ (mulAbelianCocycles₃.toCocycle semion) genTwo ⟶ A,
      (p ⊗ₘ q) ≫ μ[A] = Complex.I • ((q ⊗ₘ p) ≫ μ[A]) := fun p q => by
    conv_lhs => rw [← IsCommMonObj.mul_comm A, BraidedCategory.braiding_naturality_assoc,
      braiding_hom_single_self, Linear.smul_comp, Category.id_comp, semion_braid,
      if_pos ⟨rfl, rfl⟩]
    rfl
  have h1 := key u v
  rw [key v u, smul_smul, Complex.I_mul_I, neg_one_smul] at h1
  have h2 : (2 : ℂ) • ((u ⊗ₘ v) ≫ μ[A]) = 0 := by
    rw [two_smul]
    nth_rw 2 [h1]
    exact add_neg_cancel _
  exact (smul_eq_zero_iff_right two_ne_zero).1 h2

/-- Value. The semion category has two classes of simple objects, so the example is not the
category of vector spaces. -/
theorem rank_semion : rank (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) = 2 := by
  rw [VecG.rank_eq, Nat.card_eq_fintype_card]
  rfl

/-- Example. Finite-dimensional vector spaces, graded by the trivial group, are completely
anisotropic. -/
theorem isCompletelyAnisotropic_vec :
    IsCompletelyAnisotropic ℂ
      (VecG ℂ (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ Unit ℂˣ))) :=
  isCompletelyAnisotropic_vecG _ fun _ _ _ a _ ha _ _ _ => absurd (Subsingleton.elim a 1) ha

/-- Example. Super vector spaces are completely anisotropic, although degenerate. -/
theorem isCompletelyAnisotropic_fermion :
    IsCompletelyAnisotropic ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle fermion)) := by
  refine isCompletelyAnisotropic_vecG fermion fun A _ hA a b ha hb u v => ?_
  obtain rfl : a = genTwo := (eq_one_or_eq_genTwo a).resolve_left ha
  obtain rfl : b = genTwo := (eq_one_or_eq_genTwo b).resolve_left hb
  have : IsFusion ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle fermion)) := VecG.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ)
    (C := VecG ℂ (mulAbelianCocycles₃.toCocycle fermion))
  have := IsMultitensor.monoidalLinear (k := ℂ)
    (C := VecG ℂ (mulAbelianCocycles₃.toCocycle fermion))
  have := hA.1
  obtain ⟨e₀⟩ := nonempty_single_tensor_single_iso (k := ℂ)
    (ω := mulAbelianCocycles₃.toCocycle fermion) genTwo genTwo
  rw [genTwo_mul_genTwo] at e₀
  let e : single ℂ (mulAbelianCocycles₃.toCocycle fermion) genTwo ⊗
    single ℂ (mulAbelianCocycles₃.toCocycle fermion) genTwo ≅
      𝟙_ (VecG ℂ (mulAbelianCocycles₃.toCocycle fermion)) := e₀
  have huu : (u ⊗ₘ u) ≫ μ[A] = 0 := by
    have h1 : (u ⊗ₘ u) ≫ μ[A] = (-1 : ℂ) • ((u ⊗ₘ u) ≫ μ[A]) := by
      conv_lhs => rw [← IsCommMonObj.mul_comm A, BraidedCategory.braiding_naturality_assoc,
        braiding_hom_single_self, Linear.smul_comp, Category.id_comp, fermion_braid,
        if_pos ⟨rfl, rfl⟩]
      simp
    rw [neg_one_smul, eq_neg_iff_add_eq_zero, ← two_smul ℂ] at h1
    exact (smul_eq_zero_iff_right two_ne_zero).1 h1
  obtain ⟨c, hc⟩ := CondensableSanity.exists_smul_one_eq_of_isCondensable hA
    (C := VecG ℂ (mulAbelianCocycles₃.toCocycle fermion)) (e.inv ≫ (u ⊗ₘ v) ≫ μ[A])
  have huv : (u ⊗ₘ v) ≫ μ[A] = c • (e.hom ≫ η[A]) := by
    rw [← Linear.comp_smul, hc, Iso.hom_inv_id_assoc]
  have key : (α_ _ _ _).hom ≫ (u ⊗ₘ ((u ⊗ₘ v) ≫ μ[A])) ≫ μ[A] = 0 := by
    calc (α_ _ _ _).hom ≫ (u ⊗ₘ ((u ⊗ₘ v) ≫ μ[A])) ≫ μ[A]
        = ((u ⊗ₘ u) ⊗ₘ v) ≫ (α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A] := by
          rw [associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
            Category.comp_id]
      _ = (((u ⊗ₘ u) ≫ μ[A]) ⊗ₘ v) ≫ μ[A] := by
          rw [← MonObj.mul_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
            Category.comp_id]
      _ = 0 := by rw [huu, MonoidalPreadditive.zero_tensor, zero_comp]
  rw [huv, ← Linear.comp_smul, ← Category.id_comp u, ← tensorHom_comp_tensorHom_assoc,
    id_tensorHom, MonoidalCategory.tensorHom_def, Category.assoc, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, MonObj.mul_one, Linear.comp_smul, rightUnitor_naturality] at key
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [huv, zero_smul]
  · rw [Linear.comp_smul, Linear.comp_smul, smul_eq_zero_iff_right hc0,
      Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_left_eq_zero,
      Preadditive.IsIso.comp_left_eq_zero] at key
    rw [key]
    simp [MonoidalPreadditive.zero_tensor]

/-- Non-example. The category of representations of the group with two elements, that is of
`ℤ/2`-graded vector spaces with trivial associator and braiding, is not completely anisotropic:
no completely anisotropic category contains a Tannakian one. -/
theorem not_isCompletelyAnisotropic_tannakian :
    ¬ IsCompletelyAnisotropic ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) := by
  intro h
  let ω := mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)
  have : IsFusion ℂ (VecG ℂ ω) := VecG.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := VecG ℂ ω)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := VecG ℂ ω)
  have := IsLocallyFinite.hasFiniteBiproducts ℂ (VecG ℂ ω)
  obtain ⟨e⟩ := nonempty_single_tensor_single_iso (k := ℂ) (ω := ω) genTwo genTwo
  rw [genTwo_mul_genTwo] at e
  have hne : 𝟙 (𝟙_ (VecG ℂ ω)) ≠ 0 := fun h0 => one_ne_zero ((VecG.unit_end (k := ℂ) (ω := ω)).1
    (a₁ := (1 : ℂ)) (a₂ := 0) (by rw [map_one, map_zero]; exact h0))
  obtain ⟨A, _, _, hA, b, i, hb, -⟩ := exists_isCondensable_of_boson ℂ two_ne_zero
    (single ℂ ω genTwo) e (by rw [braiding_hom_single_self]; exact one_smul _ _)
    (fun f => by
      obtain ⟨c, hc⟩ := (VecG.unit_end (k := ℂ) (ω := ω)).2 f
      exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩)
    hne (fun f => single_hom_eq_zero (g := 1) (h := genTwo) one_ne_genTwo f)
  obtain ⟨hb⟩ := hb
  obtain ⟨e', -⟩ := h A hA
  have h2 := FrobeniusPerron.FPdim_eq_of_iso e'
  rw [FrobeniusPerron.FPdim_eq_of_iso i, QuantumSl2.FPdim_pt_of_isBilimit ℂ b hb,
    FrobeniusPerron.FPdim_unit ℂ, VecG.FPdim_single] at h2
  norm_num at h2

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

attribute [local instance] LagrangianAlgebraSanity.toric_isFusion

/-- Non-example. The toric code is not completely anisotropic: it has a connected étale algebra
of dimension `2`. -/
theorem not_isCompletelyAnisotropic_toric :
    ¬ IsCompletelyAnisotropic k (VecG k (mulAbelianCocycles₃.toCocycle (toricCocycle k))) := by
  intro h
  obtain ⟨A, _, hA, -⟩ := LagrangianAlgebraSanity.exists_isLagrangianAlgebra_toric (k := k)
  have h1 := FPdimCat_eq_one_of_isLagrangianAlgebra h hA
  rw [LagrangianAlgebraSanity.toric_values.2] at h1
  norm_num at h1

end Examples

section Link

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C]

/-- Link. Connected étale algebras are the étale algebras with a line of morphisms from the unit
object, so a category is completely anisotropic exactly when the unit of each of them is an
isomorphism. -/
theorem isCompletelyAnisotropic_iff_isEtaleAlgebra [Preadditive C] [Linear k C] :
    IsCompletelyAnisotropic k C ↔ ∀ (A : C) [MonObj A], IsEtaleAlgebra A →
      Module.finrank k (𝟙_ C ⟶ A) = 1 → IsIso η[A] := by
  rw [isCompletelyAnisotropic_iff_isIso_one]
  exact forall₂_congr fun A _ =>
    ⟨fun h he hf => h ((EtaleAlgebraSanity.isCondensable_iff_isEtaleAlgebra_and_finrank k A).2
      ⟨he, hf⟩), fun h hA => h ⟨hA.1, hA.2.1⟩ hA.2.2⟩

/-- Link. On a fusion category the notion is `BraidedCategory.IsCompletelyAnisotropic`. -/
theorem isCompletelyAnisotropic_iff_braidedCategory [Abelian C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
    (h : IsFusionCategory k C) :
    CategoryTheory.BraidedCategory.IsCompletelyAnisotropic C k ↔ IsCompletelyAnisotropic k C := by
  rw [isCompletelyAnisotropic_iff_isEtaleAlgebra]
  exact ⟨fun H A _ he => H.2 A ((EtaleAlgebraSanity.isEtaleAlgebra_iff_isEtale A).1 he),
    fun H => ⟨h, fun A _ he => H A ((EtaleAlgebraSanity.isEtaleAlgebra_iff_isEtale A).2 he)⟩⟩

end Link

end CompletelyAnisotropicSanity

end TensorCat
