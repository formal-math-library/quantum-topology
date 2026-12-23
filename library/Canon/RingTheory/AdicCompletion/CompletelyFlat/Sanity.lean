import Canon.RingTheory.AdicCompletion.CompletelyFlat
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.TensorProduct.Quotient

noncomputable section

open CategoryTheory Limits

universe w u

namespace CategoryTheory

/-- A morphism is zero if its conjugate by two isomorphisms `e.hom ≫ f ≫ e'.hom` is zero. -/
theorem eq_zero_of_iso_comp_iso {C : Type*} [Category C] [HasZeroMorphisms C] {X' X Y Y' : C}
    (e : X' ≅ X) (e' : Y ≅ Y') (f : X ⟶ Y) (h : e.hom ≫ f ≫ e'.hom = 0) : f = 0 := by
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc, zero_comp,
    comp_zero] using congrArg (fun g => e.inv ≫ g ≫ e'.inv) h

end CategoryTheory

namespace DerivedCategory

variable {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]

set_option backward.isDefEq.respectTransparency false in
/-- For `P` projective and `j ≠ 0`, every morphism in `D(A)` from `P` in degree `0` to `Y[j]`
(`Y` an `A`-module in degree `0`) is zero. -/
theorem single_hom_shift_eq_zero_of_projective (P Y : ModuleCat.{u} A) [Projective P] (j : ℤ)
    (hj : j ≠ 0) (φ : (singleFunctor (ModuleCat.{u} A) 0).obj P ⟶
      ((singleFunctor (ModuleCat.{u} A) 0).obj Y)⟦j⟧) : φ = 0 := by
  rcases lt_or_gt_of_ne hj with h | h
  · have := TStructure.t.isGE_shift ((singleFunctor (ModuleCat.{u} A) 0).obj Y) 0 j (-j)
      (by omega)
    exact TStructure.t.zero φ 0 (-j) (by omega)
  · rw [← cancel_mono (((singleFunctors (ModuleCat.{u} A)).shiftIso j (-j) 0 (by omega)).hom.app
      _), zero_comp]
    exact from_singleFunctor_obj_eq_zero_of_projective
      (L := (CochainComplex.singleFunctor (ModuleCat.{u} A) (-j)).obj Y) (i := 0) _ (-j)
      (by omega)

/-- For a nontrivial `A`-module `N` and every `n`, there is an injective `A`-module `E` (an
injective hull of `N`) and a nonzero morphism `A[n] → Hom_A(N, E)[n]` in `D(A)`. -/
theorem exists_single_self_hom_ne_zero (N : ModuleCat.{u} A) (hN : Nontrivial N) (n : ℤ) :
    ∃ (E : ModuleCat.{u} A) (_ : Injective E),
      ∃ φ : ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))⟦n⟧ ⟶
        ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A (N →ₗ[A] E)))⟦n⟧, φ ≠ 0 := by
  refine ⟨Injective.under N, inferInstance, ((singleFunctor _ 0).map
    (ModuleCat.ofHom (LinearMap.toSpanSingleton A _ (Injective.ι N).hom)))⟦n⟧', fun h => ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : N)
  have h1 : (singleFunctor (ModuleCat.{u} A) 0).map
      (ModuleCat.ofHom (LinearMap.toSpanSingleton A _ (Injective.ι N).hom)) = 0 :=
    (shiftFunctor _ n).map_injective (by rw [h, Functor.map_zero])
  have h2 : ModuleCat.ofHom (LinearMap.toSpanSingleton A _ (Injective.ι N).hom) = 0 :=
    (singleFunctor (ModuleCat.{u} A) 0).map_injective (by rw [h1, Functor.map_zero])
  have h3 := congrArg (fun f => f.hom (1 : A) x) h2
  simp only [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply_one, ModuleCat.hom_zero,
    LinearMap.zero_apply] at h3
  have hinj : Function.Injective (Injective.ι N) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  exact hx (hinj (h3.trans (map_zero (Injective.ι N).hom).symm))

omit [HasDerivedCategory.{w} (ModuleCat.{u} A)] in
/-- The `A`-module `A/I` is killed by `I`. -/
theorem quotient_smul_eq_zero (I : Ideal A) :
    ∀ c ∈ I, ∀ x : ModuleCat.of A (A ⧸ I), c • x = 0 := by
  intro c hc x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
  change c • (Submodule.Quotient.mk b : A ⧸ I) = 0
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact I.mul_mem_right b hc

omit [HasDerivedCategory.{w} (ModuleCat.{u} A)] in
/-- The `A`-module `A/I` is `I`-power torsion: every element is killed by `I` (take `k = 1`,
i.e. `I ^ 1`). -/
theorem quotient_isTorsion (I : Ideal A) :
    ∀ x : ModuleCat.of A (A ⧸ I), ∃ k : ℕ, ∀ c ∈ I ^ k, c • x = 0 :=
  fun x => ⟨1, fun c hc => quotient_smul_eq_zero I c (by simpa only [pow_one] using hc) x⟩

/-- Every projective `A`-module placed in degree `0` (for instance `A`) is `I`-completely flat
for every ideal `I`. This covers projective rather than arbitrary flat modules.
Catalogue: nt-def-i-completely-flat. -/
theorem isCompletelyFlat_single_of_projective (I : Ideal A) (P : ModuleCat.{u} A)
    [Projective P] : IsCompletelyFlat I ((singleFunctor (ModuleCat.{u} A) 0).obj P) :=
  fun _ _ i hi _ _ φ => single_hom_shift_eq_zero_of_projective P _ (-i) (by omega) φ

/-- Degenerate case `I = A`: only `0` is `A`-power torsion, so every `M ∈ D(A)` is
`A`-completely flat.
Catalogue: nt-def-i-completely-flat. -/
theorem isCompletelyFlat_top (M : DerivedCategory (ModuleCat.{u} A)) : IsCompletelyFlat ⊤ M := by
  intro N hN i _ E _ φ
  have hz : ∀ x : N, x = 0 := fun x => by
    obtain ⟨k, hk⟩ := hN x
    simpa only [one_smul] using hk 1 (by rw [Ideal.top_pow]; exact Submodule.mem_top)
  have : Subsingleton (N →ₗ[A] E) :=
    ⟨fun f g => LinearMap.ext fun x => by rw [hz x, map_zero, map_zero]⟩
  exact (Functor.map_isZero _ (Functor.map_isZero _
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of A (N →ₗ[A] E))))).eq_of_tgt _ _

/-- `A` placed in cohomological degree `1` is not `I`-completely flat for a proper ideal `I`:
`A[-1] ⊗^L_A A/I = (A/I)[-1]` has `H^1 ≠ 0`.
Catalogue: nt-def-i-completely-flat. -/
theorem not_isCompletelyFlat_shift_neg_one (I : Ideal A) (hI : I ≠ ⊤) :
    ¬ IsCompletelyFlat I
      (((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))⟦(-1 : ℤ)⟧) := by
  intro h
  obtain ⟨E, hE, φ, hφ⟩ :=
    exists_single_self_hom_ne_zero (ModuleCat.of A (A ⧸ I))
      (Ideal.Quotient.nontrivial_iff.mpr hI) (-1)
  exact hφ (h _ (quotient_isTorsion I) 1 one_ne_zero E hE φ)

/-- `A` is `I`-completely faithfully flat over itself, for every ideal `I`.
Catalogue: nt-def-i-completely-faithfully-flat. -/
theorem isCompletelyFaithfullyFlat_single_self (I : Ideal A) :
    IsCompletelyFaithfullyFlat I
      ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) := by
  refine ⟨isCompletelyFlat_single_of_projective I _, fun N _ hN h => ?_⟩
  obtain ⟨E, hE, φ, hφ⟩ := exists_single_self_hom_ne_zero N hN 0
  let e := ((shiftFunctorZero (DerivedCategory (ModuleCat.{u} A)) ℤ).app
    ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))).symm
  let Y := (singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A (N →ₗ[A] E))
  let e' := (shiftFunctorZero (DerivedCategory (ModuleCat.{u} A)) ℤ).app Y ≪≫
    ((shiftFunctorZero' (DerivedCategory (ModuleCat.{u} A)) (-0 : ℤ) neg_zero).app Y).symm
  exact hφ (eq_zero_of_iso_comp_iso e e' φ (h E hE (e.hom ≫ φ ≫ e'.hom)))

/-- A zero object of `D(A)` is not `I`-completely faithfully flat for a proper ideal `I`
(it is `I`-completely flat).
Catalogue: nt-def-i-completely-faithfully-flat. -/
theorem not_isCompletelyFaithfullyFlat_of_isZero (I : Ideal A) (hI : I ≠ ⊤)
    {M : DerivedCategory (ModuleCat.{u} A)} (hM : IsZero M) :
    ¬ IsCompletelyFaithfullyFlat I M := fun h =>
  h.2 (ModuleCat.of A (A ⧸ I)) (quotient_smul_eq_zero I) (Ideal.Quotient.nontrivial_iff.mpr hI)
    (fun _ _ _ => hM.eq_of_src _ _)

/-- `A` placed in cohomological degree `1` has `I`-complete Tor amplitude in `[1, 1]`.
Catalogue: nt-def-i-complete-tor-amplitude. -/
theorem hasCompleteTorAmplitudeIn_shift_neg_one (I : Ideal A) :
    HasCompleteTorAmplitudeIn I 1 1
      (((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))⟦(-1 : ℤ)⟧) := by
  intro N _ i hi E _ φ
  let e := ((shiftFunctorCompIsoId (DerivedCategory (ModuleCat.{u} A)) (-1 : ℤ) 1
    (by norm_num)).app ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))).symm
  let e' := ((shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} A)) (-i) 1 (-i + 1) rfl).app
    ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A (N →ₗ[A] E)))).symm
  have hψ := eq_zero_of_iso_comp_iso e e' _ (single_hom_shift_eq_zero_of_projective
    (ModuleCat.of A A) _ (-i + 1) (by omega) (e.hom ≫ φ⟦(1 : ℤ)⟧' ≫ e'.hom))
  exact (shiftFunctor _ (1 : ℤ)).map_injective (by rw [hψ, Functor.map_zero])

/-- `A` placed in cohomological degree `1` does not have `I`-complete Tor amplitude in `[0, 0]`
for a proper ideal `I`.
Catalogue: nt-def-i-complete-tor-amplitude. -/
theorem not_hasCompleteTorAmplitudeIn_zero_shift_neg_one (I : Ideal A) (hI : I ≠ ⊤) :
    ¬ HasCompleteTorAmplitudeIn I 0 0
      (((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))⟦(-1 : ℤ)⟧) := by
  intro h
  obtain ⟨E, hE, φ, hφ⟩ :=
    exists_single_self_hom_ne_zero (ModuleCat.of A (A ⧸ I))
      (Ideal.Quotient.nontrivial_iff.mpr hI) (-1)
  exact hφ (h _ (quotient_isTorsion I) 1 (Or.inr one_pos) E hE φ)

/-- `A` placed in cohomological degree `1` has finite `I`-complete Tor amplitude (`c = 1`).
Catalogue: nt-def-i-complete-tor-amplitude. -/
theorem hasFiniteCompleteTorAmplitude_shift_neg_one (I : Ideal A) :
    HasFiniteCompleteTorAmplitude I
      (((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))⟦(-1 : ℤ)⟧) :=
  ⟨1, fun N hN i hi => hasCompleteTorAmplitudeIn_shift_neg_one I N hN i (by push_cast at hi; omega)⟩

/-- Degenerate case `I = A`: only `0` is `A`-power torsion, so every `M ∈ D(A)` has `A`-complete
Tor amplitude in `[a, b]` for all `a b`, even when the interval is empty.
Catalogue: nt-def-i-complete-tor-amplitude. -/
theorem hasCompleteTorAmplitudeIn_top (a b : ℤ) (M : DerivedCategory (ModuleCat.{u} A)) :
    HasCompleteTorAmplitudeIn ⊤ a b M := by
  intro N hN i _ E _ φ
  have hz : ∀ x : N, x = 0 := fun x => by
    obtain ⟨k, hk⟩ := hN x
    simpa only [one_smul] using hk 1 (by rw [Ideal.top_pow]; exact Submodule.mem_top)
  have : Subsingleton (N →ₗ[A] E) :=
    ⟨fun f g => LinearMap.ext fun x => by rw [hz x, map_zero, map_zero]⟩
  exact (Functor.map_isZero _ (Functor.map_isZero _
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of A (N →ₗ[A] E))))).eq_of_tgt _ _

end DerivedCategory

namespace Algebra

variable {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- Degenerate case `I = A`: derived `A`-complete objects are zero, so a nonzero `A`-algebra is
never `A`-completely étale.
Catalogue: nt-def-i-completely-tale. -/
theorem not_isCompletelyEtale_top (R : Type u) [CommRing R] [Algebra A R] [Nontrivial R] :
    ¬ IsCompletelyEtale (⊤ : Ideal A) R := by
  intro h
  have hu : ∀ y : Submonoid.powers (1 : A), IsUnit ((Algebra.ofId A R) y) := by
    rintro ⟨y, n, rfl⟩; simp only [one_pow, map_one, isUnit_one]
  let g : Localization.Away (1 : A) →ₐ[A] R := IsLocalization.liftAlgHom hu
  have hg : (ModuleCat.ofHom g.toLinearMap :
      ModuleCat.of A (Localization.Away (1 : A)) ⟶ ModuleCat.of A R) ≠ 0 := by
    intro h0
    have := congrArg (fun f => f.hom 1) h0
    simp only [ConcreteCategory.hom_ofHom, AlgHom.toLinearMap_apply, map_one, ModuleCat.hom_zero,
      LinearMap.zero_apply, one_ne_zero] at this
  apply hg
  apply (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map_injective
  rw [Functor.map_zero]
  let e' := ((shiftFunctorZero (DerivedCategory (ModuleCat.{u} A)) ℤ).app
    ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A R))).symm
  exact eq_zero_of_iso_comp_iso (Iso.refl _) e' _ (h.isDerivedComplete 1 Submodule.mem_top 0
    (𝟙 _ ≫ (DerivedCategory.singleFunctor _ 0).map (ModuleCat.ofHom g.toLinearMap) ≫ e'.hom))

/-- `A` is `0`-completely étale over itself.
Catalogue: nt-def-i-completely-tale. -/
theorem isCompletelyEtale_bot_self : IsCompletelyEtale (⊥ : Ideal A) A where
  isDerivedComplete f hf n φ := by
    rw [Submodule.mem_bot] at hf
    subst hf
    have : Subsingleton (Localization.Away (0 : A)) :=
      IsLocalization.subsingleton (M := Submonoid.powers (0 : A)) ⟨1, pow_one 0⟩
    exact (Functor.map_isZero _ (ModuleCat.isZero_of_subsingleton
      (ModuleCat.of A (Localization.Away (0 : A))))).eq_of_src _ _
  tensor_quotient i hi _ _ φ :=
    DerivedCategory.single_hom_shift_eq_zero_of_projective _ _ (-i) (neg_ne_zero.2 hi) φ
  etale := by
    have hb : Function.Bijective
        (algebraMap (A ⧸ (⊥ : Ideal A)) (A ⧸ (⊥ : Ideal A).map (algebraMap A A))) := by
      constructor
      · intro x y hxy
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [Ideal.Quotient.algebraMap_quotient_map_quotient,
          Ideal.Quotient.algebraMap_quotient_map_quotient, Ideal.Quotient.eq, Ideal.map_bot] at hxy
        rw [Ideal.Quotient.eq]
        simpa only [Submodule.mem_bot, algebraMap_self, RingHom.id_apply] using hxy
      · intro y
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨Ideal.Quotient.mk _ b, Ideal.Quotient.algebraMap_quotient_map_quotient b⟩
    exact Algebra.Etale.of_equiv (AlgEquiv.ofBijective (Algebra.ofId _ _) hb)

/-- `A` is `I`-completely étale over itself for an ideal `I` of nilpotent elements: `A_f = 0`
for `f ∈ I`, `A` is projective, and `A/I → A/IA` is an isomorphism. -/
theorem isCompletelyEtale_self_of_isNilpotent (I : Ideal A) (hI : ∀ f ∈ I, IsNilpotent f) :
    IsCompletelyEtale I A where
  isDerivedComplete f hf n φ := by
    have : Subsingleton (Localization.Away f) :=
      IsLocalization.subsingleton (M := Submonoid.powers f) (hI f hf)
    exact (Functor.map_isZero _ (ModuleCat.isZero_of_subsingleton
      (ModuleCat.of A (Localization.Away f)))).eq_of_src _ _
  tensor_quotient i hi _ _ φ :=
    DerivedCategory.single_hom_shift_eq_zero_of_projective _ _ (-i) (neg_ne_zero.2 hi) φ
  etale := by
    have hb : Function.Bijective (algebraMap (A ⧸ I) (A ⧸ I.map (algebraMap A A))) := by
      constructor
      · intro x y hxy
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [Ideal.Quotient.algebraMap_quotient_map_quotient,
          Ideal.Quotient.algebraMap_quotient_map_quotient, Ideal.Quotient.eq] at hxy
        rw [Ideal.Quotient.eq]
        simpa only [algebraMap_self, Ideal.map_id, RingHom.id_apply] using hxy
      · intro y
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨Ideal.Quotient.mk _ b, Ideal.Quotient.algebraMap_quotient_map_quotient b⟩
    exact Algebra.Etale.of_equiv (AlgEquiv.ofBijective (Algebra.ofId _ _) hb)

/-- A projective étale `A`-algebra `R` is `I`-completely étale for an ideal `I` of nilpotent
elements: `A_f = 0` for `f ∈ I`, `R` is projective, and `R/IR = A/I ⊗_A R` is étale over `A/I`. -/
theorem isCompletelyEtale_of_isNilpotent (I : Ideal A) (hI : ∀ f ∈ I, IsNilpotent f)
    (R : Type u) [CommRing R] [Algebra A R] [Module.Projective A R] [Algebra.Etale A R] :
    IsCompletelyEtale I R where
  isDerivedComplete f hf n φ := by
    have : Subsingleton (Localization.Away f) :=
      IsLocalization.subsingleton (M := Submonoid.powers f) (hI f hf)
    exact (Functor.map_isZero _ (ModuleCat.isZero_of_subsingleton
      (ModuleCat.of A (Localization.Away f)))).eq_of_src _ _
  tensor_quotient i hi _ _ φ :=
    DerivedCategory.single_hom_shift_eq_zero_of_projective _ _ (-i) (neg_ne_zero.2 hi) φ
  etale := Algebra.Etale.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor R I).symm

end Algebra

namespace Algebra.IsCompletelyEtale

attribute [local instance] HasDerivedCategory.standard

/-- A degenerate `I`-completely étale algebra: `A = ℤ/4` over itself (the structure map is the
identity) with `I = (2)`. The ideal is nilpotent, so `A` is derived `(2)`-complete (`A_2 = 0`);
`A` is flat, so `A ⊗^L_A A/2 = 𝔽₂` sits in degree `0`; and `A/2 = 𝔽₂` is étale over itself.
This is the derived `(2)`-completion of the étale `A`-algebra `A` (Bhatt–Scholze, Prisms and
prismatic cohomology, §1). -/
theorem zmod4 : IsCompletelyEtale (Ideal.span {(2 : ZMod 4)}) (ZMod 4) :=
  isCompletelyEtale_self_of_isNilpotent _ fun f hf => by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hf
    have key : ∀ a : ZMod 4, (a * 2) ^ 2 = 0 := by decide
    exact ⟨2, key a⟩

/-- An `I`-completely étale algebra with `R ≠ A`: `R = ℤ/4 × ℤ/4` (as `Fin 2 → ℤ/4`) over
`A = ℤ/4` with `I = (2)`. The ideal is nilpotent, so `R` is derived `(2)`-complete; `R` is free
over `A`, so `R ⊗^L_A A/2 = 𝔽₂ × 𝔽₂` sits in degree `0`; and `R/2R = 𝔽₂ × 𝔽₂` is étale over
`𝔽₂`. It is the derived `(2)`-completion of the étale `A`-algebra `A × A` (Bhatt–Scholze,
Prisms and prismatic cohomology, §1). -/
theorem zmod4_fin_two : IsCompletelyEtale (Ideal.span {(2 : ZMod 4)}) (Fin 2 → ZMod 4) :=
  isCompletelyEtale_of_isNilpotent _ (fun f hf => by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hf
    have key : ∀ a : ZMod 4, (a * 2) ^ 2 = 0 := by decide
    exact ⟨2, key a⟩) _

end Algebra.IsCompletelyEtale
