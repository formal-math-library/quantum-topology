import Canon.RepresentationTheory.Soergel.HodgeTheory.Grading
import Canon.RepresentationTheory.Soergel.Classical.Basic

universe u v

open CategoryTheory Limits TensorProduct MvPolynomial

namespace GradingSanity

section Shift

variable {k : Type*} {R : Type u} [CommRing k] [Ring R] [Algebra k R] {𝒜 : ℤ → Submodule k R}
  [GradedAlgebra 𝒜]

/-- An element of degree `0` of `M` has degree `-1` in `M(1)` (the source's `1 ⊗ 1 ∈ B_s(1)`).
Catalogue: rt-not-grading-shift-notation. -/
theorem mem_shift_one_of_mem_zero (M : GradedBimodule.{u, v} 𝒜) {m : M.bimod}
    (hm : m ∈ M.grading 0) : m ∈ (M⟦(1 : ℤ)⟧).grading (-1) := by
  change m ∈ M.grading (-1 + 1)
  rwa [neg_add_cancel]

/-- `M(0)` has the same pieces as `M`.
Catalogue: rt-not-grading-shift-notation. -/
theorem shift_zero_grading (M : GradedBimodule.{u, v} 𝒜) (i : ℤ) :
    (M⟦(0 : ℤ)⟧).grading i = M.grading i := by
  change M.grading (i + 0) = M.grading i
  rw [add_zero]

/-- A bimodule map `g : M → N` has degree `i` (`g(Mⱼ) ⊆ N_{j+i}`) exactly when it is a degree-zero
morphism `M ⟶ N(i)`.
Catalogue: rt-not-grading-shift-degree-0-hom-spaces-hom-0. -/
theorem exists_hom_shift_iff (M N : GradedBimodule.{u, v} 𝒜) (i : ℤ)
    (g : M.bimod →ₗ[R ⊗[k] Rᵐᵒᵖ] N.bimod) :
    (∃ f : M ⟶ N⟦i⟧, f.hom.hom = g) ↔ ∀ j m, m ∈ M.grading j → g m ∈ N.grading (j + i) :=
  ⟨fun ⟨f, hf⟩ _ _ hm => hf ▸ f.map_mem hm,
    fun hg => ⟨⟨ModuleCat.ofHom g, fun {j m} hm => hg j m hm⟩, rfl⟩⟩

/-- `Hom⁰(M, N)`: the bimodule maps of degree zero (`g(Mⱼ) ⊆ Nⱼ`) are exactly the morphisms
`M ⟶ N`.
Catalogue: rt-not-grading-shift-degree-0-hom-spaces-hom-0. -/
theorem exists_hom_iff (M N : GradedBimodule.{u, v} 𝒜)
    (g : M.bimod →ₗ[R ⊗[k] Rᵐᵒᵖ] N.bimod) :
    (∃ f : M ⟶ N, f.hom.hom = g) ↔ ∀ j m, m ∈ M.grading j → g m ∈ N.grading j :=
  ⟨fun ⟨f, hf⟩ _ _ hm => hf ▸ f.map_mem hm,
    fun hg => ⟨⟨ModuleCat.ofHom g, fun {j m} hm => hg j m hm⟩, rfl⟩⟩

/-- A left-module map `g : M → N` has degree `i` (`g(Mⱼ) ⊆ N_{j+i}`) exactly when it is a
degree-zero morphism `M ⟶ N(i)` of graded left modules (Fiebig §2.5).
Catalogue: rt-not-grading-shift-degree-0-hom-spaces-hom-0. -/
theorem leftModule_exists_hom_shift_iff (M N : GradedLeftModule.{u, v} 𝒜) (i : ℤ)
    (g : M.mod →ₗ[R] N.mod) :
    (∃ f : M ⟶ N⟦i⟧, f.hom.hom = g) ↔ ∀ j m, m ∈ M.grading j → g m ∈ N.grading (j + i) :=
  ⟨fun ⟨f, hf⟩ _ _ hm => hf ▸ f.map_mem hm,
    fun hg => ⟨⟨ModuleCat.ofHom g, fun {j m} hm => hg j m hm⟩, rfl⟩⟩

/-- An element of degree `0` of a graded left module `M` has degree `-1` in `M(1)`.
Catalogue: rt-not-grading-shift-degree-0-hom-spaces-hom-0. -/
theorem leftModule_mem_shift_one_of_mem_zero (M : GradedLeftModule.{u, v} 𝒜) {m : M.mod}
    (hm : m ∈ M.grading 0) : m ∈ (M⟦(1 : ℤ)⟧).grading (-1) := by
  change m ∈ M.grading (-1 + 1)
  rwa [neg_add_cancel]

end Shift

section Doubled

/-- The weight `x, y, z ↦ 2`. -/
abbrev wt : Fin 3 → ℤ := fun _ => 2

/-- The doubled grading of `ℚ[x, y, z]`. -/
abbrev 𝒟 : ℤ → Submodule ℚ (MvPolynomial (Fin 3) ℚ) := weightedHomogeneousSubmodule ℚ wt

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- `x` has degree `2` in `R` with the doubled grading.
Catalogue: rt-not-degree-shift-graded-module. -/
theorem X_mem_regular_two :
    (X 0 : MvPolynomial (Fin 3) ℚ) ∈ (GradedBimodule.regular 𝒟).grading 2 :=
  (mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_X ℚ wt 0)

/-- `x` has degree `1` in `R(1)` (the source's example).
Catalogue: rt-not-degree-shift-graded-module. -/
theorem X_mem_regular_shift_one :
    (X 0 : MvPolynomial (Fin 3) ℚ) ∈ ((GradedBimodule.regular 𝒟)⟦(1 : ℤ)⟧).grading 1 :=
  (mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_X ℚ wt 0)

/-- `1` does not have degree `1` in `R(1)`: it has degree `-1` there (the shift lowers degrees).
Catalogue: rt-not-grading-shift-notation. -/
theorem one_not_mem_regular_shift_one :
    (1 : MvPolynomial (Fin 3) ℚ) ∉ ((GradedBimodule.regular 𝒟)⟦(1 : ℤ)⟧).grading 1 := by
  intro h
  have h2 : IsWeightedHomogeneous wt (1 : MvPolynomial (Fin 3) ℚ) (1 + 1) :=
    (mem_weightedHomogeneousSubmodule _ _ _ _).1 h
  have := IsWeightedHomogeneous.inj_right one_ne_zero (isWeightedHomogeneous_one ℚ wt) h2
  norm_num at this

/-- The doubled grading has no odd degrees: `x` is not of degree `1` in `R`.
Catalogue: rt-not-degree-shift-graded-module. -/
theorem X_not_mem_regular_one :
    (X 0 : MvPolynomial (Fin 3) ℚ) ∉ (GradedBimodule.regular 𝒟).grading 1 := by
  intro h
  have h1 : IsWeightedHomogeneous wt (X 0 : MvPolynomial (Fin 3) ℚ) 1 :=
    (mem_weightedHomogeneousSubmodule _ _ _ _).1 h
  have := IsWeightedHomogeneous.inj_right (X_ne_zero 0) (isWeightedHomogeneous_X ℚ wt 0) h1
  norm_num at this

end Doubled

section LaurentSum

variable {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C] [HasShift C ℤ]

/-- `0 · X` is a zero object.
Catalogue: rt-not-scalar-action-p-m-n-v-v-1-graded-bimodules. -/
theorem isZero_laurentSum_zero (X : C) : IsZero (laurentSum 0 X) := by
  rw [IsZero.iff_id_eq_zero]
  exact biproduct.hom_ext _ _ fun a => absurd a.1.2 (Finset.notMem_empty _)

/-- If every exponent of `p` is `n` and the coefficients sum to `N`, then `p · X` is `N` copies of
`X⟦n⟧`.
Catalogue: rt-not-scalar-action-p-m-n-v-v-1-graded-bimodules. -/
theorem laurentSum_iso_of_support (p : LaurentPolynomial ℕ) (n : ℤ)
    (hp : ∀ i ∈ p.coeff.support, i = n) (N : ℕ) (hN : ∑ i ∈ p.coeff.support, p.coeff i = N)
    (X : C) : Nonempty (laurentSum p X ≅ ⨁ fun _ : Fin N => X⟦n⟧) := by
  have hc : Fintype.card (Σ i : p.coeff.support, Fin (p.coeff i)) = N := by
    rw [Fintype.card_sigma]
    simpa [Finset.sum_attach] using hN
  let e : Fin N ≃ Σ i : p.coeff.support, Fin (p.coeff i) := (Fintype.equivFinOfCardEq hc).symm
  let f : (Σ i : p.coeff.support, Fin (p.coeff i)) → C := fun a => X⟦(a.1 : ℤ)⟧
  exact ⟨biproduct.uniqueUpToIso (f ∘ e)
      ((Bicone.whiskerIsBilimitIff (biproduct.bicone f) e).symm (biproduct.isBilimit f)) ≪≫
    biproduct.mapIso fun j => eqToIso (congrArg (fun m : ℤ => X⟦m⟧) (hp _ (e j).1.2))⟩

/-- `vⁿ · X ≅ X⟦n⟧`; in particular `v · M ≅ M(1)`.
Catalogue: rt-not-scalar-action-p-m-n-v-v-1-graded-bimodules. -/
theorem laurentSum_T (n : ℤ) (X : C) :
    Nonempty (laurentSum (LaurentPolynomial.T n) X ≅ X⟦n⟧) := by
  have hT : (LaurentPolynomial.T n : LaurentPolynomial ℕ).coeff = Finsupp.single n 1 := rfl
  obtain ⟨e⟩ := laurentSum_iso_of_support (LaurentPolynomial.T n) n
    (fun i hi => by rw [hT] at hi; simpa using hi) 1 (by rw [hT]; simp) X
  exact ⟨e ≪≫ biproductUniqueIso _⟩

/-- `2 · X` is two copies of `X⟦0⟧`: coefficients are multiplicities.
Catalogue: rt-not-scalar-action-p-m-n-v-v-1-graded-bimodules. -/
theorem laurentSum_two (X : C) :
    Nonempty (laurentSum (2 : LaurentPolynomial ℕ) X ≅ ⨁ fun _ : Fin 2 => X⟦(0 : ℤ)⟧) :=
  laurentSum_iso_of_support 2 0 (fun i hi => by simpa using hi) 2 (by simp) X

end LaurentSum

section Summand

variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasBinaryBiproducts C]

/-- An embedding as a direct summand is a split monomorphism.
Catalogue: rt-not-convention-embedding-means-embedding-direct-summand. -/
theorem isSplitMono_of_isSummandEmbedding {X Y : C} {i : X ⟶ Y} (h : IsSummandEmbedding i) :
    IsSplitMono i := by
  obtain ⟨Z, e, rfl⟩ := h
  exact IsSplitMono.mk' ⟨e.inv ≫ biprod.fst, by simp⟩

/-- The zero map out of a nonzero object is not an embedding as a direct summand.
Catalogue: rt-not-convention-embedding-means-embedding-direct-summand. -/
theorem not_isSummandEmbedding_zero {X Y : C} (hX : ¬IsZero X) :
    ¬IsSummandEmbedding (0 : X ⟶ Y) := by
  rintro ⟨Z, e, h⟩
  apply hX
  have h0 : (biprod.inl : X ⟶ X ⊞ Z) = 0 := by
    simpa using congrArg (fun g => g ≫ e.inv) h
  rw [IsZero.iff_id_eq_zero]
  calc 𝟙 X = biprod.inl ≫ (biprod.fst : X ⊞ Z ⟶ X) := biprod.inl_fst.symm
    _ = 0 := by rw [h0, zero_comp]

/-- `X ⊕⊂ Y` exactly when some map `X ⟶ Y` is an embedding as a direct summand.
Catalogue: rt-not-embedding-direct-summand-notation. -/
theorem isDirectSummand_iff_exists_isSummandEmbedding {X Y : C} :
    IsDirectSummand X Y ↔ ∃ i : X ⟶ Y, IsSummandEmbedding i :=
  ⟨fun ⟨Z, ⟨e⟩⟩ => ⟨_, Z, e, rfl⟩, fun ⟨_, Z, e, _⟩ => ⟨Z, ⟨e⟩⟩⟩

/-- A zero object is a direct summand of every object.
Catalogue: rt-not-embedding-direct-summand-notation. -/
theorem isDirectSummand_of_isZero {X : C} (hX : IsZero X) (Y : C) : IsDirectSummand X Y :=
  ⟨Y, ⟨(isoZeroBiprod hX).symm⟩⟩

/-- A direct summand of a zero object is zero.
Catalogue: rt-not-embedding-direct-summand-notation. -/
theorem isZero_of_isDirectSummand {X Y : C} (h : IsDirectSummand X Y) (hY : IsZero Y) :
    IsZero X := by
  obtain ⟨Z, ⟨e⟩⟩ := h
  rw [IsZero.iff_id_eq_zero]
  calc 𝟙 X = (biprod.inl ≫ e.hom) ≫ (e.inv ≫ (biprod.fst : X ⊞ Z ⟶ X)) := by simp
    _ = 0 := by rw [hY.eq_of_tgt (biprod.inl ≫ e.hom) 0, zero_comp]

end Summand

end GradingSanity
