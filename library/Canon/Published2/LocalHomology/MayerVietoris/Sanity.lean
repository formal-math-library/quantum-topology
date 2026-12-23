import Canon.Lemmas.Links2.LocalHomologyExamples
import Canon.Published2.LocalHomology.MayerVietoris

/-!
# Tests for the relative Mayer–Vietoris sequence of local homology
-/

namespace Published2.LocalHomology.MayerVietorisSanity

universe u

open CategoryTheory Limits TopCat RelativeMayerVietoris

section Restriction

variable (R : Type u) [CommRing R] (M : TopCat.{u})

/-- The restriction of relative chains from a set to itself is the identity. -/
theorem restrictChains_refl (K : Set M) : restrictChains R M (Set.Subset.refl K) = 𝟙 _ := by
  refine coequalizer.hom_ext ?_
  exact (cokernel.π_desc _ _ _).trans ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The relative chains along the empty set are zero. -/
theorem restrictChains_empty : restrictChains R M (Set.Subset.refl ∅) = 0 := by
  have : IsIso (pair M ∅ᶜ).hom := by
    rw [Set.compl_empty]
    exact (isoOfHomeo (X := of (Set.univ : Set M)) (Y := M) (Homeomorph.Set.univ M)).isIso_hom
  exact (isZero_cokernel_of_epi ((normalizedSingularChainFunctor R).map
    (pair M ∅ᶜ).hom)).eq_of_src _ _

/-- Restrictions of relative chains compose. -/
theorem restrictChains_comp {K L N : Set M} (h : K ⊆ L) (h' : L ⊆ N) :
    restrictChains R M h' ≫ restrictChains R M h = restrictChains R M (h.trans h') := by
  refine coequalizer.hom_ext ?_
  refine (cokernel.π_desc_assoc _ _ _ _).trans (Eq.trans ?_ (cokernel.π_desc _ _ _).symm)
  exact (Category.assoc _ _ _).trans (congrArg (𝟙 _ ≫ ·) ((cokernel.π_desc _ _ _).trans
    (Category.id_comp _)))

/-- On homology the restriction of relative chains induces the restriction of local homology. -/
theorem homologyMap_restrictChains {K L : Set M} (h : K ⊆ L) (n : ℤ) :
    HomologicalComplex.homologyMap (restrictChains R M h) n = localHomologyRestrict R M h n :=
  (localHomologyRestrict_eq_homologyMap R M h n).symm

/-- The composite of the two maps of the sequence is zero, for any two subsets. -/
theorem restrictDiff_restrictBoth (K₁ K₂ : Set M) (n : ℤ)
    (x : (relativeSingularHomologyFunctor R n).obj (pair M (K₁ ∪ K₂)ᶜ)) :
    restrictDiff R M K₁ K₂ n (restrictBoth R M K₁ K₂ n x) = 0 := by
  have h := (localHomologyRestrict_localHomologyRestrict R M (Set.inter_subset_left : K₁ ∩ K₂ ⊆ K₁)
    Set.subset_union_left n x).trans (localHomologyRestrict_localHomologyRestrict R M
      (Set.inter_subset_right : K₁ ∩ K₂ ⊆ K₂) Set.subset_union_right n x).symm
  exact (add_neg_eq_zero (G := (relativeSingularHomologyFunctor R n).obj
    (pair M (K₁ ∩ K₂)ᶜ))).2 h

end Restriction

section Exactness

variable (R : Type u) [CommRing R] (M : TopCat.{u})

/-- Two linear maps that are exact form an exact sequence of two morphisms of modules. -/
theorem exact_mk₂ {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module R A]
    [Module R B] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : Function.Exact f g) :
    (ComposableArrows.mk₂ (ModuleCat.ofHom f) (ModuleCat.ofHom g)).Exact :=
  ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (ShortComplex.mk (ModuleCat.ofHom f)
    (ModuleCat.ofHom g) (ModuleCat.hom_ext h.linearMap_comp_eq_zero))).2 h).exact_toComposableArrows

/-- The sequence of two closed subsets is exact. -/
theorem exact_mayerVietorisSequence {K₁ K₂ : Set M} (h₁ : IsClosed K₁) (h₂ : IsClosed K₂) (n : ℤ) :
    (mayerVietorisSequence R h₁ h₂ n).Exact :=
  have := quasiIso_mayerVietorisComparison R M h₁ h₂
  ComposableArrows.exact_of_δ₀ (exact_mk₂ R (exact_localHomology R M K₁ K₂ (n + 1)).1)
    (ComposableArrows.exact_of_δ₀ (exact_mk₂ R (exact_localHomology R M K₁ K₂ n).2.1)
      (exact_mk₂ R (exact_localHomology R M K₁ K₂ n).2.2))

/-- The sequence of two compact subsets of a Hausdorff space, for instance of a manifold, is
exact. -/
theorem exact_mayerVietorisSequence_of_isCompact [T2Space M] {K₁ K₂ : Set M} (h₁ : IsCompact K₁)
    (h₂ : IsCompact K₂) (n : ℤ) :
    (mayerVietorisSequence R h₁.isClosed h₂.isClosed n).Exact :=
  exact_mayerVietorisSequence R M h₁.isClosed h₂.isClosed n

/-- The last map of the part of the sequence in one degree is the first map of the part in the next
lower degree. -/
theorem mayerVietorisSequence_overlap {K₁ K₂ : Set M} (h₁ : IsClosed K₁) (h₂ : IsClosed K₂)
    (n : ℤ) : (mayerVietorisSequence R h₁ h₂ (n + 1)).map' 3 4 =
      (mayerVietorisSequence R h₁ h₂ n).map' 0 1 :=
  rfl

/-- The connecting homomorphism on chains: if the boundary of `c` is the sum of a chain `a₁` of
`M − K₁` and a chain `a₂` of `M − K₂`, it sends the class of `c` to the class of `a₂`. -/
theorem connecting_homologyπ {K₁ K₂ : Set M} (h₁ : IsClosed K₁) (h₂ : IsClosed K₂) (n : ℤ)
    {c : ((normalizedSingularChainFunctor R).obj M).X (n + 1)}
    {a₁ : ((normalizedSingularChainFunctor R).obj (of ↥K₁ᶜ)).X n}
    {a₂ : ((normalizedSingularChainFunctor R).obj (of ↥K₂ᶜ)).X n}
    (hc : ((normalizedSingularChainFunctor R).obj M).d (n + 1) n c =
      (inclusionChains R M K₁ᶜ).f n a₁ + (inclusionChains R M K₂ᶜ).f n a₂)
    {z : (relativeSingularChains R (pair M (K₁ ∩ K₂)ᶜ)).cycles (n + 1)}
    (hz : (relativeSingularChains R (pair M (K₁ ∩ K₂)ᶜ)).iCycles (n + 1) z =
      (cokernel.π (inclusionChains R M (K₁ ∩ K₂)ᶜ)).f (n + 1) c)
    {w : (relativeSingularChains R (pair M (K₁ ∪ K₂)ᶜ)).cycles n}
    (hw : (relativeSingularChains R (pair M (K₁ ∪ K₂)ᶜ)).iCycles n w =
      (cokernel.π (inclusionChains R M (K₁ ∪ K₂)ᶜ)).f n ((inclusionChains R M K₂ᶜ).f n a₂)) :
    connecting R h₁ h₂ n ((relativeSingularChains R (pair M (K₁ ∩ K₂)ᶜ)).homologyπ (n + 1) z) =
      (relativeSingularChains R (pair M (K₁ ∪ K₂)ᶜ)).homologyπ n w :=
  have := quasiIso_mayerVietorisComparison R M h₁ h₂
  δ_homologyπ R M K₁ K₂ n hc hz hw

/-- The description on chains determines the connecting homomorphism. -/
theorem eq_connecting {K₁ K₂ : Set M} (h₁ : IsClosed K₁) (h₂ : IsClosed K₂) (n : ℤ)
    (δ : (relativeSingularHomologyFunctor R (n + 1)).obj (pair M (K₁ ∩ K₂)ᶜ) →
      (relativeSingularHomologyFunctor R n).obj (pair M (K₁ ∪ K₂)ᶜ))
    (hδ : ∀ (c : ((normalizedSingularChainFunctor R).obj M).X (n + 1))
      (a₁ : ((normalizedSingularChainFunctor R).obj (of ↥K₁ᶜ)).X n)
      (a₂ : ((normalizedSingularChainFunctor R).obj (of ↥K₂ᶜ)).X n)
      (z : (relativeSingularChains R (pair M (K₁ ∩ K₂)ᶜ)).cycles (n + 1))
      (w : (relativeSingularChains R (pair M (K₁ ∪ K₂)ᶜ)).cycles n),
      ((normalizedSingularChainFunctor R).obj M).d (n + 1) n c =
        (inclusionChains R M K₁ᶜ).f n a₁ + (inclusionChains R M K₂ᶜ).f n a₂ →
      (relativeSingularChains R (pair M (K₁ ∩ K₂)ᶜ)).iCycles (n + 1) z =
        (cokernel.π (inclusionChains R M (K₁ ∩ K₂)ᶜ)).f (n + 1) c →
      (relativeSingularChains R (pair M (K₁ ∪ K₂)ᶜ)).iCycles n w =
        (cokernel.π (inclusionChains R M (K₁ ∪ K₂)ᶜ)).f n ((inclusionChains R M K₂ᶜ).f n a₂) →
      δ ((relativeSingularChains R (pair M (K₁ ∩ K₂)ᶜ)).homologyπ (n + 1) z) =
        (relativeSingularChains R (pair M (K₁ ∪ K₂)ᶜ)).homologyπ n w) :
    δ = connecting R h₁ h₂ n := by
  have := quasiIso_mayerVietorisComparison R M h₁ h₂
  ext x
  obtain ⟨c, a₁, a₂, z, w, hc, hz, hw, rfl⟩ := exists_chain R M K₁ K₂ n x
  exact (hδ c a₁ a₂ z w hc hz hw).trans (connecting_homologyπ R M h₁ h₂ n hc hz hw).symm

/-- For disjoint closed sets the local homology is the product: `Hₙ(M, M − K₁ ∪ K₂)` restricts
bijectively to `Hₙ(M, M − K₁) × Hₙ(M, M − K₂)`. -/
theorem bijective_restrictBoth_of_disjoint {K₁ K₂ : Set M} (h₁ : IsClosed K₁) (h₂ : IsClosed K₂)
    (h : Disjoint K₁ K₂) (n : ℤ) : Function.Bijective (restrictBoth R M K₁ K₂ n) :=
  bijective_prod_localHomologyRestrict R M h₁ h₂ h n

end Exactness

section Line

open Set

variable (R : Type) [CommRing R]

/-- For the half-lines `x ≤ 0` and `x ≥ 0` the connecting homomorphism `H₁(ℝ, ℝ − 0) → H₀(ℝ)` is
bijective. -/
theorem bijective_connecting_halfLines :
    Function.Bijective (connecting R (M := of ℝ) (K₁ := Iic (0 : ℝ)) (K₂ := Ici (0 : ℝ))
      isClosed_Iic isClosed_Ici 0) :=
  have := quasiIso_mayerVietorisComparison R (of ℝ) (K₁ := Iic (0 : ℝ)) (K₂ := Ici (0 : ℝ))
    isClosed_Iic isClosed_Ici
  bijective_δ_halfLines R

/-- So the third map of the sequence of the half-lines is not zero in degree `1`. -/
theorem mayerVietorisSequence_halfLines_ne_zero [Nontrivial R] :
    (mayerVietorisSequence R (M := of ℝ) (K₁ := Iic (0 : ℝ)) (K₂ := Ici (0 : ℝ)) isClosed_Iic
      isClosed_Ici 0).map' 2 3 ≠ 0 := by
  intro h
  obtain ⟨e⟩ := nonempty_linearEquiv_of_eq_univ R (S := Iic (0 : ℝ) ∪ Ici (0 : ℝ)) Iic_union_Ici
  obtain ⟨z, hz⟩ := (bijective_connecting_halfLines R).2 (e 1)
  have hz' : connecting R (M := of ℝ) (K₁ := Iic (0 : ℝ)) (K₂ := Ici (0 : ℝ)) isClosed_Iic
      isClosed_Ici 0 z = 0 := congrArg (fun φ => φ.hom z) h
  exact one_ne_zero (e.injective (hz.symm.trans (hz'.trans (map_zero e).symm)))

/-- For the complementary half-lines `x < 0` and `x ≥ 0`, one of which is not closed, no connecting
homomorphism continues the first map of the sequence to an exact sequence. -/
theorem not_exact_of_not_isClosed [Nontrivial R]
    (δ : (relativeSingularHomologyFunctor R 1).obj
        (pair (of ℝ) (Iio (0 : ℝ) ∩ Ici (0 : ℝ))ᶜ) →ₗ[R]
      (relativeSingularHomologyFunctor R 0).obj (pair (of ℝ) (Iio (0 : ℝ) ∪ Ici (0 : ℝ))ᶜ)) :
    ¬ Function.Exact δ (restrictBoth R (of ℝ) (Iio (0 : ℝ)) (Ici (0 : ℝ)) 0) := by
  intro h
  have h₀ := subsingleton_Iio_inter_Ici R
  have h₁ := subsingleton_Iio R
  have h₂ := subsingleton_Ici R
  obtain ⟨e⟩ := nonempty_linearEquiv_of_eq_univ R (S := Iio (0 : ℝ) ∪ Ici (0 : ℝ)) Iio_union_Ici
  obtain ⟨z, hz⟩ := (h (e 1)).1 (Subsingleton.elim _ _)
  rw [Subsingleton.elim z 0, map_zero] at hz
  exact one_ne_zero (e.injective (hz.symm.trans (map_zero e).symm))

end Line

end Published2.LocalHomology.MayerVietorisSanity
