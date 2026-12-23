import Canon.Models.SingularExcision
import Canon.Published2.SingularExcision.Chains
import Canon.Published2.SingularHomology.RelativeCycles.Sanity

/-!
# Tests for the subcomplex of chains of a subspace

* It is the class of the inclusion `S_*(A) → S_*(X)`, a monomorphism.
* The whole subspace has all chains, the empty one none.
* A simplex of `X` is a chain of `A` exactly when it lies in `A`.
* Over a ring its chains of degree `n` are the module of chains of `A` used for relative cycles.
-/

namespace Published2.SingularExcision.Tests

open CategoryTheory Limits AlgebraicTopology Simplicial Opposite _root_.SingularExcision

universe v u w

variable {C : Type w} [Category.{v} C] [Abelian C] [HasCoproducts.{u} C] (M : C) (X : TopCat.{u})
  (A : Set X)

/-- The map from the chains of a subspace to those of the space. -/
noncomputable def inclusion :
    ((singularChainComplexFunctor C).obj M).obj (TopCat.of A) ⟶
      ((singularChainComplexFunctor C).obj M).obj X :=
  ((singularChainComplexFunctor C).obj M).map (subspaceι A)

instance : Mono (inclusion M X A) :=
  mono_chainsIncl M X A

/-- The subcomplex of chains of a subspace, as the class of the inclusion of its chains. -/
theorem chains_eq_mk : chains M A = Subobject.mk (inclusion M X A) :=
  imageSubobject_mono (inclusion M X A)

/-- Every chain of `X` is a chain of the whole subspace. -/
theorem chains_univ : chains M (Set.univ : Set X) = ⊤ := by
  have : IsIso (inclusion M X Set.univ) :=
    inferInstanceAs (IsIso (((singularChainComplexFunctor C).obj M).map
      (TopCat.isoOfHomeo (Homeomorph.Set.univ X) : TopCat.of (Set.univ : Set X) ≅ X).hom))
  rw [chains_eq_mk]
  exact Subobject.mk_eq_top_of_isIso _

/-- The empty subspace has no chains. -/
theorem chains_empty : chains M (∅ : Set X) = ⊥ := by
  have h : chainsIncl M X ∅ = 0 := by
    ext n τ
    exact absurd (range_simplex_subset ∅ τ ⟨Classical.arbitrary _, rfl⟩) (Set.notMem_empty _)
  exact (congrArg (fun φ ↦ imageSubobject φ) h).trans imageSubobject_zero

variable {X A}

/-- The chain of a simplex of `X`. -/
noncomputable def simplexChain {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    M ⟶ (((singularChainComplexFunctor C).obj M).obj X).X n :=
  SSet.ιChainComplex _ σ

open Classical in
/-- The coefficient of a simplex `σ` in the chains of `X`. -/
noncomputable def coefficient {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (((singularChainComplexFunctor C).obj M).obj X).X n ⟶ M :=
  ((TopCat.toSSet.obj X).isColimitChainComplexXCofan M n).desc
    (Cofan.mk M fun τ ↦ if τ = σ then 𝟙 M else 0)

theorem simplexChain_coefficient_self {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    simplexChain M σ ≫ coefficient M σ = 𝟙 M :=
  (((TopCat.toSSet.obj X).isColimitChainComplexXCofan M n).fac _ ⟨σ⟩).trans (if_pos rfl)

theorem simplexChain_coefficient_of_ne {n : ℕ} {σ τ : (TopCat.toSSet.obj X) _⦋n⦌} (h : τ ≠ σ) :
    simplexChain M τ ≫ coefficient M σ = 0 :=
  (((TopCat.toSSet.obj X).isColimitChainComplexXCofan M n).fac _ ⟨τ⟩).trans (if_neg h)

theorem simplexChain_inclusion {n : ℕ} (τ : (TopCat.toSSet.obj (TopCat.of A)) _⦋n⦌) :
    simplexChain M τ ≫ (inclusion M X A).f n =
      simplexChain M ((TopCat.toSSet.map (subspaceι A)).app _ τ) :=
  SSet.ι_chainComplexMap_f _ _ _ M τ

variable {M}

/-- A simplex that lies in `A` is a chain of `A`. -/
theorem exists_comp_arrow {n : ℕ} {σ : (TopCat.toSSet.obj X) _⦋n⦌}
    (h : ∀ t, X.toSSetObjEquiv (op ⦋n⦌) σ t ∈ A) :
    ∃ k, k ≫ (chains M A).arrow.f n = simplexChain M σ := by
  obtain ⟨τ, rfl⟩ := exists_simplex_of_range_subset A σ (Set.range_subset_iff.2 h)
  rw [chains_eq_mk]
  refine ⟨simplexChain M τ ≫ (Subobject.underlyingIso (inclusion M X A)).inv.f n, ?_⟩
  rw [Category.assoc, ← HomologicalComplex.comp_f, Subobject.underlyingIso_arrow,
    simplexChain_inclusion]

/-- A simplex that does not lie in `A` has coefficient zero in the chains of `A`. -/
theorem arrow_coefficient {n : ℕ} {σ : (TopCat.toSSet.obj X) _⦋n⦌}
    (h : ¬ ∀ t, X.toSSetObjEquiv (op ⦋n⦌) σ t ∈ A) :
    (chains M A).arrow.f n ≫ coefficient M σ = 0 := by
  have h' : (inclusion M X A).f n ≫ coefficient M σ = 0 := by
    refine SSet.chainComplex_hom_ext fun τ ↦ ?_
    change simplexChain M τ ≫ _ = simplexChain M τ ≫ _
    rw [← Category.assoc, simplexChain_inclusion, comp_zero]
    refine simplexChain_coefficient_of_ne M ?_
    rintro rfl
    exact h fun t ↦ range_simplex_subset A τ ⟨t, rfl⟩
  rw [chains_eq_mk, ← Subobject.underlyingIso_hom_comp_eq_mk, HomologicalComplex.comp_f,
    Category.assoc, h', comp_zero]

/-- A simplex of `X` is a chain of `A` exactly when it lies in `A`. -/
theorem exists_comp_arrow_iff (hM : ¬ IsZero M) {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (∃ k, k ≫ (chains M A).arrow.f n = simplexChain M σ) ↔
      ∀ t, X.toSSetObjEquiv (op ⦋n⦌) σ t ∈ A := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, exists_comp_arrow⟩
  by_contra h
  refine hM ((IsZero.iff_id_eq_zero M).2 ?_)
  rw [← simplexChain_coefficient_self M σ, ← hk, Category.assoc, arrow_coefficient h, comp_zero]

/-- Over a ring the chains of `A` of degree `n` are the module of chains of `A` used for relative
cycles. -/
theorem mem_subspaceChains_iff_exists (R : Type u) [CommRing R] {n : ℕ}
    (c : (TopCat.toSSet.obj X) _⦋n⦌ →₀ R) :
    c ∈ SingularHomology.subspaceChains R A n ↔
      ∃ k, k ≫ (chains (ModuleCat.of R R) A).arrow.f n = c.sum fun σ r ↦ r • simplexChain _ σ := by
  rw [SingularHomology.RelativeCyclesSanity.mem_subspaceChains_iff]
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ σ hσ ↦ ?_⟩
  · choose! k hk using fun σ hσ ↦ exists_comp_arrow (M := ModuleCat.of R R) (h σ hσ)
    refine ⟨c.sum fun σ r ↦ r • k σ, ?_⟩
    rw [Finsupp.sum, Finsupp.sum, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun σ hσ ↦
      (Linear.smul_comp _ _ _ _ _ _).trans (congrArg _ (hk σ hσ))
  · by_contra h
    have hc : (0 : ModuleCat.of R R ⟶ ModuleCat.of R R) = c σ • 𝟙 _ := by
      rw [← comp_zero (f := k), ← arrow_coefficient (M := ModuleCat.of R R) h, ← Category.assoc, hk,
        Finsupp.sum, Preadditive.sum_comp, Finset.sum_eq_single_of_mem σ hσ fun τ _ hτ ↦ ?_]
      · exact (Linear.smul_comp _ _ _ _ _ _).trans (congrArg _ (simplexChain_coefficient_self _ σ))
      · exact (Linear.smul_comp _ _ _ _ _ _).trans
          ((congrArg _ (simplexChain_coefficient_of_ne _ hτ)).trans (smul_zero _))
    refine Finsupp.mem_support_iff.1 hσ ?_
    simpa using congrArg (fun φ ↦ φ.hom (1 : R)) hc.symm

end Published2.SingularExcision.Tests
