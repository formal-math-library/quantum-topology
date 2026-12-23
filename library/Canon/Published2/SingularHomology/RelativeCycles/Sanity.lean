import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.Links2.SingularHomology.ChainBoundary
import Canon.Lemmas.Links2.SingularHomology.IntegralChains
import Canon.Lemmas.TopManifold.OrientationTransport
import Canon.Published2.SingularHomology.RelativeCycles
import Mathlib.Topology.Separation.Lemmas

/-!
# Tests for relative cycles and relative boundaries

* The chains of a subspace are the combinations of simplices which lie in it.
* Relative boundaries are relative cycles; for the empty subset these are the boundaries and the
  cycles of the space, for the whole space everything is both.
* A path is a relative cycle exactly when it is closed or both ends lie in the subspace. The unit
  interval is a relative cycle modulo its ends and no relative boundary.
* With integer coefficients the classes of the relative cycles are those of relative singular
  homology, and the class of a relative cycle vanishes exactly for a relative boundary.
-/

noncomputable section

universe u v

namespace Published2.SingularHomology.RelativeCyclesSanity

open CategoryTheory Simplicial Opposite AlgebraicTopology

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X]

section Chains

variable {R} {A B : Set X} {n : ℕ}

/-- A chain is a chain of the subspace `A` exactly when all its simplices lie in `A`. -/
theorem mem_subspaceChains_iff (c : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ R) :
    c ∈ subspaceChains R A n ↔
      ∀ σ ∈ c.support, ∀ t, TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌) σ t ∈ A := by
  classical
  constructor
  · rintro ⟨d, rfl⟩ σ hσ t
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
    exact (TopCat.toSSetObjEquiv (TopCat.of A) (op ⦋n⦌) τ t).2
  · intro h
    rw [← Finsupp.sum_single c]
    refine Submodule.sum_mem _ fun σ hσ => ⟨Finsupp.single ((TopCat.toSSetObjEquiv (TopCat.of A)
      (op ⦋n⦌)).symm ⟨fun t => ⟨_, h σ hσ t⟩, ?_⟩) (c σ), ?_⟩
    · exact (ContinuousMap.continuous _).subtype_mk _
    · refine (Finsupp.mapDomain_single (M := R)).trans (congrArg (Finsupp.single · (c σ)) ?_)
      exact (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).injective rfl

/-- One simplex is a chain of the subspace `A` exactly when it lies in `A`. -/
theorem single_mem_subspaceChains_iff [Nontrivial R] (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    Finsupp.single σ (1 : R) ∈ subspaceChains R A n ↔
      ∀ t, TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌) σ t ∈ A := by
  rw [mem_subspaceChains_iff]
  refine ⟨fun h => h σ (by simp), fun h τ hτ => ?_⟩
  rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)]

/-- The chains of a subspace are chains of every larger one. -/
theorem subspaceChains_mono (h : A ⊆ B) : subspaceChains R A n ≤ subspaceChains R B n :=
  fun c hc => (mem_subspaceChains_iff c).2 fun σ hσ t => h ((mem_subspaceChains_iff c).1 hc σ hσ t)

/-- The boundary of a chain of `A` is a chain of `A`. -/
theorem d_mem_subspaceChains {c : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌ →₀ R}
    (hc : c ∈ subspaceChains R A (n + 1)) :
    (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n).hom c ∈
      subspaceChains R A n := by
  obtain ⟨b, rfl⟩ := hc
  exact ⟨_, (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (((TopCat.singularChainComplexOver R).map (TopCat.ofHom ⟨((↑) : A → X),
      continuous_subtype_val⟩)).comm (n + 1) n)) b).symm⟩

/-- In degree zero every chain is a relative cycle. -/
theorem relativeCycles_zero : relativeCycles R A 0 = ⊤ := by
  have h : ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d 0 0 = 0 :=
    HomologicalComplex.shape _ _ _ (by simp)
  refine eq_top_iff.2 fun c _ => ?_
  exact (congrArg (fun f => f.hom c ∈ subspaceChains R A 0) h).mpr (Submodule.zero_mem _)

/-- Relative boundaries are relative cycles. -/
theorem relativeBoundaries_le_relativeCycles : relativeBoundaries R A n ≤ relativeCycles R A n := by
  cases n with
  | zero => rw [relativeCycles_zero]; exact le_top
  | succ n =>
    refine sup_le ?_ fun c hc => d_mem_subspaceChains hc
    rintro _ ⟨b, rfl⟩
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d_comp_d (n + 2) (n + 1) n)) b
    exact (congrArg (· ∈ subspaceChains R A n) h).mpr (Submodule.zero_mem _)

/-- No chain but zero is a chain of the empty subspace. -/
theorem subspaceChains_empty : subspaceChains R (∅ : Set X) n = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun c hc => ?_
  refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun σ hσ => ?_)
  exact (mem_subspaceChains_iff c).1 hc σ hσ (Classical.arbitrary _)

/-- For the empty subspace the relative cycles are the cycles of the space. -/
theorem relativeCycles_empty : relativeCycles R (∅ : Set X) (n + 1) =
    LinearMap.ker (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n).hom := by
  rw [relativeCycles, Nat.add_sub_cancel, subspaceChains_empty, Submodule.comap_bot]

/-- For the empty subspace the relative boundaries are the boundaries of the space. -/
theorem relativeBoundaries_empty : relativeBoundaries R (∅ : Set X) n =
    LinearMap.range (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n).hom := by
  rw [relativeBoundaries, subspaceChains_empty, sup_bot_eq]

/-- For the whole space every chain is a relative boundary, and so a relative cycle. -/
theorem relativeBoundaries_univ : relativeBoundaries R (Set.univ : Set X) n = ⊤ :=
  eq_top_iff.2 fun c _ => Submodule.mem_sup_right
    ((mem_subspaceChains_iff c).2 fun _ _ _ => Set.mem_univ _)

/-- The point `p` of `X` as a singular `0`-simplex. -/
abbrev point (p : X) : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋0⦌)).symm (ContinuousMap.const _ p)

/-- The map `γ` of the standard `1`-simplex to `X` as a singular `1`-simplex. -/
abbrev path (γ : C(stdSimplex ℝ (Fin 2), X)) : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)).symm γ

/-- Different points are different simplices. -/
theorem point_injective : Function.Injective (point : X → _) := fun _ _ h =>
  DFunLike.congr_fun ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋0⦌)).symm.injective h)
    (Classical.arbitrary (stdSimplex ℝ (Fin 1)))

/-- The boundary of a path is its end minus its start. -/
theorem d_path (γ : C(stdSimplex ℝ (Fin 2), X)) :
    (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d 1 0).hom
        (Finsupp.single (path γ) (1 : R)) =
      Finsupp.single (point (γ (stdSimplex.vertex 1))) 1 -
        Finsupp.single (point (γ (stdSimplex.vertex 0))) 1 := by
  have h : ∀ i : Fin 2, (TopCat.toSSet.obj (TopCat.of X)).δ i (path γ) =
      point (γ (stdSimplex.vertex (i.succAbove 0))) := fun i => by
    refine (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋0⦌)).injective (ContinuousMap.ext fun t => ?_)
    have ht : t = stdSimplex.vertex 0 := Subsingleton.elim _ _
    rw [Equiv.apply_symm_apply, ← stdSimplex.map_vertex, ht]
    rfl
  refine (d_single_one R _).trans ?_
  rw [h 0, h 1]
  rfl

/-- A constant path is a relative boundary for every subspace: it is the boundary of the constant
triangle. -/
theorem const_mem_relativeBoundaries (p : X) :
    Finsupp.single (path (ContinuousMap.const _ p)) (1 : R) ∈ relativeBoundaries R A 1 := by
  have h : ∀ i : Fin 3, (TopCat.toSSet.obj (TopCat.of X)).δ i
      ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋2⦌)).symm (ContinuousMap.const _ p)) =
        path (ContinuousMap.const _ p) := fun i => rfl
  have key : (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d 2 1).hom (Finsupp.single
      ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋2⦌)).symm (ContinuousMap.const _ p)) (1 : R)) =
        Finsupp.single (path (ContinuousMap.const _ p)) (1 : R) := by
    refine (d_single R _ 1).trans ?_
    rw [Fin.sum_univ_three, h, h, h]
    simp only [← Finsupp.single_add]
    exact congrArg _ (by simp)
  exact (congrArg (· ∈ relativeBoundaries R A 1) key).mp (Submodule.mem_sup_left ⟨_, rfl⟩)

/-- A path is a relative cycle exactly when it is closed or has both ends in the subspace. -/
theorem path_mem_relativeCycles_iff [Nontrivial R] (γ : C(stdSimplex ℝ (Fin 2), X)) :
    Finsupp.single (path γ) (1 : R) ∈ relativeCycles R A 1 ↔
      γ (stdSimplex.vertex 0) = γ (stdSimplex.vertex 1) ∨
        γ (stdSimplex.vertex 0) ∈ A ∧ γ (stdSimplex.vertex 1) ∈ A := by
  let S : Submodule R ((TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ →₀ R) := subspaceChains R A 0
  have hS : ∀ c : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ →₀ R, c ∈ S →
      ∀ p : X, c (point p) ≠ 0 → p ∈ A := fun c hc p hp =>
    (mem_subspaceChains_iff c).1 hc _ (Finsupp.mem_support_iff.2 hp) (Classical.arbitrary _)
  have key : Finsupp.single (path γ) (1 : R) ∈ relativeCycles R A 1 ↔
      Finsupp.single (point (γ (stdSimplex.vertex 1))) 1 -
        Finsupp.single (point (γ (stdSimplex.vertex 0))) 1 ∈ S :=
    iff_of_eq (congrArg (· ∈ subspaceChains R A 0) (d_path γ))
  have hp : ∀ p ∈ A, Finsupp.single (point p) 1 ∈ S :=
    fun p hp => (single_mem_subspaceChains_iff _).2 fun _ => hp
  rw [key]
  constructor
  · intro h
    refine or_iff_not_imp_left.2 fun hne => ?_
    have hne' := point_injective.ne hne
    exact ⟨hS _ h _ (by simp [hne']),
      hS _ h _ (by simp [hne'])⟩
  · rintro (h | ⟨h0, h1⟩)
    · rw [h, sub_self]
      exact Submodule.zero_mem _
    · exact Submodule.sub_mem _ (hp _ h1) (hp _ h0)

/-- The boundary of a `1`-chain of a totally disconnected subspace is zero: its paths do not
move. -/
theorem d_eq_zero_of_isTotallyDisconnected (hA : IsTotallyDisconnected A)
    {c : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ →₀ R} (hc : c ∈ subspaceChains R A 1) :
    (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d 1 0).hom c = 0 := by
  let d : ((TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ →₀ R) →ₗ[R]
      (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ →₀ R :=
    (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d 1 0).hom
  have hd : d c = 0 := by
    rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    obtain ⟨γ, rfl⟩ := (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)).symm.surjective σ
    have hγ : ∀ t, γ t ∈ A := fun t => by
      simpa using (mem_subspaceChains_iff c).1 hc _ hσ t
    have h01 : γ (stdSimplex.vertex 0) = γ (stdSimplex.vertex 1) :=
      hA (Set.range γ) (Set.range_subset_iff.2 hγ)
        (isPreconnected_range γ.continuous) ⟨_, rfl⟩ ⟨_, rfl⟩
    rw [← mul_one (c _), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
    refine smul_eq_zero_of_right _ ((d_path γ).trans ?_)
    rw [h01]
    exact sub_self _
  exact hd

/-- The straight path from `0` to `1` in the line. -/
def unitPath : C(stdSimplex ℝ (Fin 2), ℝ) :=
  ⟨fun t => t 1, (continuous_apply 1).comp continuous_subtype_val⟩

/-- The unit interval is a relative cycle of the line modulo `{0, 1}`. -/
theorem unitPath_mem_relativeCycles [Nontrivial R] :
    Finsupp.single (path unitPath) (1 : R) ∈ relativeCycles R {0, 1} 1 :=
  (path_mem_relativeCycles_iff _).2 (Or.inr (by simp [unitPath]))

/-- The unit interval is no relative cycle modulo one of its ends. -/
theorem unitPath_notMem_relativeCycles [Nontrivial R] :
    Finsupp.single (path unitPath) (1 : R) ∉ relativeCycles R {0} 1 := fun h => by
  simpa [unitPath] using (path_mem_relativeCycles_iff _).1 h

/-- The unit interval is no relative boundary modulo its ends, so its class in the relative
homology group is not zero. -/
theorem unitPath_notMem_relativeBoundaries [Nontrivial R] :
    Finsupp.single (path unitPath) (1 : R) ∉ relativeBoundaries R {0, 1} 1 := by
  intro h
  have hle : relativeBoundaries R ({0, 1} : Set ℝ) 1 ≤
      LinearMap.ker (((TopCat.singularChainComplexOver R).obj (TopCat.of ℝ)).d 1 0).hom := by
    refine sup_le ?_ fun c hc => d_eq_zero_of_isTotallyDisconnected
      (Set.Countable.isTotallyDisconnected (Set.toFinite _).countable) hc
    rintro _ ⟨b, rfl⟩
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (((TopCat.singularChainComplexOver R).obj (TopCat.of ℝ)).d_comp_d 2 1 0)) b
  have h0 : Finsupp.single (point (unitPath (stdSimplex.vertex 1))) (1 : R) -
      Finsupp.single (point (unitPath (stdSimplex.vertex 0))) 1 = 0 :=
    (d_path unitPath).symm.trans (hle h)
  have h1 := point_injective (Finsupp.single_left_injective one_ne_zero (sub_eq_zero.1 h0))
  simp [unitPath] at h1

end Chains

section Integral

variable {A : Set X} {n : ℕ}

/-- With integer coefficients the relative cycles are those on which the duality theorems of the
library are built. -/
theorem relativeCycles_int : (relativeCycles ℤ A n : Submodule ℤ (singularChain X n)) =
    AlgebraicTopology.relativeCycles X A n :=
  Submodule.ext fun _ => mem_relativeCycles_int

/-- Every class of relative singular homology is the class of a relative cycle. -/
theorem exists_relChainClass (κ : relativeHomology ℤ (Set.univ : Set X) A (Set.subset_univ A)
    (n + 1)) : ∃ z : singularChain X (n + 1), z ∈ relativeCycles ℤ A (n + 1) ∧
      relChainClass A (n + 1) z = κ :=
  (exists_relChainClass_eq A n κ).imp fun _ h => ⟨mem_relativeCycles_int.2 h.1, h.2⟩

/-- The class of a relative cycle in relative singular homology is zero exactly when it is a
relative boundary. -/
theorem relChainClass_eq_zero_iff {z : singularChain X (n + 1)}
    (hz : z ∈ relativeCycles ℤ A (n + 1)) :
    relChainClass A (n + 1) z = 0 ↔ z ∈ relativeBoundaries ℤ A (n + 1) := by
  have hz' := mem_relativeCycles_int.1 hz
  rw [mem_relativeBoundaries_int]
  refine ⟨fun h => homologousRel_of_relChainClass_eq hz' (by simp) (h.trans relChainClass_zero.symm),
    fun h => (relChainClass_eq_of_homologousRel hz' h).trans relChainClass_zero⟩

end Integral

end Published2.SingularHomology.RelativeCyclesSanity

end
