import Canon.Lemmas.AlgebraicTopology.RelChainClass
import Canon.Lemmas.Duality.ConvexChart
import Canon.Lemmas.Links2.SingularHomology.LocalDegree
import Canon.Lemmas.Manifold.LocalCycleConstancy
import Canon.Lemmas.Manifold.Orientation.SimplexClass
import Canon.Published2.SingularHomology.LocalDegree
import Canon.Published2.SingularHomology.RelativeCycles.Sanity

/-!
# Tests for the local degree

* An affine simplex has at the points of its interior the degree `1` or `-1`, the sign of the
  determinant of its edge vectors.
* The degree vanishes exactly on relative boundaries, so for chains which miss the point.
* It depends only on the boundary of the chain, and is locally constant in the point.
* It is the coefficient of the class of the chain in the local homology group of the library.
-/

noncomputable section

namespace Published2.SingularHomology.LocalDegreeSanity

open CategoryTheory Simplicial Opposite AlgebraicTopology Module
open scoped Topology

variable {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}

/-- The affine singular simplex of `ℝⁿ` with the vertices `v 0, …, v n`. -/
def affineSimplex (v : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    (TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin n)))) _⦋n⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of (EuclideanSpace ℝ (Fin n))) (op ⦋n⦌)).symm
    ⟨fun t : stdSimplex ℝ (Fin (n + 1)) => ∑ k, t k • v k, continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp continuous_subtype_val).smul continuous_const⟩

/-- The matrix whose columns are the edge vectors `v 1 - v 0, …, v n - v 0`. -/
def edgeMatrix (v : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => v j.succ i - v 0 i

/-- A simplex of nonzero determinant has a basis of edge vectors. -/
theorem exists_basis_edge {v : Fin (n + 1) → EuclideanSpace ℝ (Fin n)}
    (hv : (edgeMatrix v).det ≠ 0) :
    ∃ b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)), (∀ i, b i = v i.succ - v 0) ∧
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b = (edgeMatrix v).det := by
  have h : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det (fun i => v i.succ - v 0) =
      (edgeMatrix v).det := by
    rw [Basis.det_apply]
    congr 1
  obtain ⟨hli, hsp⟩ := ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.is_basis_iff_det).2
    (isUnit_iff_ne_zero.2 (h ▸ hv))
  refine ⟨Basis.mk hli hsp.ge, fun i => Basis.mk_apply _ _ i, ?_⟩
  rw [← h]
  congr 1
  exact funext fun i => Basis.mk_apply _ _ i

/-- The boundary of an affine simplex misses the points of its interior. -/
theorem affineSimplex_mem_relativeCycles {v : Fin (n + 1) → EuclideanSpace ℝ (Fin n)}
    {t : stdSimplex ℝ (Fin (n + 1))} (ht : ∀ k, 0 < t k) (hv : (edgeMatrix v).det ≠ 0) :
    Finsupp.single (affineSimplex v) (1 : ℤ) ∈ relativeCycles ℤ {∑ k, t k • v k}ᶜ n := by
  obtain ⟨b, hb, -⟩ := exists_basis_edge hv
  exact mem_relativeCycles_int.2 (singularChainBoundary_single_affineSimplexOn_mem_compl
    (hg := (OpenPartialHomeomorph.refl _).continuousOn_symm) (Set.injOn_id _) v (fun _ => trivial)
    b hb 1 (Set.singleton_subset_iff.2 ⟨_, affine_mem_openSimplex v ht, rfl⟩))

/-- An affine simplex of positive determinant represents the standard orientation. -/
theorem isOrientationCycleAt_affineSimplex {v : Fin (n + 1) → EuclideanSpace ℝ (Fin n)}
    {t : stdSimplex ℝ (Fin (n + 1))} (ht : ∀ k, 0 < t k) (hv : 0 < (edgeMatrix v).det) :
    IsOrientationCycleAt id (Finsupp.single (affineSimplex v) (1 : ℤ)) (∑ k, t k • v k) := by
  obtain ⟨b, hb, hdet⟩ := exists_basis_edge hv.ne'
  exact ⟨OpenPartialHomeomorph.refl _, v, fun _ => trivial, t, b, trivial, fun _ _ => rfl, ht, rfl,
    hb, hdet ▸ hv, HomologousRel.refl _ _⟩

/-- An affine simplex around a point is a cycle relative to the complement of the point, and its
degree there is the sign of the determinant of its edge vectors. -/
theorem localDegree_affineSimplex (v : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
    (t : stdSimplex ℝ (Fin (n + 1))) (ht : ∀ k, 0 < t k) (hv : (edgeMatrix v).det ≠ 0) :
    ∃ h : Finsupp.single (affineSimplex v) (1 : ℤ) ∈ relativeCycles ℤ {∑ k, t k • v k}ᶜ n,
      localDegree (∑ k, t k • v k) ⟨_, h⟩ = SignType.sign (edgeMatrix v).det := by
  refine ⟨affineSimplex_mem_relativeCycles ht hv, ?_⟩
  obtain ⟨b, hb, hdet⟩ := exists_basis_edge hv
  rcases lt_or_gt_of_ne hv with h | h
  · obtain ⟨v', b', N, -, hb', hdet', -, hN, hN', -⟩ :=
      exists_affine_simplex_mem_nhds (p := ∑ k, t k • v k) Filter.univ_mem
    obtain ⟨t', ht', h'⟩ := hN' _ hN
    have hσ : IsOrientationCycleAt id (Finsupp.single (affineSimplex v') (1 : ℤ))
        (∑ k, t k • v k) :=
      ⟨OpenPartialHomeomorph.refl _, v', fun _ => trivial, t', b', trivial, fun _ _ => rfl, ht', h',
        hb', hdet', HomologousRel.refl _ _⟩
    rw [sign_neg h, SignType.coe_neg_one, localDegree_eq_iff_homologousRel hσ, neg_one_smul]
    refine ((homologousRel_affineSimplexOn (OpenPartialHomeomorph.refl _).continuousOn_symm
      Filter.univ_mem (fun _ _ h => h) v' v (fun _ => trivial) (fun _ => trivial) t' t ht' ht h' rfl
      b' b hb' hb).2 fun hbb' => ?_).neg_of_add
    have h1 := (Basis.orientation_eq_iff_det_pos _ b).1
      (((Basis.orientation_eq_iff_det_pos _ b').2 hdet').trans hbb')
    exact lt_asymm h (hdet ▸ h1)
  · rw [sign_pos h, SignType.coe_one,
      localDegree_eq_iff_homologousRel (isOrientationCycleAt_affineSimplex ht h), one_smul]
    exact HomologousRel.refl _ _

/-- The degree vanishes exactly on the relative boundaries. -/
theorem localDegree_eq_zero_iff (z : relativeCycles ℤ ({a}ᶜ : Set (EuclideanSpace ℝ (Fin n))) n) :
    localDegree a z = 0 ↔ z.1 ∈ relativeBoundaries ℤ {a}ᶜ n := by
  rw [localDegree_eq_iff, zero_smul, sub_zero]

/-- A chain which misses the point has degree zero there. -/
theorem localDegree_eq_zero_of_mem
    (z : relativeCycles ℤ ({a}ᶜ : Set (EuclideanSpace ℝ (Fin n))) n)
    (hz : z.1 ∈ subspaceChains ℤ {a}ᶜ n) : localDegree a z = 0 :=
  (localDegree_eq_zero_iff z).2 (Submodule.mem_sup_right hz)

/-- In positive dimension the degree depends only on the boundary of the chain: it is the winding
number of the boundary about the point. -/
theorem localDegree_eq_of_d_eq {a : EuclideanSpace ℝ (Fin (n + 1))}
    (z w : relativeCycles ℤ ({a}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1))
    (h : (((TopCat.singularChainComplexOver ℤ).obj (TopCat.of (EuclideanSpace ℝ (Fin (n + 1))))).d
      (n + 1) n).hom z.1 = (((TopCat.singularChainComplexOver ℤ).obj
        (TopCat.of (EuclideanSpace ℝ (Fin (n + 1))))).d (n + 1) n).hom w.1) :
    localDegree a z = localDegree a w := by
  have h0 : singularChainBoundary (EuclideanSpace ℝ (Fin (n + 1))) (n + 1) (z - w).1 = 0 := by
    rw [← d_int]
    exact (map_sub _ _ _).trans (sub_eq_zero.2 h)
  have : ContractibleSpace (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    (Homeomorph.Set.univ _).contractibleSpace
  obtain ⟨v, -, hv⟩ := exists_boundary_eq_of_contractibleSpace
    (S := (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    ((RelativeCyclesSanity.mem_subspaceChains_iff _).2 fun _ _ _ => trivial) h0
  rw [← sub_eq_zero, ← map_sub, localDegree_eq_zero_iff]
  refine Submodule.mem_sup_left ⟨v, ?_⟩
  rw [← hv, ← d_int]
  rfl

/-- A chain which misses a point misses the points near it. -/
theorem eventually_mem_subspaceChains {X : Type} [TopologicalSpace X] [T2Space X] {x : X} {k : ℕ}
    {c : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌ →₀ ℤ} (hc : c ∈ subspaceChains ℤ {x}ᶜ k) :
    ∀ᶠ y in 𝓝 x, c ∈ subspaceChains ℤ {y}ᶜ k := by
  simp only [RelativeCyclesSanity.mem_subspaceChains_iff] at hc ⊢
  refine (Filter.eventually_all_finset _).2 fun σ hσ => ?_
  have h : IsClosed (Set.range (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋k⦌) σ)) :=
    (isCompact_range (ContinuousMap.continuous _)).isClosed
  filter_upwards [h.isOpen_compl.mem_nhds fun ⟨t, ht⟩ => hc σ hσ t ht] with y hy t ht
  exact hy ⟨t, ht⟩

/-- The degree is locally constant in the point. -/
theorem eventually_localDegree_eq
    (z : relativeCycles ℤ ({a}ᶜ : Set (EuclideanSpace ℝ (Fin n))) n) :
    ∀ᶠ b in 𝓝 a, ∃ h : z.1 ∈ relativeCycles ℤ {b}ᶜ n,
      localDegree b ⟨z.1, h⟩ = localDegree a z := by
  obtain ⟨N, hN, -, σ, -, hσ⟩ := exists_nhds_isOrientationCycleAt_of_eqOn (π := id)
    (e := OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) (x := a) trivial fun _ _ => rfl
  obtain ⟨w, u, hu, hw⟩ :=
    (localDegree_eq_iff_homologousRel (hσ a (mem_of_mem_nhds hN)).1).1 (Eq.refl (localDegree a z))
  filter_upwards [hN, eventually_mem_subspaceChains hu,
    eventually_mem_subspaceChains (mem_relativeCycles_int.1 z.2)] with b hb hub hzb
  exact ⟨mem_relativeCycles_int.2 hzb,
    (localDegree_eq_iff_homologousRel (hσ b hb).1).2 ⟨w, u, hub, hw⟩⟩

/-- The class of a chain in the local homology group `H_n(ℝⁿ, ℝⁿ ∖ a)` of the library is its degree
times the class of an affine simplex around `a` whose edge vectors have positive determinant. -/
theorem relChainClass_eq_localDegree_zsmul (v : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
    (t : stdSimplex ℝ (Fin (n + 1))) (ht : ∀ k, 0 < t k) (hv : 0 < (edgeMatrix v).det)
    (z : relativeCycles ℤ ({∑ k, t k • v k}ᶜ : Set (EuclideanSpace ℝ (Fin n))) n) :
    relChainClass {∑ k, t k • v k}ᶜ n z.1 = localDegree (∑ k, t k • v k) z •
      relChainClass {∑ k, t k • v k}ᶜ n (Finsupp.single (affineSimplex v) (1 : ℤ)) := by
  rw [← relChainClass_zsmul (mem_relativeCycles_int.1 (affineSimplex_mem_relativeCycles ht hv.ne'))]
  exact relChainClass_eq_of_homologousRel (mem_relativeCycles_int.1 z.2)
    ((localDegree_eq_iff_homologousRel (isOrientationCycleAt_affineSimplex ht hv)).1 rfl)

end Published2.SingularHomology.LocalDegreeSanity

end
