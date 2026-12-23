/-
Tests for the simplicial volume of a manifold with boundary.
-/
import Canon.TopManifold.SimplicialVolume
import Canon.TopManifold.RelativeFundamentalClass.Sanity
import Canon.Lemmas.TopManifold.IntervalCycle
import Canon.Lemmas.TopManifold.CircleCycle

/-!
# Tests for `TopManifold.simplicialVolume`

The norm of chains relative to a subset `B`:

* the chain `r σ` of a singular simplex has norm `|r|`, or `0` when `σ` lies in `B`, and the
  chain `a σ + b τ` of two different simplices which do not lie in `B` has norm `|a| + |b|`
  (`relativeChainNorm_smul_ofSimplex`, `relativeChainNorm_smul_ofSimplex_of_not_mem`,
  `relativeChainNorm_smul_ofSimplex_of_mem`,
  `relativeChainNorm_smul_ofSimplex_add_smul_ofSimplex`);
* relative to the empty set it is the sum of the absolute values of all the coefficients
  (`relativeChainNorm_empty`);
* it is a seminorm (`relativeChainNorm_nonneg`, `relativeChainNorm_add_le`,
  `relativeChainNorm_smul`) which does not see the chains of `B`, so it is a function of the
  relative chain (`relativeChainNorm_add_inclusionChainMap`,
  `relativeChainNorm_eq_of_toRelativeChainComplex_eq`).

The norm of classes of `H_k(A, B; ℝ)`:

* the class of the chain of a singular simplex is the class of the simplex
  (`relativeHomology.ofChain_ofSimplex`);
* it is the greatest lower bound of the norms of the relative cycles in the class
  (`relativeHomology.gromovNorm_le`, `relativeHomology.le_gromovNorm`);
* it is a seminorm (`relativeHomology.gromovNorm_nonneg`, `relativeHomology.gromovNorm_zero`,
  `relativeHomology.gromovNorm_smul`, `relativeHomology.gromovNorm_add_le`);
* the class of the identity simplex of the unit interval, modulo the end points, has norm `1`
  (`gromovNorm_ofChain_unitIntervalSimplex`).

The simplicial volume:

* it is not negative, and does not change when the orientation is reversed
  (`simplicialVolume_nonneg`, `simplicialVolume_eq_of_neg`);
* when the relative fundamental class is unique, as on a compact manifold, it is the norm of
  this class with real coefficients (`simplicialVolume_eq_gromovNorm`), and when there is none
  it is `0` (`simplicialVolume_eq_zero_of_forall_not`, `simplicialVolume_halfSpace`);
* the identity simplex of the unit interval is a fundamental cycle, and the simplicial volume
  of the unit interval is `1` for both orientations
  (`isCycleModulo_unitIntervalSimplex`, `exists_isRelativeFundamentalClass_unitIntervalSimplex`,
  `isRelativeFundamentalClass_ofChain_unitIntervalSimplex_or_neg`,
  `simplicialVolume_unitInterval`);
* real and integral coefficients differ on the circle `ℝ / ℤ`: the circle has orientations, and
  for each of them the loop which winds once, or its negative, is a fundamental cycle
  (`manifoldBoundary_unitAddCircle`, `exists_rOrientation_isRelativeFundamentalClass_circleChain`,
  `exists_isRelativeFundamentalClass_circleChain`); every integral fundamental cycle has norm at
  least `1` (`one_le_relativeChainNorm_changeCoeff_of_isRelativeFundamentalClass`); but the real
  class of the loop is also the class of `1 / k` times the loop which winds `k` times, so its
  norm is `0` and the simplicial volume of the circle is `0` for every orientation
  (`gromovNorm_ofChain_circleChain`, `simplicialVolume_unitAddCircle`).
-/

namespace AlgebraicTopology

open CategoryTheory Opposite Simplicial Set

universe u v

variable {X : Type u} [TopologicalSpace X] (A B : Set X) (h : B ⊆ A) (k : ℕ)

section ChainNorm

open Classical in
/-- The relative norm as a sum over any finite set of simplices which contains the support. -/
theorem relativeChainNorm_eq_sum (c : (singularChainComplexB ℝ A).X k)
    (s : Finset ((TopCat.toSSet.obj (TopCat.of A)) _⦋k⦌))
    (hs : (singularChainLinearEquivFinsupp ℝ A k c).support ⊆ s) :
    relativeChainNorm A B k c = ∑ σ ∈ s,
      if ∀ t, ((TopCat.toSSetObjEquiv (TopCat.of A) (op ⦋k⦌) σ t : A) : X) ∈ B then 0
      else |singularChainLinearEquivFinsupp ℝ A k c σ| :=
  Finsupp.sum_of_support_subset _ hs _ fun σ _ => by simp

/-- The relative norm of a chain is not negative. -/
theorem relativeChainNorm_nonneg (c : (singularChainComplexB ℝ A).X k) :
    0 ≤ relativeChainNorm A B k c := by
  classical
  rw [relativeChainNorm_eq_sum A B k c _ subset_rfl]
  refine Finset.sum_nonneg fun σ _ => ?_
  split_ifs
  · exact le_rfl
  · exact abs_nonneg _

/-- The relative norm of the zero chain is zero. -/
theorem relativeChainNorm_zero : relativeChainNorm A B k 0 = 0 := by
  classical
  rw [relativeChainNorm_eq_sum A B k 0 ∅ (by rw [map_zero, Finsupp.support_zero])]
  rfl

/-- The relative norm of a sum is at most the sum of the relative norms. -/
theorem relativeChainNorm_add_le (c c' : (singularChainComplexB ℝ A).X k) :
    relativeChainNorm A B k (c + c') ≤ relativeChainNorm A B k c + relativeChainNorm A B k c' := by
  classical
  rw [relativeChainNorm_eq_sum A B k (c + c')
      ((singularChainLinearEquivFinsupp ℝ A k c).support ∪
        (singularChainLinearEquivFinsupp ℝ A k c').support)
      (by rw [map_add]; exact Finsupp.support_add),
    relativeChainNorm_eq_sum A B k c _ Finset.subset_union_left,
    relativeChainNorm_eq_sum A B k c' _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun σ _ => ?_
  split_ifs
  · rw [add_zero]
  · rw [map_add, Finsupp.add_apply]
    exact abs_add_le _ _

/-- The relative norm of a multiple `r c` of a chain is `|r|` times the relative norm of `c`. -/
theorem relativeChainNorm_smul (r : ℝ) (c : (singularChainComplexB ℝ A).X k) :
    relativeChainNorm A B k (r • c) = |r| * relativeChainNorm A B k c := by
  classical
  rw [relativeChainNorm_eq_sum A B k (r • c) (singularChainLinearEquivFinsupp ℝ A k c).support
      (by rw [map_smul]; exact Finsupp.support_smul),
    relativeChainNorm_eq_sum A B k c _ subset_rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs
  · rw [mul_zero]
  · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul]

/-- The relative norm of the negative of a chain is the relative norm of the chain. -/
theorem relativeChainNorm_neg (c : (singularChainComplexB ℝ A).X k) :
    relativeChainNorm A B k (-c) = relativeChainNorm A B k c := by
  rw [← neg_one_smul ℝ c, relativeChainNorm_smul, abs_neg, abs_one, one_mul]

open Classical in
/-- The norm relative to `B` of the chain `r σ` of a singular simplex `σ` with a real
coefficient `r` is `0` when `σ` lies in `B`, and `|r|` when it does not. -/
theorem relativeChainNorm_smul_ofSimplex (r : ℝ) (s : C(stdSimplex ℝ (Fin (k + 1)), A)) :
    relativeChainNorm A B k (r • singularChainComplexB.ofSimplex ℝ k s) =
      if ∀ t, ((s t : A) : X) ∈ B then 0 else |r| := by
  unfold relativeChainNorm
  rw [map_smul, singularChainLinearEquivFinsupp_ofSimplex, Finsupp.smul_single, smul_eq_mul,
    mul_one, Finsupp.sum_single_index (by simp), Equiv.apply_symm_apply]

/-- **Value.**  The norm relative to `B` of the chain `r σ` of a singular simplex `σ` which does
not lie in `B` is `|r|`. -/
theorem relativeChainNorm_smul_ofSimplex_of_not_mem (r : ℝ)
    (s : C(stdSimplex ℝ (Fin (k + 1)), A)) (hs : ¬ ∀ t, ((s t : A) : X) ∈ B) :
    relativeChainNorm A B k (r • singularChainComplexB.ofSimplex ℝ k s) = |r| := by
  classical
  rw [relativeChainNorm_smul_ofSimplex, if_neg hs]

/-- **Value.**  The norm relative to `B` of the chain `r σ` of a singular simplex `σ` which lies
in `B` is `0`. -/
theorem relativeChainNorm_smul_ofSimplex_of_mem (r : ℝ)
    (s : C(stdSimplex ℝ (Fin (k + 1)), A)) (hs : ∀ t, ((s t : A) : X) ∈ B) :
    relativeChainNorm A B k (r • singularChainComplexB.ofSimplex ℝ k s) = 0 := by
  classical
  rw [relativeChainNorm_smul_ofSimplex, if_pos hs]

open Classical in
/-- The norm relative to `B` of the chain `a σ + b τ` of two different singular simplices which
do not lie in `B` is `|a| + |b|`. -/
theorem relativeChainNorm_smul_ofSimplex_add_smul_ofSimplex (a b : ℝ)
    (s s' : C(stdSimplex ℝ (Fin (k + 1)), A)) (hne : s ≠ s')
    (hs : ¬ ∀ t, ((s t : A) : X) ∈ B) (hs' : ¬ ∀ t, ((s' t : A) : X) ∈ B) :
    relativeChainNorm A B k (a • singularChainComplexB.ofSimplex ℝ k s +
      b • singularChainComplexB.ofSimplex ℝ k s') = |a| + |b| := by
  have hσ : (TopCat.toSSetObjEquiv (TopCat.of A) (op ⦋k⦌)).symm s ≠
      (TopCat.toSSetObjEquiv (TopCat.of A) (op ⦋k⦌)).symm s' :=
    fun e => hne ((Equiv.symm _).injective e)
  have hc : singularChainLinearEquivFinsupp ℝ A k (a • singularChainComplexB.ofSimplex ℝ k s +
      b • singularChainComplexB.ofSimplex ℝ k s') =
      Finsupp.single ((TopCat.toSSetObjEquiv (TopCat.of A) (op ⦋k⦌)).symm s) a +
        Finsupp.single ((TopCat.toSSetObjEquiv (TopCat.of A) (op ⦋k⦌)).symm s') b := by
    rw [map_add, map_smul, map_smul, singularChainLinearEquivFinsupp_ofSimplex,
      singularChainLinearEquivFinsupp_ofSimplex, Finsupp.smul_single, Finsupp.smul_single,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  rw [relativeChainNorm_eq_sum A B k _
    {(TopCat.toSSetObjEquiv (TopCat.of A) (op ⦋k⦌)).symm s,
      (TopCat.toSSetObjEquiv (TopCat.of A) (op ⦋k⦌)).symm s'} (by
      rw [hc]
      refine Finsupp.support_add.trans (Finset.union_subset
        (Finsupp.support_single_subset.trans ?_) (Finsupp.support_single_subset.trans ?_))
      · exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)
      · exact Finset.singleton_subset_iff.2
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
    Finset.sum_pair hσ, hc, Equiv.apply_symm_apply, Equiv.apply_symm_apply, if_neg hs, if_neg hs',
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hσ, Finsupp.single_eq_of_ne hσ.symm, add_zero, zero_add]

/-- Relative to the empty set the norm of a chain `∑ r_σ σ` is the sum of the absolute values
`|r_σ|` of all its coefficients. -/
theorem relativeChainNorm_empty (c : (singularChainComplexB ℝ A).X k) :
    relativeChainNorm A ∅ k c = (singularChainLinearEquivFinsupp ℝ A k c).sum fun _ r => |r| := by
  unfold relativeChainNorm
  refine Finsupp.sum_congr fun σ _ => if_neg fun hσ => ?_
  exact hσ (stdSimplex.vertex 0)

/-- The relative norm does not change when a chain of `B` is added. -/
theorem relativeChainNorm_add_inclusionChainMap (c : (singularChainComplexB ℝ A).X k)
    (b : (singularChainComplexB ℝ B).X k) :
    relativeChainNorm A B k (c + ((inclusionChainMap ℝ A B h).f k).hom b) =
      relativeChainNorm A B k c := by
  classical
  rw [relativeChainNorm_eq_sum A B k (c + ((inclusionChainMap ℝ A B h).f k).hom b)
      ((singularChainLinearEquivFinsupp ℝ A k c).support ∪
        (singularChainLinearEquivFinsupp ℝ A k (((inclusionChainMap ℝ A B h).f k).hom b)).support)
      (by rw [map_add]; exact Finsupp.support_add),
    relativeChainNorm_eq_sum A B k c _ Finset.subset_union_left]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs with hσ
  · rfl
  · have h0 : singularChainLinearEquivFinsupp ℝ A k (((inclusionChainMap ℝ A B h).f k).hom b) σ =
        0 := by
      by_contra hne
      exact hσ (forall_mem_of_mem_support_inclusionChainMap ℝ k A B h b σ
        (Finsupp.mem_support_iff.2 hne))
    rw [map_add, Finsupp.add_apply, h0, add_zero]

/-- The relative norm only depends on the relative chain: two chains of `A` with the same image
in the relative chains have the same relative norm. -/
theorem relativeChainNorm_eq_of_toRelativeChainComplex_eq (c c' : (singularChainComplexB ℝ A).X k)
    (hcc' : ((toRelativeChainComplex ℝ A B h).f k).hom c =
      ((toRelativeChainComplex ℝ A B h).f k).hom c') :
    relativeChainNorm A B k c = relativeChainNorm A B k c' := by
  have hk : c - c' ∈ LinearMap.ker ((toRelativeChainComplex ℝ A B h).f k).hom := by
    rw [LinearMap.mem_ker, map_sub, hcc', sub_self]
  rw [← range_inclusionChainMap_f] at hk
  obtain ⟨b, hb⟩ := hk
  rw [← relativeChainNorm_add_inclusionChainMap A B h k c' b, hb]
  congr 1
  abel

end ChainNorm

section ClassNorm

/-- The class of the chain of a singular simplex of `A` is the class of the simplex in
`H_k(A, B; R)`, which is zero when a face of the simplex does not lie in `B`. -/
theorem relativeHomology.ofChain_ofSimplex (R : Type v) [CommRing R]
    (s : C(stdSimplex ℝ (Fin (k + 1)), X)) (hs : ∀ t, s t ∈ A) :
    relativeHomology.ofChain R A B h k
        (singularChainComplexB.ofSimplex R k (corestrict s A hs)) =
      relativeHomology.ofSimplex R A B h k s :=
  (relativeHomology.ofSimplex_of_mem R A B h k s hs).symm

/-- The norm of a class of `H_k(A, B; ℝ)` is not negative. -/
theorem relativeHomology.gromovNorm_nonneg (γ : relativeHomology ℝ A B h k) :
    0 ≤ relativeHomology.gromovNorm A B h k γ := by
  refine Real.sInf_nonneg ?_
  rintro r ⟨c, -, -, rfl⟩
  exact relativeChainNorm_nonneg A B k c

/-- The norm of the class of a relative cycle is at most the relative norm of the cycle. -/
theorem relativeHomology.gromovNorm_le (c : (singularChainComplexB ℝ A).X k)
    (hc : IsCycleModulo ℝ A B h k c) :
    relativeHomology.gromovNorm A B h k (relativeHomology.ofChain ℝ A B h k c) ≤
      relativeChainNorm A B k c := by
  refine csInf_le ⟨0, ?_⟩ ⟨c, hc, rfl, rfl⟩
  rintro r ⟨c', -, -, rfl⟩
  exact relativeChainNorm_nonneg A B k c'

/-- A lower bound for the relative norms of the relative cycles in a class is a lower bound for
the norm of the class. -/
theorem relativeHomology.le_gromovNorm (γ : relativeHomology ℝ A B h k) (m : ℝ)
    (hm : ∀ c : (singularChainComplexB ℝ A).X k, IsCycleModulo ℝ A B h k c →
      relativeHomology.ofChain ℝ A B h k c = γ → m ≤ relativeChainNorm A B k c) :
    m ≤ relativeHomology.gromovNorm A B h k γ := by
  obtain ⟨c, hc, hcγ⟩ := relativeHomology.exists_cycleClass_toRelativeChainComplex h ℝ γ
  refine le_csInf ⟨_, c, hc, hcγ, rfl⟩ ?_
  rintro r ⟨c', hc', hc'γ, rfl⟩
  exact hm c' hc' hc'γ

/-- The norm of the zero class is zero. -/
theorem relativeHomology.gromovNorm_zero :
    relativeHomology.gromovNorm A B h k (0 : relativeHomology ℝ A B h k) = 0 := by
  refine le_antisymm ?_ (relativeHomology.gromovNorm_nonneg A B h k 0)
  have h0 : relativeHomology.ofChain ℝ A B h k 0 = 0 := by
    unfold relativeHomology.ofChain
    rw [map_zero]
    exact cycleClass_zero ℝ k
  have h1 := relativeHomology.gromovNorm_le A B h k 0 (by
    unfold IsCycleModulo
    rw [map_zero]
    exact IsCycle.zero ℝ k)
  rwa [h0, relativeChainNorm_zero] at h1

/-- The norm of a multiple `r γ` of a class is `|r|` times the norm of `γ`. -/
theorem relativeHomology.gromovNorm_smul (r : ℝ) (γ : relativeHomology ℝ A B h k) :
    relativeHomology.gromovNorm A B h k (r • γ) = |r| * relativeHomology.gromovNorm A B h k γ := by
  have key : ∀ (s : ℝ) (δ : relativeHomology ℝ A B h k),
      relativeHomology.gromovNorm A B h k (s • δ) ≤
        |s| * relativeHomology.gromovNorm A B h k δ := by
    intro s δ
    rcases eq_or_ne s 0 with rfl | hs
    · rw [zero_smul, relativeHomology.gromovNorm_zero, abs_zero, zero_mul]
    · rw [← div_le_iff₀' (abs_pos.2 hs)]
      refine relativeHomology.le_gromovNorm A B h k δ _ fun c hc hcδ => ?_
      rw [div_le_iff₀' (abs_pos.2 hs), ← relativeChainNorm_smul, ← hcδ]
      have e : s • relativeHomology.ofChain ℝ A B h k c =
          relativeHomology.ofChain ℝ A B h k (s • c) := by
        unfold relativeHomology.ofChain
        rw [map_smul]
        exact (cycleClass_smul ℝ k s _ hc).symm
      rw [e]
      refine relativeHomology.gromovNorm_le A B h k (s • c) ?_
      unfold IsCycleModulo
      rw [map_smul]
      exact IsCycle.smul ℝ k s hc
  refine le_antisymm (key r γ) ?_
  rcases eq_or_ne r 0 with rfl | hr
  · rw [abs_zero, zero_mul]
    exact relativeHomology.gromovNorm_nonneg A B h k _
  · have h1 := key r⁻¹ (r • γ)
    rw [smul_smul, inv_mul_cancel₀ hr, one_smul, abs_inv] at h1
    calc |r| * relativeHomology.gromovNorm A B h k γ
        ≤ |r| * (|r|⁻¹ * relativeHomology.gromovNorm A B h k (r • γ)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg r)
      _ = relativeHomology.gromovNorm A B h k (r • γ) := by
          rw [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.2 hr), one_mul]

/-- The norm of the negative of a class is the norm of the class. -/
theorem relativeHomology.gromovNorm_neg (γ : relativeHomology ℝ A B h k) :
    relativeHomology.gromovNorm A B h k (-γ) = relativeHomology.gromovNorm A B h k γ := by
  rw [← neg_one_smul ℝ γ, relativeHomology.gromovNorm_smul, abs_neg, abs_one, one_mul]

/-- The norm of a sum of two classes is at most the sum of their norms. -/
theorem relativeHomology.gromovNorm_add_le (γ γ' : relativeHomology ℝ A B h k) :
    relativeHomology.gromovNorm A B h k (γ + γ') ≤
      relativeHomology.gromovNorm A B h k γ + relativeHomology.gromovNorm A B h k γ' := by
  have key : ∀ c c' : (singularChainComplexB ℝ A).X k, IsCycleModulo ℝ A B h k c →
      relativeHomology.ofChain ℝ A B h k c = γ → IsCycleModulo ℝ A B h k c' →
      relativeHomology.ofChain ℝ A B h k c' = γ' →
      relativeHomology.gromovNorm A B h k (γ + γ') ≤
        relativeChainNorm A B k c + relativeChainNorm A B k c' := by
    intro c c' hc hcγ hc' hcγ'
    have e : relativeHomology.ofChain ℝ A B h k (c + c') = γ + γ' := by
      rw [← hcγ, ← hcγ']
      unfold relativeHomology.ofChain
      rw [map_add]
      exact cycleClass_add ℝ k _ _ hc hc'
    have hcc' : IsCycleModulo ℝ A B h k (c + c') := by
      unfold IsCycleModulo
      rw [map_add]
      exact IsCycle.add ℝ k hc hc'
    rw [← e]
    exact (relativeHomology.gromovNorm_le A B h k (c + c') hcc').trans
      (relativeChainNorm_add_le A B k c c')
  rw [← sub_le_iff_le_add']
  refine relativeHomology.le_gromovNorm A B h k γ' _ fun c' hc' hcγ' => ?_
  rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
  refine relativeHomology.le_gromovNorm A B h k γ _ fun c hc hcγ => ?_
  rw [sub_le_iff_le_add]
  exact key c c' hc hcγ hc' hcγ'

end ClassNorm

end AlgebraicTopology

namespace TopManifold

open AlgebraicTopology CategoryTheory Opposite Simplicial Set

universe u

/-- The identity simplex of the unit interval does not lie in the end points. -/
theorem not_forall_unitIntervalSimplex_mem_boundary :
    ¬ ∀ t, ((corestrict unitIntervalSimplex univ (fun _ => mem_univ _) t :
      (univ : Set unitInterval)) : unitInterval) ∈ manifoldBoundary 1 unitInterval := by
  intro hall
  obtain ⟨t, ht⟩ := stdSimplexHomeomorphUnitInterval.surjective ⟨1 / 2, by norm_num, by norm_num⟩
  refine half_mem_compl_boundary_unitInterval ?_
  rw [← ht]
  exact hall t

/-- **The norm of the identity simplex.**  The class in `H_1(I, ∂I; ℝ)` of the identity simplex
of the unit interval has norm `1`. -/
theorem gromovNorm_ofChain_unitIntervalSimplex :
    relativeHomology.gromovNorm (univ : Set unitInterval) (manifoldBoundary 1 unitInterval)
      (subset_univ _) 1
      (relativeHomology.ofChain ℝ univ (manifoldBoundary 1 unitInterval) (subset_univ _) 1
        (singularChainComplexB.ofSimplex ℝ 1
          (corestrict unitIntervalSimplex univ fun _ => mem_univ _))) = 1 := by
  refine le_antisymm ?_ (relativeHomology.le_gromovNorm _ _ _ _ _ 1 fun c hc hcγ =>
    one_le_sum_abs_of_cycleClass_eq_unitIntervalSimplex c hc hcγ)
  have h1 := relativeHomology.gromovNorm_le univ (manifoldBoundary 1 unitInterval)
    (subset_univ _) 1 _ (isCycle_unitIntervalSimplex ℝ)
  have h2 := relativeChainNorm_smul_ofSimplex univ (manifoldBoundary 1 unitInterval) 1 1
    (corestrict unitIntervalSimplex univ fun _ => mem_univ _)
  rw [one_smul, if_neg not_forall_unitIntervalSimplex_mem_boundary, abs_one] at h2
  exact h1.trans_eq h2

/-- **Example.**  The chain of the identity simplex of the unit interval, with coefficients in
any ring, is a cycle modulo the end points. -/
theorem isCycleModulo_unitIntervalSimplex (R : Type) [CommRing R] :
    IsCycleModulo R univ (manifoldBoundary 1 unitInterval) (subset_univ _) 1
      (singularChainComplexB.ofSimplex R 1
        (corestrict unitIntervalSimplex univ fun _ => mem_univ _)) :=
  isCycle_unitIntervalSimplex R

/-- **Example.**  The identity simplex of the unit interval is a fundamental cycle: for one
orientation of the interior of the interval, the class of its integral chain is the relative
fundamental class. -/
theorem exists_isRelativeFundamentalClass_unitIntervalSimplex :
    ∃ μ : ROrientation ℤ 1 ↥(manifoldBoundary 1 unitInterval)ᶜ, IsRelativeFundamentalClass μ
      (relativeHomology.ofChain ℤ univ (manifoldBoundary 1 unitInterval) (subset_univ _) 1
        (singularChainComplexB.ofSimplex ℤ 1
          (corestrict unitIntervalSimplex univ fun _ => mem_univ _))) := by
  have hz₀ : relativeHomology.ofSimplex ℤ (univ : Set unitInterval)
      (manifoldBoundary 1 unitInterval) (subset_univ _) 1 unitIntervalSimplex =
      relativeHomology.ofChain ℤ univ (manifoldBoundary 1 unitInterval) (subset_univ _) 1
        (singularChainComplexB.ofSimplex ℤ 1
          (corestrict unitIntervalSimplex univ fun _ => mem_univ _)) :=
    relativeHomology.ofSimplex_of_mem ℤ univ _ (subset_univ _) 1 unitIntervalSimplex
      fun _ => mem_univ _
  obtain ⟨μ, hμ⟩ := exists_rOrientation_unitInterval_of_span_eq_top ℤ _
    (span_ofSimplex_unitIntervalSimplex ℤ)
  exact ⟨μ, fun x => hz₀ ▸ (hμ x).symm⟩

section General

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

/-- The simplicial volume is not negative. -/
theorem simplicialVolume_nonneg (μ : ROrientation ℤ n ↥(manifoldBoundary n M)ᶜ) :
    0 ≤ simplicialVolume μ := by
  refine Real.sInf_nonneg ?_
  rintro r ⟨c₀, -, -, rfl⟩
  exact relativeHomology.gromovNorm_nonneg _ _ _ _ _

/-- **Default.**  When no class is a relative fundamental class for the orientation, the
simplicial volume is `0`. -/
theorem simplicialVolume_eq_zero_of_forall_not (μ : ROrientation ℤ n ↥(manifoldBoundary n M)ᶜ)
    (hμ : ∀ z, ¬ IsRelativeFundamentalClass μ z) : simplicialVolume μ = 0 := by
  unfold simplicialVolume
  convert Real.sInf_empty
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro r ⟨c₀, -, hc₀, -⟩
  exact hμ _ hc₀

/-- Reading an integral chain that is a cycle modulo `B` with real coefficients gives a real
chain that is a cycle modulo `B`, and its class only depends on the integral class. -/
theorem ofChain_changeCoeff_eq_of_ofChain_eq {X : Type u} [TopologicalSpace X] (A B : Set X)
    (h : B ⊆ A) (k : ℕ) (c c' : (singularChainComplexB ℤ A).X k)
    (hc : IsCycleModulo ℤ A B h k c) (hc' : IsCycleModulo ℤ A B h k c')
    (hcc' : relativeHomology.ofChain ℤ A B h k c = relativeHomology.ofChain ℤ A B h k c') :
    relativeHomology.ofChain ℝ A B h k
        (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) A k c) =
      relativeHomology.ofChain ℝ A B h k
        (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) A k c') := by
  have e := relativeHomology.changeCoeff_cycleClass (Int.castRingHom ℝ) h c hc
  have e' := relativeHomology.changeCoeff_cycleClass (Int.castRingHom ℝ) h c' hc'
  unfold relativeHomology.ofChain at hcc' ⊢
  rw [← e, ← e', hcc']

/-- **The simplicial volume as the norm of the fundamental class.**  If the integral chain
`c₀`, a cycle modulo the boundary, represents the only relative fundamental class for the
orientation `μ`, then the simplicial volume is the norm of the class of `c₀` with real
coefficients. -/
theorem simplicialVolume_eq_gromovNorm (μ : ROrientation ℤ n ↥(manifoldBoundary n M)ᶜ)
    (c₀ : (singularChainComplexB ℤ (univ : Set M)).X n)
    (hc₀ : IsCycleModulo ℤ univ (manifoldBoundary n M) (subset_univ _) n c₀)
    (hz : IsRelativeFundamentalClass μ
      (relativeHomology.ofChain ℤ univ (manifoldBoundary n M) (subset_univ _) n c₀))
    (huniq : ∀ z, IsRelativeFundamentalClass μ z →
      z = relativeHomology.ofChain ℤ univ (manifoldBoundary n M) (subset_univ _) n c₀) :
    simplicialVolume μ =
      relativeHomology.gromovNorm univ (manifoldBoundary n M) (subset_univ _) n
        (relativeHomology.ofChain ℝ univ (manifoldBoundary n M) (subset_univ _) n
          (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) n c₀)) := by
  have hset : {r | ∃ c : (singularChainComplexB ℤ (univ : Set M)).X n,
      IsCycleModulo ℤ univ (manifoldBoundary n M) (subset_univ _) n c ∧
      IsRelativeFundamentalClass μ
        (relativeHomology.ofChain ℤ univ (manifoldBoundary n M) (subset_univ _) n c) ∧
      relativeHomology.gromovNorm univ (manifoldBoundary n M) (subset_univ _) n
        (relativeHomology.ofChain ℝ univ (manifoldBoundary n M) (subset_univ _) n
          (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) n c)) = r} =
      {relativeHomology.gromovNorm univ (manifoldBoundary n M) (subset_univ _) n
        (relativeHomology.ofChain ℝ univ (manifoldBoundary n M) (subset_univ _) n
          (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) n c₀))} := by
    ext r
    constructor
    · rintro ⟨c, hc, hcz, rfl⟩
      rw [mem_singleton_iff, ofChain_changeCoeff_eq_of_ofChain_eq univ (manifoldBoundary n M)
        (subset_univ _) n c c₀ hc hc₀ (huniq _ hcz)]
    · rintro rfl
      exact ⟨c₀, hc₀, hz, rfl⟩
  unfold simplicialVolume
  rw [hset, csInf_singleton]

/-- **Reversing the orientation.**  Two orientations of the interior which are opposite at every
point give the same simplicial volume. -/
theorem simplicialVolume_eq_of_neg {μ ν : ROrientation ℤ n ↥(manifoldBoundary n M)ᶜ}
    (hν : ∀ x, (ν.toFun x).val = -(μ.toFun x).val) : simplicialVolume ν = simplicialVolume μ := by
  have key : ∀ {μ ν : ROrientation ℤ n ↥(manifoldBoundary n M)ᶜ},
      (∀ x, (ν.toFun x).val = -(μ.toFun x).val) → ∀ r,
      (∃ c : (singularChainComplexB ℤ (univ : Set M)).X n,
        IsCycleModulo ℤ univ (manifoldBoundary n M) (subset_univ _) n c ∧
        IsRelativeFundamentalClass μ
          (relativeHomology.ofChain ℤ univ (manifoldBoundary n M) (subset_univ _) n c) ∧
        relativeHomology.gromovNorm univ (manifoldBoundary n M) (subset_univ _) n
          (relativeHomology.ofChain ℝ univ (manifoldBoundary n M) (subset_univ _) n
            (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) n c)) = r) →
      ∃ c : (singularChainComplexB ℤ (univ : Set M)).X n,
        IsCycleModulo ℤ univ (manifoldBoundary n M) (subset_univ _) n c ∧
        IsRelativeFundamentalClass ν
          (relativeHomology.ofChain ℤ univ (manifoldBoundary n M) (subset_univ _) n c) ∧
        relativeHomology.gromovNorm univ (manifoldBoundary n M) (subset_univ _) n
          (relativeHomology.ofChain ℝ univ (manifoldBoundary n M) (subset_univ _) n
            (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) n c)) = r := by
    rintro μ ν hν r ⟨c, hc, hcz, rfl⟩
    have hneg : IsCycleModulo ℤ univ (manifoldBoundary n M) (subset_univ _) n (-c) := by
      unfold IsCycleModulo
      rw [map_neg]
      exact IsCycle.neg ℤ n hc
    have e1 : relativeHomology.ofChain ℤ univ (manifoldBoundary n M) (subset_univ _) n (-c) =
        -relativeHomology.ofChain ℤ univ (manifoldBoundary n M) (subset_univ _) n c := by
      unfold relativeHomology.ofChain
      rw [map_neg]
      exact cycleClass_neg ℤ n _ hc
    have hcR : IsCycleModulo ℝ univ (manifoldBoundary n M) (subset_univ _) n
        (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) n c) := by
      unfold IsCycleModulo
      rw [← relativeChainComplex.changeCoeff_toRelativeChainComplex]
      exact IsCycle.map_addMonoidHom _
        (fun _ x => relativeChainComplex.changeCoeff_d (Int.castRingHom ℝ) (subset_univ _) x) hc
    have e2 : relativeHomology.ofChain ℝ univ (manifoldBoundary n M) (subset_univ _) n
          (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) n (-c)) =
        -relativeHomology.ofChain ℝ univ (manifoldBoundary n M) (subset_univ _) n
          (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) n c) := by
      unfold relativeHomology.ofChain
      rw [map_neg, map_neg]
      exact cycleClass_neg ℝ n _ hcR
    refine ⟨-c, hneg, ?_, ?_⟩
    · rw [e1]
      intro x
      rw [map_neg, hcz x, hν x, map_neg]
    · rw [e2, relativeHomology.gromovNorm_neg]
  unfold simplicialVolume
  congr 1
  ext r
  exact ⟨key (μ := ν) (ν := μ) (fun x => by rw [hν x, neg_neg]) r, key hν r⟩

end General

/-- **Default.**  The closed half-space, which is not compact, has no relative fundamental
class, and its simplicial volume in the sense of the definition is `0`. -/
theorem simplicialVolume_halfSpace {n : ℕ} [NeZero n]
    (μ : ROrientation ℤ n ↥(manifoldBoundary n (EuclideanHalfSpace n))ᶜ) : simplicialVolume μ = 0 :=
  simplicialVolume_eq_zero_of_forall_not μ (not_isRelativeFundamentalClass_halfSpace μ)

/-- **Example.**  For every orientation of the interior of the unit interval, the relative
fundamental class is the class of the integral chain of the identity simplex or of its
negative. -/
theorem isRelativeFundamentalClass_ofChain_unitIntervalSimplex_or_neg
    (μ : ROrientation ℤ 1 ↥(manifoldBoundary 1 unitInterval)ᶜ) :
    IsRelativeFundamentalClass μ
        (relativeHomology.ofChain ℤ univ (manifoldBoundary 1 unitInterval) (subset_univ _) 1
          (singularChainComplexB.ofSimplex ℤ 1
            (corestrict unitIntervalSimplex univ fun _ => mem_univ _))) ∨
      IsRelativeFundamentalClass μ
        (relativeHomology.ofChain ℤ univ (manifoldBoundary 1 unitInterval) (subset_univ _) 1
          (-singularChainComplexB.ofSimplex ℤ 1
            (corestrict unitIntervalSimplex univ fun _ => mem_univ _))) := by
  obtain ⟨z, hzspan, hz⟩ := exists_class_unitInterval ℤ μ
  obtain ⟨z', hz'⟩ := relativeHomology.exists_bijective_smul_unitInterval ℤ boundary_unitInterval
  have h₀ := (span_singleton_eq_top_iff_bijective_smul hz' _).1
    (span_ofSimplex_unitIntervalSimplex ℤ)
  obtain ⟨u, hu⟩ := (span_singleton_eq_top_iff_exists_units_smul h₀ z).1 hzspan
  have hz₀ : relativeHomology.ofSimplex ℤ (univ : Set unitInterval) (boundary 1 unitInterval)
      (subset_univ _) 1 unitIntervalSimplex =
      relativeHomology.ofChain ℤ univ (boundary 1 unitInterval) (subset_univ _) 1
        (singularChainComplexB.ofSimplex ℤ 1
          (corestrict unitIntervalSimplex univ fun _ => mem_univ _)) :=
    relativeHomology.ofSimplex_of_mem ℤ univ _ (subset_univ _) 1 unitIntervalSimplex
      fun _ => mem_univ _
  rcases Int.units_eq_one_or u with rfl | rfl
  · refine Or.inl ?_
    have hz₁ : z = relativeHomology.ofChain ℤ univ (boundary 1 unitInterval) (subset_univ _) 1
        (singularChainComplexB.ofSimplex ℤ 1
          (corestrict unitIntervalSimplex univ fun _ => mem_univ _)) := by
      rw [hu, Units.val_one, ← hz₀]
      exact @one_smul ℤ _ _ Module.toDistribMulAction.toMulAction _
    subst hz₁
    exact fun x => hz x
  · refine Or.inr ?_
    have e : relativeHomology.ofChain ℤ (univ : Set unitInterval) (boundary 1 unitInterval)
          (subset_univ _) 1
          (-singularChainComplexB.ofSimplex ℤ 1
            (corestrict unitIntervalSimplex univ fun _ => mem_univ _)) =
        -relativeHomology.ofChain ℤ univ (boundary 1 unitInterval) (subset_univ _) 1
          (singularChainComplexB.ofSimplex ℤ 1
            (corestrict unitIntervalSimplex univ fun _ => mem_univ _)) := by
      unfold relativeHomology.ofChain
      rw [map_neg]
      exact cycleClass_neg ℤ 1 _ (isCycle_unitIntervalSimplex ℤ)
    have hz₁ : z = relativeHomology.ofChain ℤ univ (boundary 1 unitInterval) (subset_univ _) 1
        (-singularChainComplexB.ofSimplex ℤ 1
          (corestrict unitIntervalSimplex univ fun _ => mem_univ _)) := by
      rw [hu, Units.val_neg, Units.val_one, neg_one_smul ℤ, hz₀, e]
    subst hz₁
    exact fun x => hz x

/-- **The simplicial volume of the unit interval.**  For every orientation of the interior of
the unit interval, the simplicial volume of the interval with its two end points as boundary
is `1`. -/
theorem simplicialVolume_unitInterval (μ : ROrientation ℤ 1 ↥(manifoldBoundary 1 unitInterval)ᶜ) :
    simplicialVolume μ = 1 := by
  have huniq : ∀ {z w}, IsRelativeFundamentalClass μ z → IsRelativeFundamentalClass μ w →
      w = z := fun {z w} hz hw =>
    (bijective_map_id_unitInterval ℤ ⟨_, half_mem_compl_boundary_unitInterval⟩ 1).1
      ((hw _).trans (hz _).symm)
  rcases isRelativeFundamentalClass_ofChain_unitIntervalSimplex_or_neg μ with hfund | hfund
  · rw [simplicialVolume_eq_gromovNorm μ _ (isCycleModulo_unitIntervalSimplex ℤ) hfund
      (fun w hw => huniq hfund hw), singularChainComplexB.changeCoeff_ofSimplex,
      gromovNorm_ofChain_unitIntervalSimplex]
  · have hcu : IsCycleModulo ℤ univ (manifoldBoundary 1 unitInterval) (subset_univ _) 1
        (-singularChainComplexB.ofSimplex ℤ 1
          (corestrict unitIntervalSimplex univ fun _ => mem_univ _)) := by
      unfold IsCycleModulo
      rw [map_neg]
      exact IsCycle.neg ℤ 1 (isCycle_unitIntervalSimplex ℤ)
    have e : relativeHomology.ofChain ℝ (univ : Set unitInterval) (manifoldBoundary 1 unitInterval)
          (subset_univ _) 1
          (-singularChainComplexB.ofSimplex ℝ 1
            (corestrict unitIntervalSimplex univ fun _ => mem_univ _)) =
        -relativeHomology.ofChain ℝ univ (manifoldBoundary 1 unitInterval) (subset_univ _) 1
          (singularChainComplexB.ofSimplex ℝ 1
            (corestrict unitIntervalSimplex univ fun _ => mem_univ _)) := by
      unfold relativeHomology.ofChain
      rw [map_neg]
      exact cycleClass_neg ℝ 1 _ (isCycle_unitIntervalSimplex ℝ)
    rw [simplicialVolume_eq_gromovNorm μ _ hcu hfund (fun w hw => huniq hfund hw), map_neg,
      singularChainComplexB.changeCoeff_ofSimplex, e, relativeHomology.gromovNorm_neg,
      gromovNorm_ofChain_unitIntervalSimplex]

/-! ### The circle: real and integral coefficients -/

/-- The circle `ℝ / ℤ`, a closed manifold of dimension one, has empty boundary. -/
theorem manifoldBoundary_unitAddCircle : manifoldBoundary 1 UnitAddCircle = ∅ :=
  boundary_unitAddCircle

/-- **Example.**  The circle `ℝ / ℤ` has an orientation for which the loop which winds once
around the circle, the image of the segment from `0` to `1` of the real line, is a fundamental
cycle. -/
theorem exists_rOrientation_isRelativeFundamentalClass_circleChain :
    ∃ μ : ROrientation ℤ 1 ↥(manifoldBoundary 1 UnitAddCircle)ᶜ, IsRelativeFundamentalClass μ
      (relativeHomology.ofChain ℤ univ (manifoldBoundary 1 UnitAddCircle) (subset_univ _) 1
        (circleChain ℤ ![0, 1])) :=
  exists_rOrientation_forall_map_cycleClass_circleChain_eq

/-- **Example.**  For every orientation of the circle `ℝ / ℤ`, the loop which winds once
around the circle or its negative is a fundamental cycle. -/
theorem exists_isRelativeFundamentalClass_circleChain
    (μ : ROrientation ℤ 1 ↥(manifoldBoundary 1 UnitAddCircle)ᶜ) :
    ∃ c₀ : (singularChainComplexB ℤ (univ : Set UnitAddCircle)).X 1,
      (c₀ = circleChain ℤ ![0, 1] ∨ c₀ = -circleChain ℤ ![0, 1]) ∧
      IsCycleModulo ℤ univ (manifoldBoundary 1 UnitAddCircle) (subset_univ _) 1 c₀ ∧
      IsRelativeFundamentalClass μ
        (relativeHomology.ofChain ℤ univ (manifoldBoundary 1 UnitAddCircle) (subset_univ _) 1
          c₀) := by
  obtain ⟨c₀, hc₀, hfund⟩ := exists_circleChain_forall_map_cycleClass_eq μ
  have hcyc : IsCycleModulo ℤ univ (manifoldBoundary 1 UnitAddCircle) (subset_univ _) 1
      (circleChain ℤ ![0, 1]) :=
    isCycle_toRelativeChainComplex_circleChain_one ℤ _ (a := 0) (b := 1) (m := 1) (by norm_num)
  refine ⟨c₀, hc₀, ?_, hfund⟩
  rcases hc₀ with rfl | rfl
  · exact hcyc
  · unfold IsCycleModulo
    rw [map_neg]
    exact IsCycle.neg ℤ 1 hcyc

/-- **Real coefficients.**  The class in `H_1(S¹; ℝ)` of the loop which winds once around the
circle has norm `0`: for every `k ≥ 1` it is also the class of `1 / k` times the loop which
winds `k` times, a real cycle of norm `1 / k`. -/
theorem gromovNorm_ofChain_circleChain :
    relativeHomology.gromovNorm (univ : Set UnitAddCircle) (manifoldBoundary 1 UnitAddCircle)
      (subset_univ _) 1
      (relativeHomology.ofChain ℝ univ (manifoldBoundary 1 UnitAddCircle) (subset_univ _) 1
        (circleChain ℝ ![0, 1])) = 0 := by
  refine le_antisymm ?_ (relativeHomology.gromovNorm_nonneg _ _ _ _ _)
  have hk : ∀ k : ℕ, k ≠ 0 →
      relativeHomology.gromovNorm (univ : Set UnitAddCircle) (manifoldBoundary 1 UnitAddCircle)
        (subset_univ _) 1
        (relativeHomology.ofChain ℝ univ (manifoldBoundary 1 UnitAddCircle) (subset_univ _) 1
          (circleChain ℝ ![0, 1])) ≤ (k : ℝ)⁻¹ := by
    intro k hk
    obtain ⟨w, hw⟩ := exists_d_eq_inv_smul_circleChain_sub k hk
    have hcyc := isCycle_toRelativeChainComplex_circleChain_one ℝ
      (manifoldBoundary 1 UnitAddCircle) (a := 0) (b := 1) (m := 1) (by norm_num)
    have hk' := cycleClass_toRelativeChainComplex_eq_of_d_eq ℝ univ
      (manifoldBoundary 1 UnitAddCircle) (subset_univ _) 1 hcyc hw
    have h1 := relativeHomology.gromovNorm_le univ (manifoldBoundary 1 UnitAddCircle)
      (subset_univ _) 1 ((k : ℝ)⁻¹ • circleChain ℝ ![0, (k : ℝ)]) hk'.1
    have h2 := relativeChainNorm_smul_ofSimplex_of_not_mem univ
      (manifoldBoundary 1 UnitAddCircle) 1 (k : ℝ)⁻¹
      (corestrict (circleAffineSimplex ![0, (k : ℝ)]) univ fun _ => mem_univ _)
      (fun hall => by
        have := hall (stdSimplex.vertex 0)
        rw [manifoldBoundary_unitAddCircle] at this
        exact this)
    have h3 : relativeHomology.ofChain ℝ univ (manifoldBoundary 1 UnitAddCircle) (subset_univ _) 1
        ((k : ℝ)⁻¹ • circleChain ℝ ![0, (k : ℝ)]) =
        relativeHomology.ofChain ℝ univ (manifoldBoundary 1 UnitAddCircle) (subset_univ _) 1
          (circleChain ℝ ![0, 1]) := hk'.2
    rw [← h3]
    refine h1.trans_eq (h2.trans (abs_of_nonneg ?_))
    positivity
  by_contra hpos
  rw [not_le] at hpos
  obtain ⟨k, hk'⟩ := exists_nat_one_div_lt hpos
  have := hk (k + 1) (Nat.succ_ne_zero k)
  rw [Nat.cast_succ, inv_eq_one_div] at this
  exact absurd (this.trans_lt hk') (lt_irrefl _)

/-- **Integral coefficients.**  Every integral fundamental cycle of the circle has norm at
least `1`: it is a non-zero chain with integral coefficients.  So the infimum of the norms of
the integral fundamental cycles is at least `1`, while the simplicial volume is `0`. -/
theorem one_le_relativeChainNorm_changeCoeff_of_isRelativeFundamentalClass
    (μ : ROrientation ℤ 1 ↥(manifoldBoundary 1 UnitAddCircle)ᶜ)
    (c₀ : (singularChainComplexB ℤ (univ : Set UnitAddCircle)).X 1)
    (hfund : IsRelativeFundamentalClass μ
      (relativeHomology.ofChain ℤ univ (manifoldBoundary 1 UnitAddCircle) (subset_univ _) 1
        c₀)) :
    1 ≤ relativeChainNorm univ (manifoldBoundary 1 UnitAddCircle) 1
      (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set UnitAddCircle) 1 c₀) :=
  one_le_sum_abs_changeCoeff_of_ne_zero univ 1 manifoldBoundary_unitAddCircle
    (ne_zero_of_forall_map_cycleClass_eq μ c₀ hfund)

/-- **The simplicial volume of the circle.**  For every orientation of the circle, the
simplicial volume is `0`, although the circle has a fundamental class: with real coefficients
the fundamental class is represented by cycles of arbitrarily small norm. -/
theorem simplicialVolume_unitAddCircle
    (μ : ROrientation ℤ 1 ↥(manifoldBoundary 1 UnitAddCircle)ᶜ) : simplicialVolume μ = 0 := by
  refine le_antisymm ?_ (simplicialVolume_nonneg μ)
  obtain ⟨c₀, hc₀, hcyc, hfund⟩ := exists_isRelativeFundamentalClass_circleChain μ
  have hle : simplicialVolume μ ≤
      relativeHomology.gromovNorm univ (manifoldBoundary 1 UnitAddCircle) (subset_univ _) 1
        (relativeHomology.ofChain ℝ univ (manifoldBoundary 1 UnitAddCircle) (subset_univ _) 1
          (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set UnitAddCircle) 1
            c₀)) := by
    refine csInf_le ⟨0, ?_⟩ ⟨c₀, hcyc, hfund, rfl⟩
    rintro r ⟨c, -, -, rfl⟩
    exact relativeHomology.gromovNorm_nonneg _ _ _ _ _
  refine hle.trans_eq ?_
  have hP : singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set UnitAddCircle) 1
      (circleChain ℤ ![0, 1]) = circleChain ℝ ![0, 1] :=
    singularChainComplexB.changeCoeff_ofSimplex _ _
  rcases hc₀ with rfl | rfl
  · rw [hP, gromovNorm_ofChain_circleChain]
  · have e : relativeHomology.ofChain ℝ (univ : Set UnitAddCircle)
          (manifoldBoundary 1 UnitAddCircle) (subset_univ _) 1 (-circleChain ℝ ![0, 1]) =
        -relativeHomology.ofChain ℝ univ (manifoldBoundary 1 UnitAddCircle) (subset_univ _) 1
          (circleChain ℝ ![0, 1]) := by
      unfold relativeHomology.ofChain
      rw [map_neg]
      exact cycleClass_neg ℝ 1 _ (isCycle_toRelativeChainComplex_circleChain_one ℝ _ (a := 0)
        (b := 1) (m := 1) (by norm_num))
    rw [map_neg, hP, e, relativeHomology.gromovNorm_neg, gromovNorm_ofChain_circleChain]

end TopManifold
