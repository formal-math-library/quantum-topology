import Canon.Lemmas.Cluster.FeedExamples
import Canon.Lemmas.Links2.QuantumCluster.MutatedFeed
import Canon.Published2.QuantumCluster.Radical

/-!
# Tests for the isomorphism of the radicals

* It is the restriction of the monomial part of the mutation, for the exchange matrix of the feed and
  also for that of the mutated feed, and it restricts to the lattices of integer vectors.
* For type `A₃` the mutation in the middle gives the cyclic triangle, and the radicals are spanned
  by `(1, 1, 1)` for the triangle and by `(1, 0, 1)` for the linear orientation.
* The radical of type `A₂` is zero.
-/

namespace Published2.QuantumCluster.RadicalSanity

open Cluster

variable {I : Type*} [DecidableEq I] [Fintype I] {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **Values.** The isomorphism is the monomial part of the mutation. -/
theorem coe_radicalEquiv (f : RationalFeed I) (k : I)
    (v : LinearMap.ker (latticeForm R (RationalFeed.ClusterTransformation.mutation f k))) :
    (radicalEquiv R f k v : I → R) = monomialMap R f.ε k v :=
  rfl

/-- **Kernel of `p*`.** The radical is the kernel of the transposed exchange matrix. -/
theorem mem_radical_iff (f : RationalFeed I) (v : I → R) :
    v ∈ LinearMap.ker (latticeForm R f) ↔ ∀ j, ∑ i, v i * (f.ε i j : R) = 0 := by
  have h : ∀ w, latticeForm R f v w =
      ∑ j, (∑ i, v i * (f.ε i j : R)) * (algebraMap ℚ R (f.d j)⁻¹ * w j) := fun w => by
    rw [latticeForm_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_eq_mul_inv, map_mul, map_intCast]
    ring
  rw [LinearMap.mem_ker]
  refine ⟨fun hv j => ?_, fun hv => LinearMap.ext fun w => ?_⟩
  · have h1 := (h (Pi.single j 1)).symm.trans (DFunLike.congr_fun hv _)
    have hu : IsUnit (algebraMap ℚ R (f.d j)⁻¹) :=
      (IsUnit.mk0 _ (inv_ne_zero (f.d_pos j).ne')).map _
    simpa [Pi.single_apply, hu.mul_left_eq_zero] using h1
  · rw [h]
    simp [hv]

/-- The monomial part of the mutation in coordinates. -/
theorem monomialMap_apply {S : Type*} [CommRing S] (ε : Matrix I I ℤ) (k : I) (v : I → S) (j : I) :
    monomialMap S ε k v j =
      if j = k then -v k + ∑ i with i ≠ k, v i * ((max (ε i k) 0 : ℤ) : S) else v j := by
  rw [monomialMap, Fintype.linearCombination_apply, Finset.sum_apply]
  by_cases hj : j = k
  · subst hj
    rw [if_pos rfl, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.filter_ne']
    congr 1
    · simp [mutatedBasis]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have h := Finset.ne_of_mem_erase hi
      simp [mutatedBasis, h, h.symm]
  · rw [if_neg hj, Finset.sum_eq_single j]
    · simp [mutatedBasis, hj]
    · intro i _ hi
      by_cases hik : i = k <;> simp [mutatedBasis, hik, hj, hi.symm]
    · simp

/-- **Both exchange matrices.** On the radical of the form of the mutated feed, the monomial part of
the mutation is the same for the exchange matrix of the mutated feed as for that of the feed. -/
theorem coe_radicalEquiv_eq_mutation (f : RationalFeed I) (k : I)
    (v : LinearMap.ker (latticeForm R (RationalFeed.ClusterTransformation.mutation f k))) :
    (radicalEquiv R f k v : I → R) =
      monomialMap R (RationalFeed.ClusterTransformation.mutation f k).ε k v := by
  have hk : f.ε k k = 0 := by
    have h : (f.ε k k : ℚ) / f.d k = 0 := self_eq_neg.1 (f.skew k k)
    exact_mod_cast (div_eq_zero_iff.1 h).resolve_right (f.d_pos k).ne'
  have hm : ∀ i, (RationalFeed.ClusterTransformation.mutation f k).ε i k = -f.ε i k := fun i => by
    simp [RationalFeed.ClusterTransformation.mutation,
      RationalFeed.ClusterTransformation.mutationMatrix]
  have h0 := (mem_radical_iff _ _).1 v.2 k
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h0
  simp only [hm, hk, neg_zero, Int.cast_zero, mul_zero, zero_add, Int.cast_neg, mul_neg,
    Finset.sum_neg_distrib, neg_eq_zero] at h0
  rw [coe_radicalEquiv]
  ext j
  rw [monomialMap_apply, monomialMap_apply]
  split_ifs with hj
  · rw [add_right_inj, ← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.filter_ne', ← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_sub, ← Int.cast_sub, hm]
    congr 2
    grind
  · rfl

/-- **Lattices.** Over the rationals, a vector of the radical has integer coordinates if and only if
its image has. -/
theorem exists_int_radicalEquiv_iff (f : RationalFeed I) (k : I)
    (v : LinearMap.ker (latticeForm ℚ (RationalFeed.ClusterTransformation.mutation f k))) :
    (∃ u : I → ℤ, (radicalEquiv ℚ f k v : I → ℚ) = fun i => (u i : ℚ)) ↔
      ∃ u : I → ℤ, (v : I → ℚ) = fun i => (u i : ℚ) := by
  have h (u : I → ℤ) : monomialMap ℚ f.ε k (fun i => (u i : ℚ)) =
      fun i => (monomialMap ℤ f.ε k u i : ℚ) := by
    ext j
    rw [monomialMap_apply, monomialMap_apply]
    split_ifs <;> simp
  rw [coe_radicalEquiv]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨monomialMap ℤ f.ε k u, by rw [← h, ← hu, monomialMap_involutive f.ε k]⟩
  · rintro ⟨u, hu⟩
    exact ⟨monomialMap ℤ f.ε k u, by rw [← h, ← hu]⟩

/-- **Type `A₃`.** The vector `(1, 1, 1)` of the radical of the cyclic triangle goes to the vector
`(1, 0, 1)` of the radical of the linear orientation. -/
theorem radicalEquiv_typeA3 :
    ∃ h : (fun _ => 1 : Fin 3 → ℚ) ∈ LinearMap.ker
      (latticeForm ℚ (RationalFeed.ClusterTransformation.mutation RationalFeed.typeA3 1)),
      (radicalEquiv ℚ RationalFeed.typeA3 1 ⟨_, h⟩ : Fin 3 → ℚ) = ![1, 0, 1] := by
  refine ⟨(mem_radical_iff _ _).2 fun j => ?_, ?_⟩
  · fin_cases j <;> simp [Fin.sum_univ_three, RationalFeed.ClusterTransformation.mutation,
      RationalFeed.ClusterTransformation.mutationMatrix, RationalFeed.typeA3]
  · rw [coe_radicalEquiv]
    ext j
    fin_cases j <;> simp [monomialMap, Fintype.linearCombination_apply, Fin.sum_univ_three,
      mutatedBasis, RationalFeed.typeA3]

/-- **Type `A₂`** has a form without radical. -/
theorem radical_typeA2 : LinearMap.ker (latticeForm ℚ RationalFeed.typeA2) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv => funext fun j => ?_
  rw [mem_radical_iff] at hv
  have h0 := hv 0
  have h1 := hv 1
  fin_cases j <;> simp_all [Fin.sum_univ_two, RationalFeed.typeA2]

end Published2.QuantumCluster.RadicalSanity
