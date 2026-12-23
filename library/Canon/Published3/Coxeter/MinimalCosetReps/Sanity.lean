import Canon.Lemmas.Links3.Coxeter.CosetLabels
import Canon.Published3.Coxeter.MinimalCosetReps

/-!
# Tests for the minimal coset representatives

* The elements of `W^T` are the elements of least length in their left cosets of `W_T`, each coset
  has exactly one of them, and lengths add.
* `W^T` consists of the inverses of the shortest elements of the right cosets.
* The extreme sets of indices, and the six elements of type `A₂`.
-/

namespace Published3.Coxeter.MinimalCosetRepsSanity

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {T : Set B}

/-- Property. An element lies in `W^T` exactly when it has the least length in its left coset of the
standard parabolic subgroup `W_T`. -/
theorem mem_iff_length_le {w : W} :
    w ∈ minLeftCosetReps cs T ↔
      ∀ u ∈ cs.parabolicSubgroup T, cs.length w ≤ cs.length (w * u) := by
  refine ⟨fun hw u hu => length_le_length_mul cs hw hu, fun h t ht hd => ?_⟩
  exact absurd (h _ (Subgroup.subset_closure ⟨t, ht, rfl⟩)) (not_le.2 hd)

/-- Property. Every left coset of `W_T` contains exactly one element of `W^T`. -/
theorem existsUnique_mem (w : W) :
    ∃! v, v ∈ minLeftCosetReps cs T ∧ v⁻¹ * w ∈ cs.parabolicSubgroup T := by
  obtain ⟨u, hu, hmin⟩ := WellFounded.has_min (measure fun u => cs.length (w * u)).wf
    (cs.parabolicSubgroup T : Set W) ⟨1, one_mem _⟩
  refine ⟨w * u, ⟨(mem_iff_length_le cs).2 fun x hx => ?_, by simpa using hu⟩, fun v ⟨hv, hvw⟩ => ?_⟩
  · rw [mul_assoc]
    exact not_lt.1 (hmin (u * x) (mul_mem hu hx))
  · refine eq_of_inv_mul_mem cs hv ((mem_iff_length_le cs).2 fun x hx => ?_) ?_
    · rw [mul_assoc]
      exact not_lt.1 (hmin (u * x) (mul_mem hu hx))
    · rw [← mul_assoc]
      exact mul_mem hvw hu

/-- Property. The length of a product of an element of `W^T` and an element of `W_T` is the sum of
the lengths. -/
theorem length_mul {w u : W} (hw : w ∈ minLeftCosetReps cs T) (hu : u ∈ cs.parabolicSubgroup T) :
    cs.length (w * u) = cs.length w + cs.length u :=
  length_mul_of_mem_parabolicSubgroup cs hw hu

/-- Property. An element is minimal in its left coset exactly when its inverse is minimal in its
right coset. -/
theorem mem_iff_inv_mem_minRightCosetReps {w : W} :
    w ∈ minLeftCosetReps cs T ↔ w⁻¹ ∈ cs.minRightCosetReps T := by
  rw [mem_iff_length_le]
  refine ⟨fun h u hu => ?_, fun h u hu => ?_⟩
  · rw [cs.length_inv, ← cs.length_inv (u * w⁻¹), mul_inv_rev, inv_inv]
    exact h _ (inv_mem hu)
  · have := h _ (inv_mem hu)
    rwa [cs.length_inv, ← mul_inv_rev, cs.length_inv] at this

/-- Value. For the empty set of indices every element is a minimal representative. -/
theorem minLeftCosetReps_empty : minLeftCosetReps cs ∅ = Set.univ :=
  Set.eq_univ_of_forall fun _ _ ht => ht.elim

/-- Value. For all indices only the identity is a minimal representative. -/
theorem minLeftCosetReps_univ : minLeftCosetReps cs Set.univ = {1} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨fun t _ => cs.not_isRightDescent_one t, fun w hw => ?_⟩
  by_contra hne
  obtain ⟨t, ht⟩ := cs.exists_rightDescent_of_ne_one hne
  exact hw t trivial ht

/-- Example. In type `A₂`, with simple reflections `s₀` and `s₁`, the product `s₀ s₁` is a minimal
representative for the index `0`. -/
theorem simple_mul_simple_mem :
    (CoxeterMatrix.A 2).simple 0 * (CoxeterMatrix.A 2).simple 1 ∈
      minLeftCosetReps (CoxeterMatrix.A 2).toCoxeterSystem {0} := by
  rintro _ rfl
  have h2 := (isReduced_alternatingWord (CoxeterMatrix.A 2).toCoxeterSystem (i := 0) (j := 1) (k := 2)
    (.inr (by decide))).eq
  have h3 := (isReduced_alternatingWord (CoxeterMatrix.A 2).toCoxeterSystem (i := 1) (j := 0) (k := 3)
    (.inr (by decide))).eq
  simp only [alternatingWord, List.concat_eq_append, List.nil_append, List.cons_append,
    wordProd_cons, wordProd_nil, mul_one, List.length_cons, List.length_nil,
    CoxeterMatrix.toCoxeterSystem_simple] at h2 h3
  rw [CoxeterSystem.IsRightDescent, CoxeterMatrix.toCoxeterSystem_simple, mul_assoc, h2, h3]
  decide

/-- Non-example. In type `A₂` the product `s₁ s₀` is not a minimal representative for the index `0`:
its coset contains `s₁`. -/
theorem simple_mul_simple_notMem :
    (CoxeterMatrix.A 2).simple 1 * (CoxeterMatrix.A 2).simple 0 ∉
      minLeftCosetReps (CoxeterMatrix.A 2).toCoxeterSystem {0} := fun h => by
  refine h 0 rfl ?_
  have h2 := (isReduced_alternatingWord (CoxeterMatrix.A 2).toCoxeterSystem (i := 1) (j := 0) (k := 2)
    (.inr (by decide))).eq
  simp only [alternatingWord, List.concat_eq_append, List.nil_append, List.cons_append,
    wordProd_cons, wordProd_nil, mul_one, List.length_cons, List.length_nil,
    CoxeterMatrix.toCoxeterSystem_simple] at h2
  rw [CoxeterSystem.IsRightDescent, h2, ← CoxeterMatrix.toCoxeterSystem_simple, mul_assoc,
    (CoxeterMatrix.A 2).toCoxeterSystem.simple_mul_simple_self, mul_one,
    (CoxeterMatrix.A 2).toCoxeterSystem.length_simple]
  decide

end Published3.Coxeter.MinimalCosetRepsSanity
