import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.CappedEuler

/-!
# Euler characteristics by components

A space with finitely many components, each with an Euler characteristic, has one: their sum.

## Main results

* `Canon.exists_hasEulerChar_of_components`
-/

noncomputable section

open Set

namespace Canon

/-- The Euler characteristic of a finite union of disjoint open sets is the sum of theirs. -/
theorem HasEulerChar.iUnion_sum {X : Type} [TopologicalSpace X] {ι : Type*}
    (A : ι → Set X) (hA : ∀ i, IsOpen (A i)) (s : Finset ι)
    (hd : (s : Set ι).PairwiseDisjoint A) (w : ι → ℤ) (h : ∀ i ∈ s, HasEulerChar (A i) (w i)) :
    HasEulerChar ↥(⋃ i ∈ s, A i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : IsEmpty ↥(⋃ i ∈ (∅ : Finset ι), A i) := (isEmpty_subtype _).2 (by simp)
    simpa using hasEulerChar_of_isEmpty
  | insert j s hj ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).union_of_disjoint (hA j)
      (isOpen_biUnion fun i _ => hA i)
      (disjoint_iUnion₂_right.2 fun i hi => hd (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem hi) fun e => hj (e ▸ hi))
      (ih (hd.subset (by simp)) fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The Euler characteristic of a space with finitely many components is the sum of theirs. -/
theorem hasEulerChar_of_components {X : Type} [TopologicalSpace X]
    (hfin : (range (connectedComponent : X → Set X)).Finite) (w : Set X → ℤ)
    (h : ∀ x : X, HasEulerChar (connectedComponent x) (w (connectedComponent x))) :
    HasEulerChar X (∑ C ∈ hfin.toFinset, w C) := by
  have hd : PairwiseDisjoint (range (connectedComponent : X → Set X)) id := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    exact connectedComponent_disjoint hne
  have hopen : ∀ x : X, IsOpen (connectedComponent x) := fun x => by
    rw [← isClosed_compl_iff, show (connectedComponent x)ᶜ =
      ⋃ C ∈ {C ∈ range (connectedComponent : X → Set X) | C ≠ connectedComponent x}, C from ?_]
    · exact (hfin.subset fun C hC => hC.1).isClosed_biUnion fun C hC => by
        obtain ⟨y, rfl⟩ := hC.1
        exact isClosed_connectedComponent
    ext y
    simp only [mem_compl_iff, mem_iUnion, exists_prop]
    refine ⟨fun hy => ⟨connectedComponent y, ⟨mem_range_self y, fun e => hy ?_⟩,
      mem_connectedComponent⟩, ?_⟩
    · exact e ▸ mem_connectedComponent
    · rintro ⟨_, ⟨⟨z, rfl⟩, hne⟩, hy⟩ hyx
      exact hne ((connectedComponent_eq hy).trans (connectedComponent_eq hyx).symm)
  have := hfin.fintype
  have hu := HasEulerChar.iUnion_sum
    (fun C : range (connectedComponent : X → Set X) => C.1)
    (fun ⟨C, x, hx⟩ => hx ▸ hopen x) Finset.univ
    (fun C _ D _ hne => hd C.2 D.2 fun e => hne (Subtype.ext e)) (fun C => w C.1)
    fun ⟨C, x, hx⟩ _ => by subst hx; exact h x
  rw [Finset.sum_subtype hfin.toFinset (fun C => hfin.mem_toFinset) w]
  exact hu.of_homeomorph ((Homeomorph.setCongr (eq_univ_of_forall fun x =>
    mem_iUnion₂.2 ⟨⟨_, mem_range_self x⟩, Finset.mem_univ _, mem_connectedComponent⟩)).trans
    (Homeomorph.Set.univ X))

/-- A space with finitely many components has an Euler characteristic when they have, and bounds
on theirs add up. -/
theorem exists_hasEulerChar_of_components {X : Type} [TopologicalSpace X]
    (hfin : (range (connectedComponent : X → Set X)).Finite) (w : Set X → ℤ)
    (h : ∀ x : X, ∃ χ, HasEulerChar (connectedComponent x) χ ∧ χ ≤ w (connectedComponent x)) :
    ∃ χ, HasEulerChar X χ ∧ χ ≤ ∑ C ∈ hfin.toFinset, w C := by
  classical
  let v : Set X → ℤ := fun C => if hC : ∃ χ, HasEulerChar C χ then hC.choose else 0
  have hv : ∀ x : X, HasEulerChar (connectedComponent x) (v (connectedComponent x)) ∧
      v (connectedComponent x) ≤ w (connectedComponent x) := fun x => by
    obtain ⟨χ, hχ, hle⟩ := h x
    have hC : ∃ χ, HasEulerChar (connectedComponent x) χ := ⟨χ, hχ⟩
    simp only [v, dif_pos hC]
    exact ⟨hC.choose_spec, hC.choose_spec.unique hχ ▸ hle⟩
  refine ⟨_, hasEulerChar_of_components hfin v fun x => (hv x).1, Finset.sum_le_sum fun C hC => ?_⟩
  obtain ⟨x, rfl⟩ := hfin.mem_toFinset.1 hC
  exact (hv x).2

end Canon

end
