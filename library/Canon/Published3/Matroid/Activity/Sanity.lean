/-
Tests for the internally and externally active elements of a base of a matroid.
-/
import Canon.Lemmas.Graph.FundamentalCutCycle
import Canon.Published3.Matroid.Activity
import Mathlib.Combinatorics.Matroid.Map

/-!
# Tests for the activities in a matroid

* Both notions in terms of the bases: an element of a base is compared with all the elements that
  can replace it.
* Duality exchanges the two notions.
* For the spanning trees of a graph they are the internally and the externally active edges from
  which the Tutte polynomial is built.
* Coloops are internally active, loops are externally active.
* Two parallel elements: of the two bases, the first has one internally active element and the
  second one externally active element. -/

namespace Published3

namespace Matroid

variable {α : Type*}

/-- An element `f` lies in the cocircuit defined by `e` exactly when it can replace `e`. -/
theorem mem_fundCocircuit_iff_isBase {M : Matroid α} {B : Set α} (hB : M.IsBase B) {e f : α}
    (he : e ∈ B) : f ∈ M.fundCocircuit e B ↔ M.IsBase (insert f (B \ {e})) := by
  rw [hB.mem_fundCocircuit_iff_mem_fundCircuit]
  by_cases hfB : f ∈ B
  · rw [M.fundCircuit_eq_of_mem hfB, Set.mem_singleton_iff]
    refine ⟨?_, fun h => ?_⟩
    · rintro rfl
      rwa [Set.insert_sdiff_singleton, Set.insert_eq_of_mem he]
    · have h1 : insert f (B \ {e}) = B :=
        h.eq_of_subset_isBase hB (Set.insert_subset hfB Set.sdiff_subset)
      by_contra hne
      have h2 : e ∈ insert f (B \ {e}) := (Set.ext_iff.1 h1 e).2 he
      simp [hne] at h2
  by_cases hfE : f ∈ M.E
  · have hne : f ≠ e := fun h => hfB (h ▸ he)
    rw [hB.indep.mem_fundCircuit_iff (by rwa [hB.closure_eq]) hfB,
      ← Set.insert_sdiff_singleton_comm hne]
    exact ⟨fun h => hB.exchange_isBase_of_indep hfB h, fun h => h.indep⟩
  · rw [M.fundCircuit_eq_of_notMem_ground hfE, Set.mem_singleton_iff]
    exact ⟨fun h => absurd (h ▸ hB.subset_ground he) hfE,
      fun h => absurd (h.subset_ground (Set.mem_insert _ _)) hfE⟩

section Exchange

variable [LinearOrder α]

/-- **The internally active elements by exchange**: `e` is compared with all the elements that can
replace it in the base. -/
theorem mem_internallyActive_iff {M : Matroid α} {B : Set α} (hB : M.IsBase B) {e : α} :
    e ∈ internallyActive M B ↔ e ∈ B ∧ ∀ f, M.IsBase (insert f (B \ {e})) → e ≤ f :=
  and_congr_right fun he => forall_congr' fun _ => by rw [mem_fundCocircuit_iff_isBase hB he]

/-- **The externally active elements by exchange**: `e` is compared with all the elements of the
base that it can replace. -/
theorem mem_externallyActive_iff {M : Matroid α} {B : Set α} (hB : M.IsBase B) {e : α} :
    e ∈ externallyActive M B ↔
      e ∈ M.E \ B ∧ ∀ f ∈ B, M.IsBase (insert e (B \ {f})) → e ≤ f := by
  refine and_congr_right fun he => ⟨fun h f hf hfe => h f ?_, fun h f hf => ?_⟩
  · rwa [← hB.mem_fundCocircuit_iff_mem_fundCircuit, mem_fundCocircuit_iff_isBase hB hf]
  · rcases M.fundCircuit_subset_insert e B hf with rfl | hfB
    · exact le_rfl
    · exact h f hfB (by rwa [← mem_fundCocircuit_iff_isBase hB hfB,
        hB.mem_fundCocircuit_iff_mem_fundCircuit])

/-- **Duality**: the externally active elements for `B` are the internally active elements of the
complementary base of the dual matroid. -/
theorem internallyActive_dual {M : Matroid α} {B : Set α} (hB : M.IsBase B) :
    internallyActive M✶ (M.E \ B) = externallyActive M B := by
  ext e
  simp only [internallyActive, externallyActive, Matroid.fundCocircuit, Matroid.dual_dual,
    Set.mem_ofPred_eq, sdiff_sdiff_right_self, Set.inf_eq_inter,
    Set.inter_eq_self_of_subset_right hB.subset_ground]

/-- **Coloops**: when all the elements form a base, they are all internally active. -/
theorem internallyActive_freeOn (E : Set α) : internallyActive (Matroid.freeOn E) E = E := by
  ext e
  rw [mem_internallyActive_iff (by simp), and_iff_left_iff_imp]
  intro he f hf
  have h : e ∈ insert f (E \ {e}) := by rwa [Matroid.freeOn_isBase_iff.1 hf]
  simp at h
  exact h.le

/-- **Loops**: when the empty set is a base, all the elements are externally active. -/
theorem externallyActive_loopyOn (E : Set α) : externallyActive (Matroid.loopyOn E) ∅ = E := by
  ext e
  simp [mem_externallyActive_iff]

/-- **Parallel elements**: when the bases are the single elements, the base `{e}` has an internally
active element only if `e` is the least element, and the elements less than `e` are externally
active. -/
theorem active_of_isBase_singleton {M : Matroid α} (hM : ∀ S, M.IsBase S ↔ ∃ e ∈ M.E, S = {e})
    {e : α} (he : e ∈ M.E) :
    internallyActive M {e} = {a | a = e ∧ ∀ f ∈ M.E, e ≤ f} ∧
      externallyActive M {e} = {f ∈ M.E | f < e} := by
  have hB : ∀ f, M.IsBase (insert f ({e} \ {e})) ↔ f ∈ M.E := fun f => by
    rw [sdiff_self, Set.bot_eq_empty, insert_empty_eq, hM]
    exact ⟨fun ⟨g, hg, h⟩ => Set.singleton_injective h ▸ hg, fun h => ⟨f, h, rfl⟩⟩
  have he' : M.IsBase {e} := (hM _).2 ⟨e, he, rfl⟩
  constructor
  · ext a
    rw [mem_internallyActive_iff he', Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine and_congr_right fun ha => ?_
    simp only [ha, hB]
  · ext a
    simp only [mem_externallyActive_iff he', Set.mem_singleton_iff, forall_eq, hB, Set.mem_sdiff,
      Set.mem_ofPred_eq, and_assoc]
    refine and_congr_right fun ha => ?_
    rw [lt_iff_le_and_ne, and_comm]
    simp [ha]

/-- Two parallel elements `0` and `1`: each of them is a base, the element `0` is internally active
and the element `1` is not. -/
theorem active_parallel :
    internallyActive ((Matroid.freeOn Set.univ).comap fun _ : Fin 2 => ()) {0} = {0} ∧
      internallyActive ((Matroid.freeOn Set.univ).comap fun _ : Fin 2 => ()) {1} = ∅ ∧
      externallyActive ((Matroid.freeOn Set.univ).comap fun _ : Fin 2 => ()) {0} = ∅ ∧
      externallyActive ((Matroid.freeOn Set.univ).comap fun _ : Fin 2 => ()) {1} = {0} := by
  have hM : ∀ S, ((Matroid.freeOn Set.univ).comap fun _ : Fin 2 => ()).IsBase S ↔
      ∃ e ∈ ((Matroid.freeOn Set.univ).comap fun _ : Fin 2 => ()).E, S = {e} := fun S => by
    rw [Matroid.comap_isBase_iff, Matroid.freeOn_isBasis_iff]
    simp only [Matroid.freeOn_ground, Set.preimage_univ, Set.subset_univ, and_true,
      Matroid.comap_ground_eq, Set.mem_univ, true_and,
      Set.exists_eq_singleton_iff_nonempty_subsingleton]
    refine and_congr ⟨fun h => ?_, fun h => ?_⟩
      ⟨fun h a ha b hb => h ha hb rfl, fun h a ha b hb _ => h ha hb⟩
    · exact Set.image_nonempty.1 (h ▸ Set.univ_nonempty.image _)
    · rw [h.image_const, Set.univ_nonempty.image_const]
  have h0 := active_of_isBase_singleton hM (Set.mem_univ 0)
  have h1 := active_of_isBase_singleton hM (Set.mem_univ 1)
  rw [h0.1, h0.2, h1.1, h1.2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext a <;> fin_cases a <;> simp

end Exchange

/-! ### Graphs -/

section Graphs

open Graph

variable {β : Type*} [LinearOrder β] {G : Graph α β} {M : Matroid β} {S : Set β}

/-- **Internally active edges**: on the matroid whose bases are the spanning trees of the graph `G`,
the internally active elements of a spanning tree are its internally active edges. -/
theorem internallyActive_spanningTree
    (hM : ∀ S, M.IsBase S ↔ S ⊆ E(G) ∧ (G.restrict S).IsSpanningTree G) (hS : M.IsBase S) :
    internallyActive M S = {e | G.IsInternallyActive (G.restrict S) e} := by
  have hSE := ((hM S).1 hS).1
  have hE : E(G.restrict S) = S := Set.inter_eq_self_of_subset_right hSE
  ext e
  rw [mem_internallyActive_iff hS, Set.mem_ofPred_eq, Graph.IsInternallyActive, hE]
  refine and_congr_right fun he => forall_congr' fun f => ?_
  have h : M.IsBase (insert f (S \ {e})) ↔ f ∈ G.fundCut (G.restrict S) e := by
    rw [hM, mem_fundCut_iff, hE, Set.union_singleton]
    exact and_congr_left' ⟨fun h => h (Set.mem_insert _ _),
      fun h => Set.insert_subset h (Set.sdiff_subset.trans hSE)⟩
  rw [h]
  refine imp_congr_right fun _ => ⟨fun h hne => lt_of_le_of_ne h hne.symm, fun h => ?_⟩
  rcases eq_or_ne f e with rfl | hne
  exacts [le_rfl, (h hne).le]

/-- **Externally active edges**: on the matroid whose bases are the spanning trees of the graph `G`,
the externally active elements for a spanning tree are the externally active edges. -/
theorem externallyActive_spanningTree (hME : M.E = E(G))
    (hM : ∀ S, M.IsBase S ↔ S ⊆ E(G) ∧ (G.restrict S).IsSpanningTree G) (hS : M.IsBase S) :
    externallyActive M S = {e | G.IsExternallyActive (G.restrict S) e} := by
  obtain ⟨hSE, hT⟩ := (hM S).1 hS
  have hE : E(G.restrict S) = S := Set.inter_eq_self_of_subset_right hSE
  ext e
  rw [mem_externallyActive_iff hS, Set.mem_ofPred_eq, Graph.IsExternallyActive, hE, hME,
    Set.mem_sdiff, and_assoc]
  refine and_congr_right fun he => and_congr_right fun heS => forall_congr' fun f => ?_
  rw [mem_fundCycle_iff hT he (by rwa [hE]), hE]
  have hSe : ∀ f, f ≠ e → (S ∪ {e}) \ {f} = insert e (S \ {f}) := fun f hf => by
    rw [Set.union_singleton, Set.insert_sdiff_singleton_comm hf.symm]
  refine ⟨fun h hf hne => ?_, fun h hf hb => ?_⟩
  · have hfb : M.IsBase (insert e (S \ {f})) := by
      rw [hSe f hne] at hf
      exact (hM _).2 ⟨Set.insert_subset he (Set.sdiff_subset.trans hSE), hf⟩
    by_cases hfS : f ∈ S
    · exact lt_of_le_of_ne (h hfS hfb) hne.symm
    · rw [Set.sdiff_singleton_eq_self hfS] at hfb
      exact absurd (hS.eq_of_subset_isBase hfb (Set.subset_insert _ _) ▸ Set.mem_insert e S) heS
  · have hne : f ≠ e := fun h => heS (h ▸ hf)
    refine (h ?_ hne).le
    rw [hSe f hne]
    exact ((hM _).1 hb).2

end Graphs

end Matroid

end Published3
