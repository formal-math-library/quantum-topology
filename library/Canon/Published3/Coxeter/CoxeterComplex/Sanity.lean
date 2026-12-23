/-
Tests of the Coxeter complex.
-/
import Canon.Lemmas.Links3.Coxeter.CoxeterComplex
import Mathlib.Data.Set.Card

/-!
# Tests for the Coxeter complex

A coset `w W_T` is a face of `u W_U` when it contains it.  The chambers, the largest simplices, are
the elements of the Coxeter group, and the vertices of a chamber are adjacent.  In rank one the
complex is a pair of points.  In rank two every vertex has two neighbours, so that the complex is a
polygon or a line.
-/

namespace Published3.CoxeterComplexSanity

open CoxeterComplex

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- **The order** is the reverse inclusion of cosets. -/
theorem le_iff {C D : CoxeterComplex cs} : C ≤ D ↔ elements D ⊆ elements C := Iff.rfl

/-- **The chambers** are the elements of the Coxeter group: the maximal simplices are the sets with
one element. -/
theorem isMax_iff {C : CoxeterComplex cs} : IsMax C ↔ ∃ w, elements C = {w} := by
  obtain ⟨w, T, rfl⟩ := exists_eq_coset C
  have h0 : ∀ u, elements (coset cs u ∅) = {u} := fun u => by
    ext g
    rw [mem_coset_iff, CoxeterSystem.parabolicSubgroup, Set.image_empty, Subgroup.closure_empty,
      Subgroup.mem_bot, inv_mul_eq_one, Set.mem_singleton_iff, eq_comm]
  constructor
  · intro h
    have h1 : coset cs w T = coset cs w ∅ :=
      h.eq_of_le (coset_le_coset_iff.2 ⟨Set.empty_subset _, by simp⟩)
    exact ⟨w, h1 ▸ h0 w⟩
  · rintro ⟨u, hu⟩ D hD
    obtain ⟨v, U, rfl⟩ := exists_eq_coset D
    have hv : v ∈ elements (coset cs w T) := hD (mem_coset_iff.2 (by simp))
    intro g (hg : g ∈ elements (coset cs w T))
    rw [hu, Set.mem_singleton_iff] at hv hg
    exact mem_coset_iff.2 (by simp [hv, hg])

/-- For every element there is a chamber, and its vertices are adjacent. -/
theorem adj_vertex (w : W) {s t : B} (h : s ≠ t) :
    (coxeterComplexGraph cs).Adj (vertex cs w s) (vertex cs w t) :=
  adj_vertex_iff.2 ⟨h, w, by simp, by simp⟩

/-- The subgroup of one simple reflection has two elements. -/
theorem mem_parabolicSubgroup_singleton {t : B} {g : W} :
    g ∈ cs.parabolicSubgroup {t} ↔ g = 1 ∨ g = cs.simple t := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [CoxeterSystem.parabolicSubgroup, Set.image_singleton] at h
    induction h using Subgroup.closure_induction with
    | mem x hx => exact .inr hx
    | one => exact .inl rfl
    | mul x y _ _ hx hy => rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
    | inv x _ hx => rcases hx with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact (Coxeter.simple_mem_parabolicSubgroup_iff cs).2 rfl

/-- **The Coxeter complex of rank one** consists of two points without an edge. -/
theorem coxeterComplexGraph_one (M : CoxeterMatrix (Fin 1)) :
    ∃ v w, v ≠ w ∧ (∀ u, u = v ∨ u = w) ∧ ¬ (coxeterComplexGraph M.toCoxeterSystem).Adj v w := by
  refine ⟨vertex _ 1 0, vertex _ (M.toCoxeterSystem.simple 0) 0, fun h => ?_, fun u => ?_,
    fun h => (adj_vertex_iff.1 h).1 rfl⟩
  · have h1 := (vertex_eq_vertex_iff.1 h).2
    rw [inv_one, one_mul] at h1
    exact (Coxeter.simple_mem_parabolicSubgroup_iff _).1 h1 rfl
  · obtain ⟨w, i, h⟩ := isAtom_iff.1 u.2
    obtain rfl := Subsingleton.elim i 0
    have hw : w ∈ M.toCoxeterSystem.parabolicSubgroup {0} := by
      have h1 : ({0} : Set (Fin 1)) = Set.univ :=
        Set.eq_univ_of_forall fun i => Subsingleton.elim i 0
      rw [h1, CoxeterSystem.parabolicSubgroup, Set.image_univ,
        CoxeterSystem.subgroup_closure_range_simple]
      exact Subgroup.mem_top w
    rcases mem_parabolicSubgroup_singleton.1 hw with rfl | rfl
    · exact .inl (Subtype.ext h)
    · exact .inr (Subtype.ext h)

/-- **In rank two** every vertex has two neighbours. -/
theorem ncard_neighborSet {M : CoxeterMatrix (Fin 2)} (cs : CoxeterSystem M W)
    (v : {v : CoxeterComplex cs // IsAtom v}) :
    ((coxeterComplexGraph cs).neighborSet v).ncard = 2 := by
  obtain ⟨w, s, h⟩ := isAtom_iff.1 v.2
  obtain rfl : v = vertex cs w s := Subtype.ext h
  obtain ⟨t, hst, ht⟩ : ∃ t, s ≠ t ∧ ({s}ᶜ : Set (Fin 2)) = {t} := by
    refine ⟨s + 1, by fin_cases s <;> decide, ?_⟩
    ext i
    fin_cases s <;> fin_cases i <;> simp
  refine Set.ncard_eq_two.2 ⟨vertex cs w t, vertex cs (w * cs.simple t) t, fun e => ?_, ?_⟩
  · have h1 := (vertex_eq_vertex_iff.1 e).2
    rw [inv_mul_cancel_left] at h1
    exact (Coxeter.simple_mem_parabolicSubgroup_iff _).1 h1 rfl
  · ext u
    obtain ⟨g, r, hu⟩ := isAtom_iff.1 u.2
    obtain rfl : u = vertex cs g r := Subtype.ext hu
    rw [SimpleGraph.mem_neighborSet, adj_vertex_iff, ht, Set.mem_insert_iff,
      Set.mem_singleton_iff, vertex_eq_vertex_iff, vertex_eq_vertex_iff]
    constructor
    · rintro ⟨hsr, x, hx, hgx⟩
      obtain rfl : r = t := ht.subset (Ne.symm hsr)
      rcases mem_parabolicSubgroup_singleton.1 hx with h1 | h1
      · obtain rfl := inv_mul_eq_one.1 h1
        exact .inl ⟨rfl, hgx⟩
      · obtain rfl := inv_mul_eq_iff_eq_mul.1 h1
        exact .inr ⟨rfl, hgx⟩
    · rintro (⟨rfl, h1⟩ | ⟨rfl, h1⟩)
      · exact ⟨hst, w, by simp, h1⟩
      · exact ⟨hst, _, mem_parabolicSubgroup_singleton.2 (.inr (inv_mul_cancel_left _ _)), h1⟩

end Published3.CoxeterComplexSanity
