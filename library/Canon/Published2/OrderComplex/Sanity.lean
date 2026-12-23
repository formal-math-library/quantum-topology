import Canon.DefectTQFT.Orbifold.DualStratification
import Canon.Published2.OrderComplex
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Set.Card
import Mathlib.Tactic.IntervalCases

/-!
# Tests for the order complex

* The simplices are the sets of members of the strictly increasing finite sequences.
* Values: the number of simplices of each dimension for the smallest bounded graded poset that is
  not a lattice, as counted by Brady and McCammond, and the 24 tetrahedra into which the barycentric
  subdivision cuts a tetrahedron.
* Every nonempty finite set is a simplex exactly for a total order, and there are only vertices
  exactly for an antichain.
* The order complex is a flag complex, and reversing the order does not change it.
* The barycentric subdivision of a complex is the order complex of its set of faces.
-/

namespace Published2.OrderComplex.Sanity

variable {P : Type*} [PartialOrder P]

/-- A simplex is a nonempty finite set of elements any two of which are comparable. -/
theorem mem_iff {s : Finset P} :
    s ∈ orderComplex P ↔ s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x :=
  and_congr_right fun _ => ⟨fun h _ hx _ hy => h.total hx hy, fun h _ hx _ hy _ => h _ hx _ hy⟩

/-- A `k`-simplex is the set of members of a chain `x₀ < x₁ < ⋯ < x_k`. -/
theorem mem_iff_exists_strictMono {s : Finset P} {k : ℕ} (hs : s.card = k + 1) :
    s ∈ orderComplex P ↔ ∃ x : Fin (k + 1) → P, StrictMono x ∧ Set.range x = s := by
  classical
  constructor
  · rintro ⟨-, h⟩
    let := h.linearOrder
    let e : Fin (k + 1) ≃o s := Fintype.orderIsoFinOfCardEq s (by simpa using hs)
    exact ⟨fun i => e i, fun i j hij => e.strictMono hij,
      (e.surjective.range_comp Subtype.val).trans Subtype.range_val⟩
  · rintro ⟨x, hx, hxs⟩
    exact ⟨Finset.card_pos.1 (by omega), hxs ▸ hx.monotone.isChain_range⟩

/-- The number of `k`-simplices for a finite partially ordered set, as a number that can be
computed. -/
private theorem ncard_eq [Fintype P] [DecidableEq P] [DecidableLE P] (k : ℕ) :
    {s | s ∈ orderComplex P ∧ s.card = k + 1}.ncard =
      ((Finset.univ.powersetCard (k + 1)).filter
        fun s : Finset P => ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq, mem_iff, Finset.coe_filter, Finset.mem_powersetCard_univ]
  constructor
  · rintro ⟨⟨-, h⟩, hs⟩
    exact ⟨hs, h⟩
  · rintro ⟨hs, h⟩
    exact ⟨⟨Finset.card_pos.1 (by omega), h⟩, hs⟩

/-- The partially ordered set `0 < b, d < a, c < 1`: the smallest bounded graded one that is not a
lattice, as a set of subsets of a set with four elements. -/
abbrev Bowtie : Type :=
  {s : Finset (Fin 4) // s ∈ ({∅, {0}, {1}, {0, 1, 2}, {0, 1, 3}, {0, 1, 2, 3}} : Finset _)}

/-- The order complex of this partially ordered set has 6 vertices, 13 edges, 12 triangles and 4
tetrahedra, and no simplex of higher dimension. -/
theorem ncard_bowtie (k : ℕ) :
    {s | s ∈ orderComplex Bowtie ∧ s.card = k + 1}.ncard = [6, 13, 12, 4].getD k 0 := by
  rw [ncard_eq]
  by_cases hk : k < 6
  · interval_cases k <;> decide +kernel
  · have h6 : (Finset.univ : Finset Bowtie).card = 6 := by decide
    rw [Finset.powersetCard_eq_empty.2 (by omega), Finset.filter_empty, Finset.card_empty,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]

/-- The order complex of the faces of a tetrahedron has 24 tetrahedra, one for each flag of a
vertex, an edge, a triangle and the tetrahedron. -/
theorem ncard_tetrahedron :
    {s | s ∈ orderComplex {t : Finset (Fin 4) // t.Nonempty} ∧ s.card = 3 + 1}.ncard = 24 := by
  rw [ncard_eq]
  decide +kernel

/-- Every nonempty finite set is a simplex exactly when any two elements are comparable. -/
theorem eq_top_iff : orderComplex P = ⊤ ↔ ∀ x y : P, x ≤ y ∨ y ≤ x := by
  classical
  constructor
  · intro h x y
    have hxy : {x, y} ∈ orderComplex P := h ▸ Finset.insert_nonempty x {y}
    exact (mem_iff.1 hxy).2 x (by simp) y (by simp)
  · exact fun h => SetLike.ext fun s => mem_iff.trans (and_iff_left fun x _ y _ => h x y)

/-- The simplices are the vertices alone exactly when no two elements are comparable. -/
theorem eq_bot_iff : orderComplex P = ⊥ ↔ ∀ x y : P, x ≤ y → x = y := by
  classical
  constructor
  · intro h x y hxy
    obtain ⟨z, hz⟩ : {x, y} ∈ (⊥ : AbstractSimplicialComplex P) :=
      h ▸ mem_iff.2 ⟨by simp, by simp [hxy]⟩
    have hx : x ∈ ({z} : Finset P) := hz ▸ by simp
    have hy : y ∈ ({z} : Finset P) := hz ▸ by simp
    exact (Finset.mem_singleton.1 hx).trans (Finset.mem_singleton.1 hy).symm
  · refine fun h => SetLike.ext fun s => mem_iff.trans ⟨fun ⟨⟨x, hx⟩, hs⟩ => ⟨x, ?_⟩, ?_⟩
    · exact Finset.eq_singleton_iff_unique_mem.2
        ⟨hx, fun y hy => (hs y hy x hx).elim (h y x) fun hxy => (h x y hxy).symm⟩
    · rintro ⟨x, rfl⟩
      simp

/-- A nonempty finite set is a simplex as soon as any two of its elements span one. -/
theorem mem_of_forall_pair [DecidableEq P] {s : Finset P} (hs : s.Nonempty)
    (h : ∀ x ∈ s, ∀ y ∈ s, {x, y} ∈ orderComplex P) : s ∈ orderComplex P :=
  mem_iff.2 ⟨hs, fun x hx y hy => (mem_iff.1 (h x hx y hy)).2 x (by simp) y (by simp)⟩

/-- The reversed order has the same order complex. -/
theorem mem_orderDual {s : Finset P} :
    s.map OrderDual.toDual.toEmbedding ∈ orderComplex Pᵒᵈ ↔ s ∈ orderComplex P := by
  simp [mem_iff, or_comm]

/-- The barycentric subdivision of a complex is the order complex of its set of faces, ordered by
inclusion. -/
theorem barycentricSubdivision_eq {V : Type*} (K : PreAbstractSimplicialComplex V) :
    (DefectTQFT.barycentricSubdivision K).faces =
      Finset.map (.subtype _) '' (orderComplex K.faces).faces := by
  classical
  ext c
  constructor
  · rintro ⟨hc, hK, h⟩
    refine ⟨c.subtype _, mem_iff.2 ⟨?_, fun x hx y hy => ?_⟩, Finset.subtype_map_of_mem hK⟩
    · obtain ⟨x, hx⟩ := hc
      exact ⟨⟨x, hK x hx⟩, Finset.mem_subtype.2 hx⟩
    · exact h.total (Finset.mem_subtype.1 hx) (Finset.mem_subtype.1 hy)
  · rintro ⟨c, hc, rfl⟩
    refine ⟨hc.1.map, fun s hs => ?_, ?_⟩
    · obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hs
      exact x.2
    · rw [Finset.coe_map]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ -
      exact hc.2.total hx hy

end Published2.OrderComplex.Sanity
