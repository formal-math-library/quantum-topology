import Canon.Published3.Combinatorics.InnerVertexBoundary
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Tests for the inner vertex boundary
-/

namespace Published3

open Set SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {Ω : Set V}

/-- The inner boundary is a part of the set. -/
theorem innerVertexBoundary_subset : innerVertexBoundary G Ω ⊆ Ω :=
  sep_subset ..

/-- A walk that leaves `Ω` meets the inner boundary. -/
theorem exists_mem_innerVertexBoundary {v w : V} (p : G.Walk v w) (hv : v ∈ Ω) (hw : w ∉ Ω) :
    ∃ x ∈ p.support, x ∈ innerVertexBoundary G Ω := by
  induction p with
  | nil => exact absurd hv hw
  | cons h p ih =>
    rename_i u v w
    by_cases hv' : v ∈ Ω
    · obtain ⟨x, hx, hxb⟩ := ih hv' hw
      exact ⟨x, List.mem_cons_of_mem _ hx, hxb⟩
    · exact ⟨u, by simp, hv, v, h, hv'⟩

/-- In a connected graph only the empty set and the set of all vertices have no inner boundary. -/
theorem innerVertexBoundary_eq_empty_iff (hG : G.Preconnected) :
    innerVertexBoundary G Ω = ∅ ↔ Ω = ∅ ∨ Ω = univ := by
  constructor
  · intro h
    by_contra! hne
    obtain ⟨v, hv⟩ := hne.1
    obtain ⟨w, hw⟩ := (ne_univ_iff_exists_notMem Ω).1 hne.2
    obtain ⟨x, -, hx⟩ := exists_mem_innerVertexBoundary (hG v w).some hv hw
    exact notMem_empty x (h ▸ hx)
  · rintro (rfl | rfl)
    · exact subset_empty_iff.1 innerVertexBoundary_subset
    · exact eq_empty_of_forall_notMem fun v ⟨_, w, _, hw⟩ => hw (mem_univ w)

/-- Isomorphisms of graphs carry inner boundaries to inner boundaries. -/
theorem innerVertexBoundary_image (e : G ≃g H) :
    innerVertexBoundary H (e '' Ω) = e '' innerVertexBoundary G Ω := by
  ext w
  obtain ⟨v, rfl⟩ := e.surjective w
  simp only [innerVertexBoundary, mem_ofPred_eq, e.injective.mem_set_image]
  refine and_congr_right fun _ => ⟨fun ⟨x, hx, hxΩ⟩ => ?_, fun ⟨x, hx, hxΩ⟩ =>
    ⟨e x, e.map_adj_iff.2 hx, fun h => hxΩ (e.injective.mem_set_image.1 h)⟩⟩
  obtain ⟨y, rfl⟩ := e.surjective x
  exact ⟨y, e.map_adj_iff.1 hx, fun h => hxΩ (mem_image_of_mem _ h)⟩

/-- In the Cayley graph of a group the inner boundary consists of the elements of `Ω` that leave
`Ω` when multiplied by a generator or by the inverse of a generator. -/
theorem mem_innerVertexBoundary_mulCayley {K : Type*} [Group K] {S Ω : Set K} {g : K} :
    g ∈ innerVertexBoundary (mulCayley S) Ω ↔ g ∈ Ω ∧ ∃ s ∈ S, g * s ∉ Ω ∨ g * s⁻¹ ∉ Ω := by
  refine and_congr_right fun hg => ⟨?_, ?_⟩
  · rintro ⟨w, h, hw⟩
    obtain ⟨-, s, hs, rfl | rfl⟩ := (mulCayley_adj' S g w).1 h
    · exact ⟨s, hs, Or.inl hw⟩
    · exact ⟨s, hs, Or.inr (by rwa [mul_inv_cancel_right])⟩
  · rintro ⟨s, hs, h | h⟩
    · exact ⟨_, (mulCayley_adj' S g _).2 ⟨fun e => h (by rwa [← e]), s, hs, Or.inl rfl⟩, h⟩
    · exact ⟨_, (mulCayley_adj' S g _).2 ⟨fun e => h (by rwa [← e]), s, hs, Or.inr (by simp)⟩, h⟩

/-- The inner boundary of an interval of integers consists of its two end points. -/
theorem innerVertexBoundary_Icc {a b : ℤ} (hab : a ≤ b) :
    innerVertexBoundary (addCayley {(1 : ℤ)}) (Icc a b) = {a, b} := by
  ext n
  simp only [innerVertexBoundary, addCayley_adj', mem_singleton_iff, exists_eq_left, mem_ofPred_eq,
    mem_Icc, mem_insert_iff]
  constructor
  · rintro ⟨hn, w, ⟨-, h⟩, hw⟩
    omega
  · rintro (rfl | rfl)
    · exact ⟨by omega, n - 1, by omega, by omega⟩
    · exact ⟨by omega, n + 1, by omega, by omega⟩

/-- In a complete graph every vertex of a proper subset lies on the inner boundary. -/
theorem innerVertexBoundary_top (h : Ω ≠ univ) : innerVertexBoundary ⊤ Ω = Ω := by
  obtain ⟨w, hw⟩ := (ne_univ_iff_exists_notMem Ω).1 h
  exact innerVertexBoundary_subset.antisymm fun v hv => ⟨hv, w, fun e => hw (e ▸ hv), hw⟩

end Published3
