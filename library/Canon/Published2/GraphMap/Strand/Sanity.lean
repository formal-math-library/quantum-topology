import Canon.Lemmas.Links2.Graph.ExampleMap
import Canon.Lemmas.Links2.Graph.GraphMap
import Canon.Published2.GraphMap.Strand
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for strands

For the map `a ↦ b a b⁻¹ a`, `b ↦ a` of the rose with two petals, the petal `a` has four strands in
each direction and `b` has one.  The number of strands is the sum of the lengths of the paths, and
the edges over which the strands of an edge lie are, in order, the path of the edge.
-/

namespace Published2.GraphMap.StrandSanity

/-- Value. The third strand of `a` lies over `b⁻¹`, the second one over `a`. -/
theorem over_exampleMap :
    over exampleMap ⟨(false, true), 2, by decide⟩ = (true, false) ∧
      over exampleMap ⟨(false, true), 1, by decide⟩ = (false, true) :=
  ⟨rfl, rfl⟩

/-- Example. The petal `b`, which is taken to one edge, has exactly one strand. -/
theorem existsUnique_strand : ∃! s : exampleMap.Strand, s.edge = (true, true) := by
  refine ⟨⟨(true, true), 0, by decide⟩, rfl, ?_⟩
  rintro ⟨e, i, hi⟩ rfl
  exact Strand.ext rfl (Nat.lt_one_iff.1 hi)

/-- Example. A map that takes every edge to a vertex has no strand. -/
theorem isEmpty_strand {V L W K : Type*} {Γ : LinkGraph V L} {Δ : LinkGraph W K}
    (f : GraphMap Γ Δ) (hf : ∀ e, f.onEdge e = []) : IsEmpty f.Strand :=
  ⟨fun s => absurd s.index_lt (by simp [hf])⟩

variable {V L W K : Type*} {Γ : LinkGraph V L} {Δ : LinkGraph W K} (f : GraphMap Γ Δ)

/-- The strands are the pairs of an oriented edge and a position in its path. -/
def strandEquiv : f.Strand ≃ Σ e, Fin (f.onEdge e).length where
  toFun s := ⟨s.edge, s.index, s.index_lt⟩
  invFun s := ⟨s.1, s.2, s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Property. The number of strands is the sum of the lengths of the paths of the oriented edges. -/
theorem card_strand [Fintype L] : Nat.card f.Strand = ∑ e, (f.onEdge e).length := by
  rw [Nat.card_congr (strandEquiv f), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp

/-- Value. The map `a ↦ b a b⁻¹ a`, `b ↦ a` has ten strands, five in each direction. -/
theorem card_strand_exampleMap : Nat.card exampleMap.Strand = 10 := by
  rw [card_strand]
  decide

/-- Property. The edges over which the strands of an edge lie form, in order, its path. -/
theorem ofFn_over (e : L) :
    List.ofFn (fun i : Fin (f.onEdge e).length => f.over ⟨e, i, i.2⟩) = f.onEdge e :=
  List.ext_getElem (by simp) fun i _ _ => by simp [over]

/-- Property. The strands of the identity are the oriented edges, and each lies over itself. -/
theorem bijective_over_id : Function.Bijective (id Γ).over ∧ ∀ s, (id Γ).over s = s.edge := by
  have h : ∀ s : (id Γ).Strand, s.index = 0 := fun s => Nat.lt_one_iff.1 s.index_lt
  have h' : ∀ s, (id Γ).over s = s.edge := fun s => by simp [over, id, h]
  refine ⟨⟨fun s t hst => Strand.ext ?_ ((h s).trans (h t).symm),
    fun e => ⟨⟨e, 0, Nat.one_pos⟩, rfl⟩⟩, h'⟩
  rwa [h', h'] at hst

end Published2.GraphMap.StrandSanity
