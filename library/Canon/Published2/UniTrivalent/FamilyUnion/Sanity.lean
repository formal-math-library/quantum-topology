/-
Tests for the disjoint union of a finite family of uni-trivalent graphs.
-/
import Canon.Jacobi.Operations
import Canon.Lemmas.Jacobi.Sum
import Canon.Lemmas.Links2.UniTrivalent.FamilyUnion
import Canon.Published2.JacobiDiagram.DisjointUnion
import Canon.Published2.UniTrivalent.FamilyUnion

/-!
# Tests for the disjoint union of a finite family of uni-trivalent graphs

* The edges, in general and for two tripods.
* For two graphs it is the disjoint union of two graphs, for one graph the graph, and for no graph
  the empty diagram.
* No edge joins two graphs of the family.
-/

namespace Published2.UniTrivalent.FamilyUnionSanity

open Jacobi

section General

variable {ι : Type*} [Finite ι] {V L : ι → Type*} (D : ∀ i, Diagram (V i) (L i))

/-- An edge of the graph number `i` between two trivalent vertices. -/
theorem pair_vertex_vertex {i : ι} {v w : V i} {k l : Fin 3}
    (h : (D i).pair (.inl (v, k)) = .inl (w, l)) :
    (familyUnion D).pair (.inl (⟨i, v⟩, k)) = .inl (⟨i, w⟩, l) :=
  (familyUnion_pair D i (.inl (v, k))).trans (by rw [h]; rfl)

/-- An edge of the graph number `i` between a trivalent vertex and a leg. -/
theorem pair_vertex_leg {i : ι} {v : V i} {k : Fin 3} {l : L i}
    (h : (D i).pair (.inl (v, k)) = .inr l) :
    (familyUnion D).pair (.inl (⟨i, v⟩, k)) = .inr ⟨i, l⟩ :=
  (familyUnion_pair D i (.inl (v, k))).trans (by rw [h]; rfl)

/-- An edge of the graph number `i` between two legs. -/
theorem pair_leg_leg {i : ι} {l m : L i} (h : (D i).pair (.inr l) = .inr m) :
    (familyUnion D).pair (.inr ⟨i, l⟩) = .inr ⟨i, m⟩ :=
  (familyUnion_pair D i (.inr l)).trans (by rw [h]; rfl)

/-- No edge joins two graphs of the family. -/
theorem fst_pair (x : HalfEdge (Σ i, V i) (Σ i, L i)) :
    ((halfEdgeEquiv V L).symm ((familyUnion D).pair x)).1 = ((halfEdgeEquiv V L).symm x).1 := by
  obtain ⟨⟨i, x⟩, rfl⟩ := (halfEdgeEquiv V L).surjective x
  rw [familyUnion_pair, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end General

/-- Two sets, numbered by `false` and `true`. -/
def boolEquiv (V : Bool → Type*) : (Σ b, V b) ≃ V false ⊕ V true where
  toFun
    | ⟨false, v⟩ => .inl v
    | ⟨true, v⟩ => .inr v
  invFun := Sum.elim (Sigma.mk false) (Sigma.mk true)
  left_inv := by rintro ⟨_ | _, v⟩ <;> rfl
  right_inv := by rintro (v | v) <;> rfl

/-- For a family of two graphs it is the disjoint union of two graphs. -/
theorem familyUnion_bool {V L : Bool → Type*} (D : ∀ b, Diagram (V b) (L b)) :
    (familyUnion D).map (Equiv.sumCongr (Equiv.prodCongr (boolEquiv V) (Equiv.refl (Fin 3)))
      (boolEquiv L)) = JacobiDiagram.disjointUnion (D false) (D true) := by
  ext x
  obtain ⟨y, rfl⟩ := (Equiv.sumCongr (Equiv.prodCongr (boolEquiv V) (Equiv.refl (Fin 3)))
    (boolEquiv L)).surjective x
  obtain ⟨⟨b, z⟩, rfl⟩ := (halfEdgeEquiv V L).surjective y
  rw [Diagram.map_pair_apply, familyUnion_pair]
  have h₀ : ∀ z, Equiv.sumCongr (Equiv.prodCongr (boolEquiv V) (Equiv.refl (Fin 3))) (boolEquiv L)
      (halfEdgeEquiv V L ⟨false, z⟩) = Diagram.sumEquiv _ _ _ _ (.inl z) := by
    rintro (⟨v, k⟩ | l) <;> rfl
  have h₁ : ∀ z, Equiv.sumCongr (Equiv.prodCongr (boolEquiv V) (Equiv.refl (Fin 3))) (boolEquiv L)
      (halfEdgeEquiv V L ⟨true, z⟩) = Diagram.sumEquiv _ _ _ _ (.inr z) := by
    rintro (⟨v, k⟩ | l) <;> rfl
  cases b
  · rw [h₀, h₀, JacobiDiagram.disjointUnion, Diagram.sum_pair_inl]
  · rw [h₁, h₁, JacobiDiagram.disjointUnion, Diagram.sum_pair_inr]

/-- For a family of one graph it is this graph. -/
theorem familyUnion_unit {V L : Type*} (D : Diagram V L) :
    (familyUnion fun _ : Unit => D).map (Equiv.sumCongr
      (Equiv.prodCongr (Equiv.uniqueSigma fun _ : Unit => V) (Equiv.refl (Fin 3)))
      (Equiv.uniqueSigma fun _ : Unit => L)) = D := by
  ext x
  have h : ∀ z, Equiv.sumCongr
      (Equiv.prodCongr (Equiv.uniqueSigma fun _ : Unit => V) (Equiv.refl (Fin 3)))
      (Equiv.uniqueSigma fun _ : Unit => L)
        (halfEdgeEquiv (fun _ : Unit => V) (fun _ => L) ⟨(), z⟩) = z := by
    rintro (⟨v, k⟩ | l) <;> rfl
  rw [← h x, Diagram.map_pair_apply, familyUnion_pair, h, h]

/-- For a family without members it is the empty diagram. -/
theorem familyUnion_empty (D : ∀ _ : Empty, Diagram Empty Empty) :
    (familyUnion D).map (Equiv.sumCongr
      (Equiv.prodCongr (Equiv.equivOfIsEmpty (Σ _ : Empty, Empty) Empty) (Equiv.refl (Fin 3)))
      (Equiv.equivOfIsEmpty (Σ _ : Empty, Empty) Empty)) = JacobiDiagram.empty := by
  ext x
  rcases x with ⟨v, -⟩ | l <;> [exact v.elim; exact l.elim]

/-- The disjoint union of two tripods: at the vertex of each of them the half-edge `k` is joined to
the leg `k` of the same tripod. -/
theorem pair_tripods : ∀ (b : Bool) (k : Fin 3),
    (familyUnion fun _ : Bool => Diagram.tripod).pair (.inl (⟨b, 0⟩, k)) = .inr ⟨b, k⟩ := by
  decide

end Published2.UniTrivalent.FamilyUnionSanity
