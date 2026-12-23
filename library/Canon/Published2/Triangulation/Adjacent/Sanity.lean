import Canon.Published2.Triangulation.Adjacent
import Canon.Skein.QuantumTrace.Basic
import Canon.Topology.Surface.MarkedSurface.Triangulation

/-!
# Tests for adjacent triangles

* Adjacency is symmetric, and no triangle is adjacent to itself, even if two of its sides are glued.
* Two different triangles are adjacent exactly when the dual fat graph has an edge between them.
* Any two faces of a tetrahedron are adjacent; in a row of three triangles the outer ones are not,
  and neither are triangles that are not glued at all.
-/

namespace Published2.Triangulation.AdjacentSanity

variable {Δ : CombinatorialTriangulation} {f g : Δ.Face}

/-- Adjacency is symmetric. -/
theorem symm (h : AreAdjacent Δ f g) : AreAdjacent Δ g f := by
  obtain ⟨hne, i, j, hij⟩ := h
  exact ⟨hne.symm, j, i, hij.symm⟩

/-- Two different triangles are adjacent exactly when an edge of the dual fat graph joins them. -/
theorem areAdjacent_iff_dualPairing :
    AreAdjacent Δ f g ↔ f ≠ g ∧ ∃ i, (Δ.dualPairing (f, i)).1 = g := by
  refine and_congr_right fun hne => exists_congr fun i => ?_
  unfold CombinatorialTriangulation.dualPairing
  constructor
  · rintro ⟨j, hij⟩
    have h : ∃ q : Δ.Face × Fin 3, q ≠ (f, i) ∧ Δ.side q.1 q.2 = Δ.side f i :=
      ⟨(g, j), fun h => hne (congrArg Prod.fst h).symm, hij.symm⟩
    rw [dif_pos h]
    obtain ⟨h1, h2⟩ := h.choose_spec
    by_contra hg
    have hcard := Δ.card_side (Δ.side f i)
    let v : Fin 3 → {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = Δ.side f i} :=
      ![⟨(f, i), rfl⟩, ⟨(g, j), hij.symm⟩, ⟨h.choose, h2⟩]
    have hv : Function.Injective v := by
      have h01 : v 0 ≠ v 1 := fun e => hne (congrArg (fun p => p.1.1) e)
      have h02 : v 0 ≠ v 2 := fun e => h1 (congrArg Subtype.val e).symm
      have h12 : v 1 ≠ v 2 := fun e => hg (congrArg (fun p => p.1.1) e).symm
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab ‹_› | exact absurd hab.symm ‹_›
    have := Nat.card_le_card_of_injective v hv
    rw [Nat.card_fin] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcard
    omega
  · intro h
    split_ifs at h with h'
    · exact ⟨h'.choose.2, by rw [← h]; exact h'.choose_spec.2.symm⟩
    · exact absurd h hne

/-- The surface of a tetrahedron: four triangles, six edges. -/
abbrev tetrahedron : CombinatorialTriangulation where
  Edge := Fin 6
  Face := Fin 4
  side := ![![3, 5, 4], ![2, 5, 1], ![0, 4, 2], ![1, 3, 0]]
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- **Example.** Any two different faces of a tetrahedron are adjacent. -/
theorem areAdjacent_tetrahedron (f g : Fin 4) : AreAdjacent tetrahedron f g ↔ f ≠ g := by
  unfold AreAdjacent
  revert f g
  decide

/-- A row of three triangles, each glued to the next one. -/
abbrev strip : CombinatorialTriangulation where
  Edge := Fin 7
  Face := Fin 3
  side := ![![0, 1, 2], ![2, 3, 4], ![4, 5, 6]]
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- **Example.** In a row of three triangles the first two are adjacent, the outer two are not. -/
theorem areAdjacent_strip : AreAdjacent strip (0 : Fin 3) (1 : Fin 3) ∧
    ¬ AreAdjacent strip (0 : Fin 3) (2 : Fin 3) := by
  unfold AreAdjacent
  decide

/-- A single triangle two of whose sides are glued to each other. -/
abbrev folded : CombinatorialTriangulation where
  Edge := Fin 2
  Face := Fin 1
  side := ![![0, 0, 1]]
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- **Non-example.** A triangle two of whose sides are glued is not adjacent to itself. -/
theorem not_areAdjacent_folded (f : Fin 1) : ¬ AreAdjacent folded f f := fun h => h.1 rfl

/-- **Non-example.** Triangles that are not glued are not adjacent. -/
theorem not_areAdjacent_disjointTriangles {Φ : Type} [Fintype Φ] [DecidableEq Φ] (f g : Φ) :
    ¬ AreAdjacent (.disjointTriangles Φ) f g := fun ⟨hne, _, _, h⟩ => hne (congrArg Prod.fst h)

end Published2.Triangulation.AdjacentSanity
