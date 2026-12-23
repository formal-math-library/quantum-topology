import Canon.Published2.RibbonGraph.Permutations
import Canon.CombinatorialMap.Basic
import Canon.Combinatorics.RibbonGraph.BollobasRiordan.Sanity
import Canon.Lemmas.RibbonGraph.ConnectedGenus

/-!
# Tests for ribbon graphs given by permutations
-/

namespace Published2.RibbonGraph.PermutationsSanity

open Combinatorics Combinatorics.RibbonGraph Combinatorics.RibbonGraph.BollobasRiordanSanity
open Equiv Equiv.Perm

variable {H : Type*}

/-! ### Vertices -/

/-- Without half-edges there is exactly one vertex. -/
theorem card_vertex_of_isEmpty [IsEmpty H] (σ₀ : Perm H) : Nat.card (Vertex σ₀) = 1 := by
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨?_⟩, ⟨Sum.inr ⟨inferInstance⟩⟩⟩
  rintro (p | p) (q | q)
  · exact isEmptyElim (Quotient.out p)
  · exact isEmptyElim (Quotient.out p)
  · exact isEmptyElim (Quotient.out q)
  · exact congrArg Sum.inr (PLift.down_injective rfl)

/-- With half-edges no vertex is isolated: every vertex is that of a half-edge. -/
theorem vertexOf_surjective [Nonempty H] (σ₀ : Perm H) : Function.Surjective (vertexOf σ₀) := by
  rintro (p | h)
  · obtain ⟨b, rfl⟩ := Quotient.exists_rep p
    exact ⟨b, rfl⟩
  · exact absurd h.down (not_isEmpty_of_nonempty H)

/-- With half-edges the vertices are counted by the cycles of the rotation, fixed points
included. -/
theorem card_vertex [Fintype H] [DecidableEq H] [Nonempty H] (σ₀ : Perm H) :
    Nat.card (Vertex σ₀) = Diagram.numCycles σ₀ := by
  rw [← card_cycles]
  refine (Nat.card_congr (Equiv.ofBijective
    (Sum.inl : Quotient (SameCycle.setoid σ₀) → Vertex σ₀) ⟨Sum.inl_injective, ?_⟩)).symm
  rintro (p | h)
  · exact ⟨p, rfl⟩
  · exact absurd h.down (not_isEmpty_of_nonempty H)

/-- Values. With four half-edges, the rotation through all of them has one vertex, the rotation
that exchanges two pairs has two, and the identity has four, with one half-edge at each. -/
theorem card_vertex_values :
    Nat.card (Vertex (finRotate 4)) = 1 ∧
      Nat.card (Vertex (swap (0 : Fin 4) 1 * swap 2 3)) = 2 ∧
      Nat.card (Vertex (1 : Perm (Fin 4))) = 4 := by
  simp only [card_vertex]
  decide

/-! ### The graph -/

/-- Every ribbon graph in which no vertex is isolated is given by its permutations: there is a
bijection of the vertices that respects the ends of the edges, and the cyclic orders and the edges
are the same. -/
theorem exists_equiv_ofPerms {V H : Type*} [Finite V] [Finite H] [Nonempty H]
    (G : RibbonGraph V H) (hV : Function.Surjective G.vert) (σ₁ : Perm H)
    (hσ : ∀ b, σ₁ b = G.flip b) (h : ∀ b, σ₁ (σ₁ b) = b) (h' : ∀ b, σ₁ b ≠ b) :
    ∃ e : Vertex G.next ≃ V, ∀ b, e ((ofPerms G.next σ₁ h h').vert b) = G.vert b ∧
      (ofPerms G.next σ₁ h h').flip b = G.flip b ∧ (ofPerms G.next σ₁ h h').next b = G.next b := by
  let f : Vertex G.next → V := Sum.elim
    (Quotient.lift G.vert fun a b e => (sameCycle_next_iff G a b).1 e)
    fun e => absurd e.down (not_isEmpty_of_nonempty H)
  refine ⟨Equiv.ofBijective f ⟨?_, fun v => ?_⟩, fun b => ⟨rfl, hσ b, rfl⟩⟩
  · intro p q e
    obtain ⟨a, rfl⟩ := vertexOf_surjective _ p
    obtain ⟨b, rfl⟩ := vertexOf_surjective _ q
    exact vertexOf_eq_iff.2 ((sameCycle_next_iff G a b).2 e)
  · obtain ⟨b, rfl⟩ := hV v
    exact ⟨vertexOf _ b, rfl⟩

/-- A combinatorial map of the library has the vertices of its rotation. -/
theorem exists_equiv_vertex_map {D V E F : Type*} [Finite D] [Nonempty D]
    (M : CombinatorialMapB D V E F) :
    ∃ e : Vertex M.rot ≃ V, ∀ d, e (vertexOf M.rot d) = M.vert d := by
  let f : Vertex M.rot → V := Sum.elim
    (Quotient.lift M.vert fun a b e => (M.vert_eq_iff a b).2 e)
    fun e => absurd e.down (not_isEmpty_of_nonempty D)
  refine ⟨Equiv.ofBijective f ⟨?_, fun v => ?_⟩, fun b => rfl⟩
  · intro p q e
    obtain ⟨a, rfl⟩ := vertexOf_surjective _ p
    obtain ⟨b, rfl⟩ := vertexOf_surjective _ q
    exact vertexOf_eq_iff.2 ((M.vert_eq_iff a b).1 e)
  · obtain ⟨b, rfl⟩ := M.vert_surjective v
    exact ⟨vertexOf _ b, rfl⟩

/-- The rotation determines the faces: two loops at one vertex whose half-edges `0, 1, 2, 3` follow
each other in this order lie on the sphere if each loop has neighbouring ends, and on the torus if
the ends of the two loops alternate. -/
theorem genus_ofPerms_two_loops :
    (ofPerms (finRotate 4) (swap 0 1 * swap 2 3) (by decide) (by decide)).genus = 0 ∧
      (ofPerms (finRotate 4) (swap 0 2 * swap 1 3) (by decide) (by decide)).genus = 1 := by
  have key : ∀ (σ : Perm (Fin 4)) (h : ∀ b, σ (σ b) = b) (h' : ∀ b, σ b ≠ b),
      (ofPerms (finRotate 4) σ h h').genus =
        (2 + 4 / 2 - (1 + Diagram.numCycles (finRotate 4 * σ))) / 2 := by
    intro σ h h'
    have hc := card_vertex_values.1
    have := Finite.card_le_one_iff_subsingleton.1 hc.le
    rw [genus_eq_of_connected _ (vertexOf_surjective _) σ (fun _ => rfl) (vertexOf _ 0)
      fun v => Or.inl (Subsingleton.elim _ _), hc, Fintype.card_fin]
    rfl
  rw [key, key]
  decide

/-- The graph without half-edges is a point on the sphere: it has one boundary component and genus
zero. -/
theorem genus_ofPerms_of_isEmpty (σ₀ σ₁ : Perm Empty) :
    (ofPerms σ₀ σ₁ (fun b => b.elim) fun b => b.elim).numBoundary Set.univ = 1 ∧
      (ofPerms σ₀ σ₁ (fun b => b.elim) fun b => b.elim).genus = 0 := by
  set G := ofPerms σ₀ σ₁ (fun b => b.elim) fun b => b.elim
  have hV := card_vertex_of_isEmpty σ₀
  have hE : Nat.card G.Edge = 0 := by
    have h : 2 * Nat.card G.Edge = 0 := (two_mul_card_edge G).trans Nat.card_of_isEmpty
    omega
  have hu : (Set.univ : Set G.Edge) = ∅ := Set.univ_eq_empty_iff.2
    ((Nat.card_eq_zero.1 hE).resolve_right fun h => h.not_finite inferInstance)
  have hb : G.numBoundary Set.univ = 1 := by rw [hu, numBoundary_empty, hV]
  have hg := two_mul_genus G
  rw [hb, hV, hE] at hg
  have hc : G.numComponentsOn Set.univ ≤ 1 := (Nat.sub_le _ _).trans hV.le
  exact ⟨hb, by omega⟩

end Published2.RibbonGraph.PermutationsSanity
