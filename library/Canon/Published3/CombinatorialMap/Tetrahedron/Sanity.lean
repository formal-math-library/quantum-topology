/-
Tests for the combinatorial map of the tetrahedron.
-/
import Canon.CombinatorialMap.Branching
import Canon.Published3.CombinatorialMap.Tetrahedron
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.GroupTheory.Perm.Sign

/-!
# Tests

* The values at the darts, in terms of the even permutations of the corners.
* The map is a sphere with four vertices of valence three, six edges and four triangles.
* Any two corners are joined by one edge.
-/

namespace Published3.CombinatorialMap.TetrahedronSanity

/-- The **orientation**: if `f`, `a`, `b`, `c` is an even permutation of the corners, then the face
opposite to `f` lies to the left of the dart from `a` to `b`, and the next dart at `a` runs to its
third corner `c`. -/
theorem face_eq_and_rot_eq : ∀ σ : Equiv.Perm (Fin 4), σ.sign = 1 → ∀ d,
    d.toProd = (σ 1, σ 2) → tetrahedron.face d = σ 0 ∧ tetrahedron.vert d = σ 1 ∧
      (tetrahedron.rot d).toProd = (σ 1, σ 3) := by
  decide +kernel

/-- There is one dart from any corner to any other one. -/
theorem existsUnique_dart : ∀ a b : Fin 4, a ≠ b → ∃! d, tetrahedron.vert d = a ∧
    tetrahedron.vert (tetrahedron.flip d) = b := by
  unfold ExistsUnique
  decide +kernel

/-- The edge of a dart joins its two corners. -/
theorem edge_eq (d : (⊤ : SimpleGraph (Fin 4)).Dart) : (tetrahedron.edge d : Sym2 (Fin 4)) =
    s(tetrahedron.vert d, tetrahedron.vert (tetrahedron.flip d)) :=
  rfl

/-- Three edges meet at each corner. -/
theorem isTrivalent : tetrahedron.IsTrivalent := by
  decide +kernel

/-- The faces are triangles. -/
theorem isTrivalent_dual : tetrahedron.dual.IsTrivalent := by
  decide +kernel

/-- The surface is the **sphere**. -/
theorem hasGenus_zero : tetrahedron.HasGenus 0 := by
  refine ⟨⟨⟨(0, 1), by decide⟩⟩, fun d d' => ?_, ?_⟩
  · have h : ∀ d d', ∃ i j : Fin 3, ∃ e : Fin 2, (tetrahedron.rot ^ (i : ℕ) *
        tetrahedron.flip ^ (e : ℕ) * tetrahedron.rot ^ (j : ℕ)) d = d' := by decide +kernel
    obtain ⟨i, j, e, h⟩ := h d d'
    have hr : tetrahedron.rot ∈ Subgroup.closure {tetrahedron.rot, tetrahedron.flip} :=
      Subgroup.subset_closure (.inl rfl)
    have hf : tetrahedron.flip ∈ Subgroup.closure {tetrahedron.rot, tetrahedron.flip} :=
      Subgroup.subset_closure (.inr rfl)
    exact ⟨_, mul_mem (mul_mem (pow_mem hr _) (pow_mem hf _)) (pow_mem hr _), h⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    rfl

end Published3.CombinatorialMap.TetrahedronSanity
