/-
Tests for the flat colourings of the boundary of a simplex.
-/
import Canon.Published3.FiniteGauge.SphereColouring

/-!
# Tests for the flat colourings of the boundary of a simplex

* The colouring that belongs to the sequence `h` has the value `(h i)⁻¹ * h j` on the edge from the
  vertex `i + 1` to the vertex `j + 1`.
* The trivial colouring, and no other one, belongs to the constant sequence `1`.
* The boundary of the simplex of dimension four has `|G| ^ 4` flat colourings.
-/

namespace Published3.SphereColouringSanity

open TriangulationB

variable {n : ℕ} {G : Type*} [Group G]

/-- The value on an edge away from the first vertex. -/
theorem symm_apply_edge (h : Fin (n + 3) → G) {i j : Fin (n + 3)} (hij : i.succ < j.succ) :
    (flatColouringEquiv n G).symm h (simplexBoundaryEdge hij) = (h i)⁻¹ * h j := by
  have h1 := flatColouring_mul ((flatColouringEquiv n G).symm h) i.succ_pos hij
  have h2 (i) : (flatColouringEquiv n G).symm h (simplexBoundaryEdge i.succ_pos) = h i :=
    congrFun ((flatColouringEquiv n G).apply_symm_apply h) i
  rw [h2, h2] at h1
  exact eq_inv_mul_of_mul_eq h1

/-- The trivial colouring, and no other one, belongs to the trivial sequence. -/
theorem apply_eq_one_iff (g : (simplexBoundaryB (n + 2)).FlatColouring G) :
    flatColouringEquiv n G g = 1 ↔ ∀ e, g e = 1 := by
  refine ⟨fun h => ?_, fun h => funext fun i => h _⟩
  have h1 : (⟨fun _ => 1, fun _ => one_mul 1⟩ : (simplexBoundaryB (n + 2)).FlatColouring G) = g :=
    (flatColouringEquiv n G).injective (h.symm ▸ rfl)
  exact fun e => h1 ▸ rfl

/-- The boundary of the simplex of dimension four has `|G| ^ 4` flat colourings. -/
theorem card_flatColouring : Nat.card ((simplexBoundaryB 3).FlatColouring G) = Nat.card G ^ 4 := by
  rw [Nat.card_congr (flatColouringEquiv 1 G), Nat.card_fun, Nat.card_fin]

end Published3.SphereColouringSanity
