import Canon.Lemmas.Links2.GluingFlag.Simplices
import Canon.Models.DoubledTetrahedron
import Canon.Published2.GluingFlag.Basic
import Canon.Topology.PiecewiseLinear.Pachner.Sanity

/-!
# Tests for the flags of a gluing of tetrahedra

The four involutions are those of a generalized map: they have no fixed points, those with numbers
at least two apart commute, and the others satisfy the relations of the flags of a tetrahedron.
They determine the gluing.  The cells are the vertices, edges, triangles and tetrahedra.
-/

namespace Published2.GluingFlag.Sanity

universe u

open Equiv

variable {τ : Type u} (g : TetrahedralGluing τ)

/-- A tetrahedron has 24 flags. -/
theorem card_flag : Nat.card (Flag τ) = Nat.card τ * 24 := by
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Perm (Fin 4)), Fintype.card_perm]
  rfl

/-- The involution numbered `3` passes to the tetrahedron behind the triangle of a flag, and the
last vertex of the new flag is the one opposite the triangle there. -/
theorem adjacent_three_fst (F : Flag τ) :
    ((adjacent g 3 F).1, (adjacent g 3 F).2 3) = g.partner (F.1, F.2 3) :=
  Prod.ext rfl (g.vertexMap_self _)

/-- In a tetrahedron the involutions numbered `1` and `2` keep the vertex of a flag, those numbered
`0` and `2` the edge, and those numbered `0` and `1` the triangle. -/
theorem adjacent_keeps (F : Flag τ) :
    ((adjacent g 1 F).2 0 = F.2 0 ∧ (adjacent g 2 F).2 0 = F.2 0) ∧
      (s((adjacent g 0 F).2 0, (adjacent g 0 F).2 1) = s(F.2 0, F.2 1) ∧
        s((adjacent g 2 F).2 0, (adjacent g 2 F).2 1) = s(F.2 0, F.2 1)) ∧
      (adjacent g 0 F).2 3 = F.2 3 ∧ (adjacent g 1 F).2 3 = F.2 3 :=
  ⟨⟨rfl, rfl⟩, ⟨Sym2.eq_swap, rfl⟩, rfl, rfl⟩

/-- The involutions are involutions. -/
theorem adjacent_adjacent (j : Fin 4) (F : Flag τ) : adjacent g j (adjacent g j F) = F :=
  (adjacent g j).symm_apply_apply F

/-- No involution fixes a flag. -/
theorem adjacent_ne (j : Fin 4) (F : Flag τ) : adjacent g j F ≠ F := GluingFlag.adjacent_ne j F

/-- Involutions whose numbers are at least two apart commute. -/
theorem adjacent_comm {i j : Fin 4} (h : (i : ℕ) + 2 ≤ j) (F : Flag τ) :
    adjacent g i (adjacent g j F) = adjacent g j (adjacent g i F) := by
  have hi : i ≠ 3 := by
    rintro rfl
    revert j
    decide
  by_cases hj : j = 3
  · subst hj
    have : (F.2 * swap i (i + 1)) 3 = F.2 3 := by
      have : ∀ i : Fin 4, (i : ℕ) + 2 ≤ 3 → swap i (i + 1) 3 = 3 := by decide
      exact congrArg F.2 (this i h)
    simp only [adjacent_of_ne hi, adjacent_three, this, mul_assoc]
  · have : ∀ i j : Fin 4, (i : ℕ) + 2 ≤ j → j ≠ 3 →
        swap j (j + 1) * swap i (i + 1) = swap i (i + 1) * swap j (j + 1) := by decide
    simp only [adjacent_of_ne hi, adjacent_of_ne hj, mul_assoc, this i j h hj]

/-- A triangle has three vertices: its six flags are joined in a ring by the first two
involutions. -/
theorem adjacent_zero_one (F : Flag τ) :
    adjacent g 0 (adjacent g 1 (adjacent g 0 F)) = adjacent g 1 (adjacent g 0 (adjacent g 1 F)) :=
  Prod.ext rfl (by
    have : swap (0 : Fin 4) 1 * (swap 1 2 * swap 0 1) = swap 1 2 * (swap 0 1 * swap 1 2) := by decide
    exact (mul_assoc _ _ _).trans ((mul_assoc _ _ _).trans
      ((congrArg (F.2 * ·) this).trans ((mul_assoc _ _ _).trans (mul_assoc _ _ _)).symm)))

/-- Three triangles of a tetrahedron meet in a vertex. -/
theorem adjacent_one_two (F : Flag τ) :
    adjacent g 1 (adjacent g 2 (adjacent g 1 F)) = adjacent g 2 (adjacent g 1 (adjacent g 2 F)) :=
  Prod.ext rfl (by
    have : swap (1 : Fin 4) 2 * (swap 2 3 * swap 1 2) = swap 2 3 * (swap 1 2 * swap 2 3) := by decide
    exact (mul_assoc _ _ _).trans ((mul_assoc _ _ _).trans
      ((congrArg (F.2 * ·) this).trans ((mul_assoc _ _ _).trans (mul_assoc _ _ _)).symm)))

/-- The last involution determines the gluing. -/
theorem eq_of_adjacent_three {g' : TetrahedralGluing τ} (h : adjacent g 3 = adjacent g' 3) :
    g = g' := by
  have key : ∀ f : τ × Fin 4, g.partner f = g'.partner f ∧ g.vertexMap f = g'.vertexMap f := by
    rintro ⟨t, a⟩
    have h' : adjacent g 3 (t, swap a 3) = adjacent g' 3 (t, swap a 3) := by rw [h]
    have h3 : swap a 3 3 = a := swap_apply_right a 3
    constructor
    · have := congrArg (fun F : Flag τ => (F.1, F.2 3)) h'
      simpa only [adjacent_three_fst, h3] using this
    · have := congrArg Prod.snd h'
      simp only [adjacent_three, h3] at this
      exact mul_right_cancel this
  have hp : g.partner = g'.partner := funext fun f => (key f).1
  have hm : g.vertexMap = g'.vertexMap := funext fun f => (key f).2
  cases g
  cases g'
  congr

/-- The flags with the same vertex in the glued space are a cell of dimension zero. -/
theorem cell_vertex {F F' : Flag τ} :
    Cell.mk g {0}ᶜ F = Cell.mk g {0}ᶜ F' ↔ g.vertex F.1 (F.2 0) = g.vertex F'.1 (F'.2 0) :=
  vertex_eq_iff.symm

/-- The flags with the same edge in the glued space are a cell of dimension one. -/
theorem cell_edge {F F' : Flag τ} : Cell.mk g {1}ᶜ F = Cell.mk g {1}ᶜ F' ↔
    g.edge F.1 (F.2 0) (F.2 1) (F.2.injective.ne (by decide)) =
      g.edge F'.1 (F'.2 0) (F'.2 1) (F'.2.injective.ne (by decide)) :=
  edge_eq_iff.symm

/-- The flags with the same triangle in the glued space are a cell of dimension two. -/
theorem cell_face {F F' : Flag τ} : Cell.mk g {2}ᶜ F = Cell.mk g {2}ᶜ F' ↔
    (Quot.mk _ (F.1, F.2 3) : g.Face) = Quot.mk _ (F'.1, F'.2 3) :=
  face_eq_iff.symm

/-- The flags of one tetrahedron are a cell of dimension three. -/
theorem cell_tetrahedron {F F' : Flag τ} : Cell.mk g {3}ᶜ F = Cell.mk g {3}ᶜ F' ↔ F.1 = F'.1 :=
  tetrahedron_eq_iff.symm

/-- There is one cell of dimension three for each tetrahedron. -/
theorem nonempty_cell_equiv : Nonempty (Cell g {3}ᶜ ≃ τ) :=
  ⟨Cell.equiv (fun F => F.1) (fun t => ⟨(t, 1), rfl⟩) tetrahedron_eq_iff⟩

/-- The orbits under no involution at all are the flags. -/
theorem cell_empty {F F' : Flag τ} : Cell.mk g ∅ F = Cell.mk g ∅ F' ↔ F = F' :=
  ⟨eq_of_mk_eq (f := id) fun _ h => h.elim, congrArg _⟩

/-- The four neighbours of a flag of the triangulation of the figure-eight knot complement by two
tetrahedra.  The last one lies in the other tetrahedron. -/
theorem adjacent_figureEight :
    adjacent TetrahedralGluing.Sanity.figureEightGluing 0 (0, 1) = (0, swap 0 1) ∧
      adjacent TetrahedralGluing.Sanity.figureEightGluing 1 (0, 1) = (0, swap 1 2) ∧
      adjacent TetrahedralGluing.Sanity.figureEightGluing 2 (0, 1) = (0, swap 2 3) ∧
      adjacent TetrahedralGluing.Sanity.figureEightGluing 3 (0, 1) =
        (1, TetrahedralGluing.Sanity.figureEightGluing.vertexMap (0, 3)) := by
  decide

/-- The triangulation of the figure-eight knot complement by two tetrahedra has one vertex. -/
theorem subsingleton_cell_figureEight :
    Subsingleton (Cell TetrahedralGluing.Sanity.figureEightGluing {0}ᶜ) := by
  refine ⟨fun c c' => ?_⟩
  obtain ⟨F, rfl⟩ := c.exists_mk
  obtain ⟨F', rfl⟩ := c'.exists_mk
  exact vertex_eq_iff.1 (TetrahedralGluing.Sanity.figureEightGluing_vertex_eq _ _ _ _)

/-- In the double of a tetrahedron the four vertices of one copy are different. -/
theorem cell_double_ne {σ σ' : Perm (Fin 4)} (h : σ 0 ≠ σ' 0) :
    Cell.mk Canon.Models.DoubledTetrahedron.doubleGluing {0}ᶜ (0, σ) ≠ Cell.mk _ {0}ᶜ (0, σ') :=
  fun h' => h (Canon.Models.DoubledTetrahedron.vertex_zero_injective (vertex_eq_iff.2 h'))

end Published2.GluingFlag.Sanity
