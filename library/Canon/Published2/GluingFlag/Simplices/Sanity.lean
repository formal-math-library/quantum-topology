import Canon.Models.DoubledTetrahedron
import Canon.Published2.GluingFlag.Simplices
import Canon.Topology.PiecewiseLinear.Pachner.Sanity

/-!
# Tests for the simplices of a gluing as cells of flags

The bijections take the cell of a flag to the simplex of the flag.  They count the simplices of the
triangulation of the figure-eight knot complement, which has two edges and four triangles, and of
the double of a tetrahedron. -/

namespace Published2.GluingFlag.SimplicesSanity

universe u

open Equiv

variable {τ : Type u} (g : TetrahedralGluing τ)

/-- The vertex of a flag is the first one of its ordering. -/
theorem vertexEquiv_mk (t : τ) (σ : Perm (Fin 4)) :
    (vertexEquiv g (Cell.mk g _ (t, σ)) : g.space) = g.vertex t (σ 0) := rfl

/-- The edge of a flag joins the first two vertices of its ordering. -/
theorem edgeEquiv_mk (t : τ) (σ : Perm (Fin 4)) :
    edgeEquiv g (Cell.mk g _ (t, σ)) = g.edge t (σ 0) (σ 1) (σ.injective.ne (by decide)) := rfl

/-- The triangle of a flag is opposite the last vertex of its ordering. -/
theorem faceEquiv_mk (t : τ) (σ : Perm (Fin 4)) :
    faceEquiv g (Cell.mk g _ (t, σ)) = Quot.mk _ (t, σ 3) := rfl

/-- The tetrahedron of a flag. -/
theorem tetrahedronEquiv_mk (t : τ) (σ : Perm (Fin 4)) :
    tetrahedronEquiv g (Cell.mk g _ (t, σ)) = t := rfl

/-- In the triangulation of the figure-eight knot complement all flags have the same vertex. -/
theorem vertexEquiv_figureEight (c : Cell TetrahedralGluing.Sanity.figureEightGluing {0}ᶜ)
    (v : TetrahedralGluing.Sanity.figureEightGluing.idealVertices) : vertexEquiv _ c = v := by
  obtain ⟨⟨t, σ⟩, rfl⟩ := c.exists_mk
  obtain ⟨_, ⟨t', a⟩, rfl⟩ := v
  exact Subtype.ext (TetrahedralGluing.Sanity.figureEightGluing_vertex_eq _ _ _ _)

open TetrahedralGluing.Sanity in
/-- The triangulation of the figure-eight knot complement by two tetrahedra has four triangles. -/
theorem card_face_figureEight : Nat.card (Cell figureEightGluing {2}ᶜ) = 4 := by
  let f : figureEightGluing.Face → Fin 4 := Quot.lift
    (fun x : Fin 2 × Fin 4 => if x.1 = 0 then x.2 else (figureEightGluing.partner x).2) <| by
      rintro x _ rfl
      revert x
      decide
  have hf : Function.Bijective f := by
    refine ⟨?_, fun a => ⟨Quot.mk _ (0, a), rfl⟩⟩
    rintro ⟨x⟩ ⟨y⟩ h
    have key : ∀ x y : Fin 2 × Fin 4, (if x.1 = 0 then x.2 else (figureEightGluing.partner x).2) =
        (if y.1 = 0 then y.2 else (figureEightGluing.partner y).2) →
        x = y ∨ figureEightGluing.partner x = y := by decide
    exact (key x y h).elim (congrArg _) fun h => Quot.sound h
  rw [Nat.card_congr (faceEquiv _), Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fin]

/-- A flag is turned about its edge, across `k` triangles and tetrahedra. -/
private def turn (g : TetrahedralGluing τ) : ℕ → Flag τ → Flag τ
  | 0, F => F
  | k + 1, F => adjacent g (if Even k then 2 else 3) (turn g k F)

private theorem mk_turn (g : TetrahedralGluing τ) (k : ℕ) (F : Flag τ) :
    Cell.mk g {1}ᶜ (turn g k F) = Cell.mk g _ F := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine (Cell.mk_adjacent ?_ _).trans ih
    split_ifs <;> decide

open TetrahedralGluing.Sanity in
/-- The triangulation of the figure-eight knot complement by two tetrahedra has two edges. -/
theorem card_edge_figureEight : Nat.card figureEightGluing.Edge = 2 := by
  let f (F : Flag (Fin 2)) : Bool := figureEightFirst F.1 (F.2 0) (F.2 1)
  let s (b : Bool) : Flag (Fin 2) := (0, if b then 1 else swap 1 2)
  have hf : ∀ j ∈ ({1}ᶜ : Set (Fin 4)), ∀ F, f (adjacent figureEightGluing j F) = f F := by
    intro j hj F
    have : j ≠ 1 := hj
    revert j
    revert F
    decide
  have hs : ∀ F, ∃ e : Bool, ∃ k : Fin 12,
      turn figureEightGluing k (cond e (adjacent figureEightGluing 0 F) F) = s (f F) := by
    decide +kernel
  have h : Function.Bijective fun b => edgeEquiv figureEightGluing (Cell.mk _ _ (s b)) := by
    refine (edgeEquiv _).bijective.comp ⟨fun b b' h => ?_, fun c => ?_⟩
    · have key : ∀ b b', f (s b) = f (s b') → b = b' := by decide
      exact key b b' (eq_of_mk_eq hf h)
    · obtain ⟨F, rfl⟩ := c.exists_mk
      obtain ⟨e, k, h⟩ := hs F
      refine ⟨f F, (congrArg _ h.symm).trans ((mk_turn _ _ _).trans ?_)⟩
      cases e
      · rfl
      · exact Cell.mk_adjacent (by decide) F
  rw [← Nat.card_eq_of_bijective _ h, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The double of a tetrahedron has two tetrahedra, so two cells of dimension three. -/
theorem card_cell_double :
    Nat.card (Cell Canon.Models.DoubledTetrahedron.doubleGluing {3}ᶜ) = 2 := by
  rw [Nat.card_congr (tetrahedronEquiv _), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- In the double of a tetrahedron the orderings `0123` and `1023` have the same edge and different
vertices. -/
theorem double_swap :
    edgeEquiv Canon.Models.DoubledTetrahedron.doubleGluing (Cell.mk _ _ (0, 1)) =
        edgeEquiv _ (Cell.mk _ _ (0, swap 0 1)) ∧
      vertexEquiv Canon.Models.DoubledTetrahedron.doubleGluing (Cell.mk _ _ (0, 1)) ≠
        vertexEquiv _ (Cell.mk _ _ (0, swap 0 1)) := by
  constructor
  · exact congrArg _ (Cell.mk_eq_of_edge (by decide) (by decide) 0 (by decide))
  · intro h
    have : (0 : Fin 4) = 1 :=
      Canon.Models.DoubledTetrahedron.vertex_zero_injective (congrArg Subtype.val h)
    exact absurd this (by decide)

end Published2.GluingFlag.SimplicesSanity
