import Canon.Lemmas.NormalSurface.Gluing.CoordinateEquations
import Canon.Published3.NormalSurface.EdgeCount
import Canon.Published3.NormalSurface.SolutionSpace

/-!
# Tests for the points of a normal surface on an edge
-/

namespace Published3.NormalSurface

open Finset TuraevViro

variable {τ : Type*}

/-- In a face with the edge from `b` to `c` the points on this edge are the ends of the arcs around
`b` and of those around `c`. -/
theorem edgeCount_eq_add {R : Type*} [AddCommMonoid R] (x : τ × Fin 10 → R) (t : τ)
    {a b c : Fin 4} (hab : b ≠ a) (hac : c ≠ a) (hbc : b ≠ c) :
    edgeCount x t (tetrahedronEdge b c hbc) = arcCount x t a b + arcCount x t a c := by
  have h : ∀ (a b c : Fin 4) (k : Fin 10) (hbc : b ≠ c), b ≠ a → c ≠ a →
      edgePoints k (tetrahedronEdge b c hbc) =
        (if k ∈ arcTypes a b then 1 else 0) + if k ∈ arcTypes a c then 1 else 0 := by
    decide +kernel
  simp only [edgeCount, arcCount, h a b c _ hbc hab hac, add_smul, sum_add_distrib, ite_smul,
    one_smul, zero_smul, sum_ite_mem, univ_inter]

/-- A surface with the coordinates `x` meets each edge in this number of points. -/
theorem encard_inter_edge (g : TetrahedralGluing τ) {S : Set g.space} {x : τ × Fin 10 → ℕ}
    (h : g.HasPieceCoordinates S x) (t : τ) {b c : Fin 4} (hbc : b ≠ c) :
    (g.tetrahedronPart t S ∩ {y | ∀ i, i ≠ b → i ≠ c → (y : Fin 4 → ℝ) i = 0}).encard =
      edgeCount x t (tetrahedronEdge b c hbc) := by
  obtain ⟨a, hb, hc⟩ : ∃ a, a ≠ b ∧ a ≠ c := by
    revert b c
    decide
  have e : ∀ (a b c : Fin 4) (k : Fin 10) (hbc : b ≠ c), a ≠ b → a ≠ c →
      edgePoints k (tetrahedronEdge b c hbc) =
        _root_.NormalSurface.arcNumber k a b + _root_.NormalSurface.arcNumber k a c := by
    decide +kernel
  refine (g.encard_tetrahedronPart_inter_edgeOf h t hb hc hbc).trans (congrArg _ ?_)
  simp only [edgeCount, e a b c _ hbc hb hc, TetrahedralGluing.arcSum, smul_eq_mul, add_mul,
    sum_add_distrib]

/-- A triangle meets the edges in three points altogether, a square in four and an octagon in
eight. -/
theorem sum_edgeCount : (fun k => ∑ s, edgeCount (Pi.single ((), k) 1) () s) =
    ![3, 3, 3, 3, 4, 4, 4, 8, 8, 8] := by
  decide +kernel

/-- The octagon with the vertices `0` and `1` on one side meets the edge between them twice, and the
square of this type misses it. -/
theorem edgeCount_octagon : edgeCount (Pi.single ((), 7) 1) () (tetrahedronEdge 0 1) = 2 ∧
    edgeCount (Pi.single ((), 4) 1) () (tetrahedronEdge 0 1) = 0 ∧
    edgeCount (Pi.single ((), 7) 1) () (tetrahedronEdge 1 2) = 1 := by
  decide +kernel

/-- For weights on the triangles and quadrilaterals alone these are the points of
`Published3.DiscWeights.points`. -/
theorem edgeCount_eq_points {M R : Type*} [TopologicalSpace M] [AddCommMonoid R]
    {T : GluedTetrahedra M} (x : DiscWeights T R) (t : T.Tet) {b c : Fin 4} (hbc : b ≠ c) :
    edgeCount (fun p => Fin.append (Fin.append (x p.1 ∘ .inl) (x p.1 ∘ .inr)) (0 : Fin 3 → R) p.2) t
      (tetrahedronEdge b c hbc) = x.points t ⟨{b, c}, card_pair hbc⟩ := by
  have h4 : ∀ (b c i : Fin 4) (hbc : b ≠ c),
      edgePoints ((i.castAdd 3).castAdd 3) (tetrahedronEdge b c hbc) =
        if i ∈ ({b, c} : Finset (Fin 4)) then 1 else 0 := by
    decide +kernel
  have h3 : ∀ (b c : Fin 4) (j : Fin 3) (hbc : b ≠ c),
      edgePoints ((j.natAdd 4).castAdd 3) (tetrahedronEdge b c hbc) =
        if j ≠ TetEdge.parameterIndex ⟨{b, c}, card_pair hbc⟩ then 1 else 0 := by
    decide +kernel
  rw [edgeCount, DiscWeights.points]
  refine (Fin.sum_univ_add (a := 7) (b := 3) _).trans ?_
  rw [Fin.sum_univ_add (a := 4) (b := 3)]
  simp only [Fin.append_left, Fin.append_right, h4 b c _ hbc, h3 b c _ hbc, Function.comp_apply,
    Pi.zero_apply, smul_zero, sum_const_zero, add_zero, ite_smul, one_smul, zero_smul, sum_ite_mem,
    univ_inter, sum_filter]

end Published3.NormalSurface
