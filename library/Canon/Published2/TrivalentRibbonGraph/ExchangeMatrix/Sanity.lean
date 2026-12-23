import Canon.FockGoncharov.Flip.Sanity
import Canon.Published2.TrivalentRibbonGraph.ExchangeMatrix
import Canon.Surface.IdealTriangulation.SkewAdjacency
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the exchange matrix of a trivalent ribbon graph

The matrix is skew-symmetric, it is the skew-adjacency matrix of the dual triangulation, and a flip
changes the sign of the row of the flipped edge. Its values are computed for the torus with one
hole, where they are those of the source, for the sphere with three holes, where it is zero, and for
the sphere with four holes.
-/

namespace Published2.ExchangeMatrixSanity

open FockGoncharov FockGoncharov.RibbonGraphSanity Published2.TrivalentRibbonGraph

section General

variable {E : Type*} [DecidableEq E] (Γ : FockGoncharov.TrivalentRibbonGraph E)

/-- The entry at `e`, `f` is the number of pairs of ends in which `f` follows `e`, minus the number
of those in which `e` follows `f`. -/
theorem exchangeMatrix_eq_card (e f : E) : exchangeMatrix Γ e f =
    (Finset.univ.filter fun p : Bool × Bool => Γ.rot (e, p.1) = (f, p.2)).card -
      (Finset.univ.filter fun p : Bool × Bool => Γ.rot (f, p.2) = (e, p.1)).card := by
  have h (x : E × Bool) : (if x.1 = f then 1 else 0 : ℤ) = ∑ c, if x = (f, c) then 1 else 0 := by
    obtain ⟨a, c⟩ := x
    by_cases ha : a = f <;> cases c <;> simp [ha]
  simp only [exchangeMatrix, Matrix.of_apply, h, Finset.sum_sub_distrib, Finset.card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Fintype.sum_prod_type,
    Equiv.symm_apply_eq, eq_comm (a := (e, _))]

/-- The exchange matrix is skew-symmetric. -/
theorem transpose_exchangeMatrix : (exchangeMatrix Γ).transpose = -exchangeMatrix Γ := by
  have h (e f : E) : (Finset.univ.filter fun p : Bool × Bool => Γ.rot (e, p.1) = (f, p.2)).card =
      (Finset.univ.filter fun p : Bool × Bool => Γ.rot (e, p.2) = (f, p.1)).card :=
    Finset.card_equiv (Equiv.prodComm _ _) (by simp)
  ext e f
  rw [Matrix.transpose_apply, Matrix.neg_apply, exchangeMatrix_eq_card, exchangeMatrix_eq_card,
    h f e, ← h e f, neg_sub]

/-- The exchange matrix is the skew-adjacency matrix of the triangulation dual to the graph: the
triangles are the vertices, and the sides of a triangle, read counterclockwise, are the edges at the
vertex in their cyclic order. -/
theorem exchangeMatrix_eq_skewAdjacency {F : Type*} [Fintype F] (side : F → Fin 3 → E)
    (c : F × Fin 3 ≃ E × Bool) (hside : ∀ p, (c p).1 = side p.1 p.2)
    (hrot : ∀ f k, Γ.rot (c (f, k)) = c (f, k + 1)) :
    exchangeMatrix Γ = Surface.skewAdjacency side := by
  have : Finite (E × Bool) := Finite.of_equiv _ c
  have : Finite E := Finite.of_surjective (fun d : E × Bool => d.1) fun e => ⟨(e, true), rfl⟩
  have := Fintype.ofFinite E
  have h (i j : E) (r : E × Bool → E) : ∑ d : E × Bool, (if d.1 = i ∧ r d = j then 1 else 0 : ℤ) =
      ∑ b, if r (i, b) = j then 1 else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i (by simp +contextual) (by simp)]
    simp
  ext i j
  calc exchangeMatrix Γ i j
      = ∑ d : E × Bool, (if d.1 = i ∧ (Γ.rot d).1 = j then 1 else 0 : ℤ) -
        ∑ d : E × Bool, (if d.1 = i ∧ (Γ.rot.symm d).1 = j then 1 else 0 : ℤ) := by
        rw [h i j fun d => (Γ.rot d).1, h i j fun d => (Γ.rot.symm d).1, ← Finset.sum_sub_distrib]
        rfl
    _ = ∑ d : E × Bool, ((if d.1 = i ∧ (Γ.rot d).1 = j then 1 else 0 : ℤ) -
        if d.1 = j ∧ (Γ.rot d).1 = i then 1 else 0) := by
        rw [Finset.sum_sub_distrib, ← Equiv.sum_comp Γ.rot fun d : E × Bool =>
          (if d.1 = i ∧ (Γ.rot.symm d).1 = j then 1 else 0 : ℤ)]
        simp [and_comm]
    _ = Surface.skewAdjacency side i j := by
        rw [← c.sum_comp, Fintype.sum_prod_type]
        simp [Surface.skewAdjacency, hrot, hside]

/-- A flip changes the sign of the row of the flipped edge. -/
theorem exchangeMatrix_flip_self {k : E} (hk : ¬ Γ.IsLoop k) (f : E) :
    exchangeMatrix (Γ.flip k) k f = -exchangeMatrix Γ k f := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := FlipSanity.flip_rot Γ k hk
  have hs (Γ' : FockGoncharov.TrivalentRibbonGraph E) (d : E × Bool) :
      Γ'.rot.symm d = Γ'.rot (Γ'.rot d) := by
    rw [Equiv.symm_apply_eq, Γ'.rot_rot_rot]
  simp only [exchangeMatrix, Matrix.of_apply, Fintype.sum_bool, hs, h1, h2, h4, h5]
  ring

end General

/-- The torus with one hole has the exchange matrix of the source. -/
theorem exchangeMatrix_torus : exchangeMatrix torus = !![0, 2, -2; -2, 0, 2; 2, -2, 0] := by
  decide

/-- The exchange matrices of the two graphs of the sphere with three holes are zero. -/
theorem exchangeMatrix_pants : exchangeMatrix pants = 0 ∧ exchangeMatrix dumbbell = 0 := by
  decide

/-- On the tetrahedron, a graph of the sphere with four holes, the edge `0` from the centre to a
corner is followed by two edges and preceded by two others, and does not meet the sixth edge. -/
theorem exchangeMatrix_tetrahedron : exchangeMatrix tetrahedron 0 = ![0, 1, -1, -1, 0, 1] := by
  decide

end Published2.ExchangeMatrixSanity
