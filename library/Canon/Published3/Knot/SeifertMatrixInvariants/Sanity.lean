/-
Tests for the determinant and the quadratic form modulo 2 of a Seifert matrix.
-/
import Canon.Knot.Arf
import Canon.Published3.Knot.SeifertMatrixInvariants

/-!
# Tests for the invariants of a Seifert matrix

The determinant and the quadratic form of the trefoil, the figure eight knot and the unknot; the
polar form; and the determinant and the Arf invariant of a link in terms of them.
-/

namespace Published3

namespace SeifertMatrixInvariantsSanity

open scoped Manifold

/-- A Seifert matrix of the trefoil. -/
def trefoil : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 1; 0, -1]

/-- A Seifert matrix of the figure eight knot. -/
def figureEight : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 0, -1]

/-- The trefoil has determinant `3`. -/
theorem seifertDeterminant_trefoil : seifertDeterminant trefoil = 3 := by decide

/-- The figure eight knot has determinant `5`. -/
theorem seifertDeterminant_figureEight : seifertDeterminant figureEight = 5 := by decide

/-- The unknot, with a disc as its Seifert surface, has determinant `1`. -/
theorem seifertDeterminant_empty (V : Matrix (Fin 0) (Fin 0) ℤ) : seifertDeterminant V = 1 := by
  obtain rfl : V = 0 := Subsingleton.elim _ _
  decide

/-- The number read off any Seifert matrix of a link is a determinant of the link. -/
theorem isDeterminant_iff {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (d : ℕ) :
    Knot.IsDeterminant L d ↔ ∃ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ),
      Knot.IsSeifertMatrix L V ∧ seifertDeterminant V = d := Iff.rfl

/-- The quadratic form of the trefoil has the value `1` at every vector other than `0`. -/
theorem seifertModTwoForm_trefoil : ∀ x, seifertModTwoForm trefoil x = if x = 0 then 0 else 1 := by
  decide

/-- The form in coordinates. -/
theorem seifertModTwoForm_apply {r : ℕ} (V : Matrix (Fin r) (Fin r) ℤ) (x : Fin r → ZMod 2) :
    seifertModTwoForm V x = ∑ i, ∑ j, x i * V i j * x j := by
  change Matrix.toLinearMap₂' (ZMod 2) (V.map (Int.cast : ℤ → ZMod 2)) x x = _
  simp only [Matrix.toLinearMap₂'_apply, Matrix.map_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The polar form of the quadratic form is the bilinear form of the matrix `V + Vᵀ`. -/
theorem polar_seifertModTwoForm {r : ℕ} (V : Matrix (Fin r) (Fin r) ℤ) (x y : Fin r → ZMod 2) :
    seifertModTwoForm V (x + y) - seifertModTwoForm V x - seifertModTwoForm V y =
      ∑ i, ∑ j, x i * (V + V.transpose) i j * y j := by
  have h : ∑ i, ∑ j, x i * (V.transpose i j : ZMod 2) * y j =
      ∑ i, ∑ j, y i * (V i j : ZMod 2) * x j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [Matrix.transpose_apply]
      ring
  simp only [seifertModTwoForm_apply, Pi.add_apply, Matrix.add_apply, Int.cast_add, add_mul,
    mul_add, Finset.sum_add_distrib, h]
  ring

/-- The Arf invariant of the form of any Seifert matrix of a link is an Arf invariant of the
link. -/
theorem isArfInvariant_iff {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (a : WithTop (ZMod 2)) :
    Knot.IsArfInvariant L a ↔ ∃ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ),
      Knot.IsSeifertMatrix L V ∧ QuadraticForm.arfInvariant (seifertModTwoForm V) = a := Iff.rfl

end SeifertMatrixInvariantsSanity

end Published3
