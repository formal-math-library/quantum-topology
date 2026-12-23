/-
Tests for the matrix of spans and the directions of the crossings of a long w-knot.
-/
import Canon.Lemmas.WKnot.GaussDiagram
import Canon.Published2.WKnot.Span
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for spans and directions

The long knot `8_17` of the source, the trefoil and a diagram that is not classical; the zeros on
the diagonal; the formula for the Alexander polynomial; and the agreement with the matrix and the
directions that the definition of the Alexander polynomial uses.
-/

namespace Published2.WKnot.SpanSanity

open _root_.WKnot (LongGaussDiagram)

/-! ### The diagrams -/

/-- A kink that is visited first on its upper strand. -/
def kink : LongGaussDiagram := ⟨[Sum.inl (0, 1), Sum.inr (0, 1)], by decide⟩

/-- A kink that is visited first on its lower strand. -/
def kinkUnder : LongGaussDiagram := ⟨[Sum.inr (0, 1), Sum.inl (0, 1)], by decide⟩

/-- The right-handed long trefoil. -/
def trefoil : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inr (2, 1), Sum.inl (1, 1), Sum.inr (0, 1), Sum.inl (2, 1),
    Sum.inr (1, 1)], by decide⟩

/-- Two arrows, of which the second points to the inside of the first, while the first does not
point to the inside of the second. -/
def hooked : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inl (1, 1), Sum.inr (1, 1), Sum.inr (0, 1)], by decide⟩

/-- The long knot `8_17` of Figure 16 of Bar-Natan and Dancso. -/
def eightSeventeen : LongGaussDiagram :=
  ⟨[Sum.inr (5, -1), Sum.inl (0, -1), Sum.inr (3, -1), Sum.inl (1, -1), Sum.inr (7, 1),
    Sum.inl (2, 1), Sum.inr (0, -1), Sum.inl (3, -1), Sum.inr (6, 1), Sum.inl (4, 1),
    Sum.inr (1, -1), Sum.inl (5, -1), Sum.inr (2, 1), Sum.inl (6, 1), Sum.inr (4, 1),
    Sum.inl (7, 1)], by decide⟩

/-- The number of a crossing of `8_17` in Figure 16, which counts the crossings from left to
right, turned into its number in the order of the over passages. -/
def numbering : Fin 8 → Fin eightSeventeen.crossings :=
  fun i => Fin.cast (by decide) ((![5, 0, 3, 1, 7, 2, 6, 4] : Fin 8 → Fin 8) i)

/-! ### The matrix of spans -/

/-- Value. The matrix of spans of the knot `8_17`, with the crossings numbered as in Figure 16, is
the matrix `T` of Example 3.24. -/
theorem spanMatrix_eightSeventeen :
    (spanMatrix eightSeventeen).submatrix numbering numbering =
      !![0, 1, 1, 1, 1, 0, 1, 0;
         0, 0, 1, 0, 1, 0, 0, 0;
         0, 1, 0, 0, 1, 0, 0, 0;
         0, 1, 0, 0, 1, 0, 1, 0;
         0, 1, 0, 1, 0, 1, 1, 1;
         0, 1, 0, 1, 0, 0, 1, 0;
         0, 0, 0, 1, 0, 1, 0, 0;
         0, 0, 0, 1, 0, 1, 0, 0] := by
  decide

/-- Value. The matrix of spans of the trefoil. -/
theorem spanMatrix_trefoil :
    (spanMatrix trefoil).submatrix (Fin.cast (by decide)) (Fin.cast (by decide)) =
      !![0, 0, 1; 1, 0, 0; 1, 0, 0] := by
  decide

/-- Value. The matrix of spans is not symmetric: the row is the crossing whose span is taken, the
column is the crossing whose lower strand is looked at. -/
theorem spanMatrix_hooked :
    (spanMatrix hooked).submatrix (Fin.cast (by decide)) (Fin.cast (by decide)) =
      !![0, 1; 0, 0] := by
  decide

/-- Property. The ends of a span do not belong to it, so the diagonal of the matrix is zero. -/
theorem spanMatrix_diag (K : LongGaussDiagram) (i : Fin K.crossings) : spanMatrix K i i = 0 := by
  simp [spanMatrix, LongGaussDiagram.InSpan]

/-- Link. The matrix of spans is the one in the definition of the Alexander polynomial. -/
theorem spanMatrix_eq (K : LongGaussDiagram) : spanMatrix K = K.spanMatrix :=
  rfl

/-! ### The directions -/

/-- Value. The directions of the crossings of the knot `8_17`, numbered as in Figure 16, are those
listed in Definition 3.23. -/
theorem direction_eightSeventeen :
    (fun i => direction eightSeventeen (numbering i)) = ![-1, 1, -1, 1, -1, 1, -1, 1] := by
  decide

/-- Value. The two kinks have opposite directions. -/
theorem direction_kink : (∀ i, direction kink i = 1) ∧ ∀ i, direction kinkUnder i = -1 := by
  decide

/-- Property. A direction is a sign. -/
theorem direction_mul_self (K : LongGaussDiagram) (i : Fin K.crossings) :
    direction K i * direction K i = 1 := by
  unfold direction
  split_ifs <;> rfl

/-- Link. The directions are those in the definition of the Alexander polynomial. -/
theorem direction_eq (K : LongGaussDiagram) (i : Fin K.crossings) :
    direction K i = K.direction i :=
  rfl

/-- Link. The Alexander polynomial of a long w-knot is given by its matrix of spans and by the
signs and the directions of its crossings, as in formula (21) of the source. -/
theorem alexander_eq_det (K : LongGaussDiagram) :
    K.alexander = (1 + (spanMatrix K).map LaurentPolynomial.C *
      (1 - Matrix.diagonal fun i : Fin K.crossings =>
        LaurentPolynomial.T (-(K.sign i * direction K i)))).det :=
  rfl

end Published2.WKnot.SpanSanity
