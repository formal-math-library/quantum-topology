import Canon.Published2.SideLabelling.TriangleMatrix
import Canon.Surface.IdealTriangulation.FaceMatrix.Sanity
import Canon.Lemmas.Surface.EdgeForm

/-!
# Tests of the matrix of a triangle

* The entry at two edges is the signed number of corners of the triangle between them, also when the
  triangle is self-folded; the matrix is antisymmetric.
* The sum over the triangles is the face matrix of an ideal triangulation, and gives the values of
  the edge form, the form of the Chekhov–Fock algebra.
* Values: a triangle with three different sides, a triangle among others, a self-folded triangle.
-/

namespace Published2.SideLabelling.TriangleMatrixSanity

open Surface

variable {F E : Type*} [DecidableEq E]

/-- For an ideal triangulation, the matrix of a face is the summand of this face in the face
matrix. -/
theorem triangleMatrix_eq_faceMatrixAt {S : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)
    (f : F) : triangleMatrix T.side f = T.faceMatrixAt f :=
  rfl

/-- The face matrix of an ideal triangulation is the sum of the matrices of its faces. -/
theorem sum_triangleMatrix {S : Type*} [TopologicalSpace S] [Fintype F]
    (T : IdealTriangulation S F E) : ∑ f, triangleMatrix T.side f = T.faceMatrix :=
  rfl

/-- The entry at the edges `i` and `j` counts the corners of the triangle at which `j` follows `i`
counterclockwise, minus those at which `i` follows `j`. This holds for every triangle, self-folded
or not. -/
theorem triangleMatrix_apply (side : F → Fin 3 → E) (f : F) (i j : E) :
    triangleMatrix side f i j =
      (((Finset.univ.filter fun k : Fin 3 => side f k = i ∧ side f (k + 1) = j).card : ℕ) : ℤ) -
        ((Finset.univ.filter fun k : Fin 3 => side f k = j ∧ side f (k + 1) = i).card : ℕ) := by
  have h : triangleMatrix side f = skewAdjacency fun _ : Unit => side f := by
    by_cases hf : Function.Injective (side f)
    · rw [triangleMatrix, if_pos hf]
    · rw [triangleMatrix, if_neg hf, FaceMatrixSanity.skewAdjacency_unit_of_not_injective hf]
  rw [h, skewAdjacency, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton,
    Finset.sum_sub_distrib, Finset.card_filter, Finset.card_filter]
  push_cast
  rfl

/-- The matrix of a triangle is antisymmetric. -/
theorem triangleMatrix_transpose (side : F → Fin 3 → E) (f : F) :
    (triangleMatrix side f).transpose = -triangleMatrix side f := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, triangleMatrix_apply, triangleMatrix_apply, neg_sub]

/-- The edge form of the labelled triangles, the form of the commutation relations of the
Chekhov–Fock algebra, is at the edges `i` and `j` the sum over the triangles of the entries at `j`
and `i`. -/
theorem edgeForm_single [Fintype F] (side : F → Fin 3 → E) (i j : E) :
    edgeForm side (Pi.single i 1) (Pi.single j 1) = ∑ f, triangleMatrix side f j i := by
  rw [edgeForm_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [triangleMatrix_apply, Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, ← ite_and]
  exact congrArg₂ _ rfl (if_congr and_comm rfl rfl)

/-! ### Values -/

/-- The matrix of a triangle whose sides are the edges `0, 1, 2` in counterclockwise order. -/
theorem triangleMatrix_triangle :
    triangleMatrix (fun (_ : Unit) (k : Fin 3) => k) () = !![0, 1, -1; -1, 0, 1; 1, -1, 0] := by
  decide

/-- Two triangles with the sides `0, 1, 2` and `0, 3, 4`, glued along the edge `0`. -/
def square : Fin 2 → Fin 3 → Fin 5 := ![![0, 1, 2], ![0, 3, 4]]

/-- The matrix of the second triangle of the quadrilateral has only zeros in the rows and columns of
the edges `1` and `2`, which are not sides of this triangle. -/
theorem triangleMatrix_square : triangleMatrix square 1 =
    !![0, 0, 0, 1, -1; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; -1, 0, 0, 0, 1; 1, 0, 0, -1, 0] := by
  decide

/-- The matrix of a self-folded triangle is zero. -/
theorem triangleMatrix_folded :
    triangleMatrix (fun _ : Unit => ![(0 : Fin 2), 0, 1]) () = 0 := by
  decide

end Published2.SideLabelling.TriangleMatrixSanity
