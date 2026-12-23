/-
Tests for `Surface.IdealTriangulation.innerFaceMatrix`.
-/
import Canon.Surface.IdealTriangulation.InnerFaceMatrix
import Canon.Surface.IdealTriangulation.ExchangeMatrix
import Canon.Surface.IdealTriangulation.FaceMatrix.Sanity
import Canon.Lemmas.Cluster.SquareSeed
import Canon.Lemmas.Surface.DartPattern.OrientationMatrix
import Canon.Lemmas.Surface.IdealTriangulation
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the inner part of the face matrix

The entry of `Q̊` at two inner edges is the entry of the face matrix: the number of corners of
faces at which the first edge is followed counterclockwise by the second, minus the number of
corners at which the second is followed by the first.  The matrix is antisymmetric with zero
diagonal, it is the square part of the exchange matrix of the
triangulation, and it is the whole face matrix when the triangulation has no boundary edge.  For a triangulation all of
whose vertices lie on the boundary it satisfies Lê's relation `H P Hᵀ = -4 Q̊` with the vertex
matrix `P`, where `H` is the face matrix restricted to the rows of the inner edges.

Values: the ideal triangle has no inner edge; the square cut by a diagonal has the zero matrix
of size one although its face matrix is not zero; the pentagon cut by two diagonals and the
annulus with one marked point on each boundary circle have two inner edges, with the entries
`±1` and `±2`; the once-punctured torus has the whole face matrix; in the once-punctured digon
the side along which a triangle is folded has zero entries.
-/

namespace Surface

namespace InnerFaceMatrixSanity

open IdealTriangulation

/-! ### Properties -/

section

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [DecidableEq E]
  (T : IdealTriangulation S F E)

/-- The entries of `Q̊` are the entries of the face matrix at the inner edges:
`Q̊(a, b) = Q(a, b)`. -/
theorem innerFaceMatrix_apply (a b : {e : E // T.IsInteriorEdge e}) :
    T.innerFaceMatrix a b = T.faceMatrix a b := by
  rw [IdealTriangulation.innerFaceMatrix, Matrix.submatrix_apply]

/-- An entry of `Q̊` counts corners: it is the number of corners of faces at which the inner
edge `a` is followed counterclockwise by the inner edge `b`, minus the number of corners at
which `b` is followed by `a`. -/
theorem innerFaceMatrix_eq_card_sub_card (a b : {e : E // T.IsInteriorEdge e}) :
    T.innerFaceMatrix a b =
      (Fintype.card {p : F × Fin 3 // T.side p.1 p.2 = a ∧ T.side p.1 (p.2 + 1) = b} : ℤ) -
        Fintype.card {p : F × Fin 3 // T.side p.1 p.2 = b ∧ T.side p.1 (p.2 + 1) = a} := by
  rw [innerFaceMatrix_apply, FaceMatrixSanity.faceMatrix_eq_cornerCount]
  exact SkewAdjacencySanity.skewAdjacency_eq_card_sub_card T.side a b

/-- The matrix `Q̊` is antisymmetric. -/
theorem innerFaceMatrix_transpose : T.innerFaceMatrix.transpose = -T.innerFaceMatrix := by
  ext a b
  rw [Matrix.transpose_apply, Matrix.neg_apply, innerFaceMatrix_apply, innerFaceMatrix_apply]
  exact FaceMatrixSanity.faceMatrix_skew T b a

/-- The diagonal of `Q̊` vanishes. -/
theorem innerFaceMatrix_self (a : {e : E // T.IsInteriorEdge e}) :
    T.innerFaceMatrix a a = 0 := by
  rw [innerFaceMatrix_apply]
  exact FaceMatrixSanity.faceMatrix_self T a

/-- The matrix `Q̊` is the square part of the exchange matrix of
the triangulation, whose columns are those of the face matrix at the inner edges. -/
theorem innerFaceMatrix_eq_exchangeMatrix
    (a b : {e : E // T.IsInteriorEdge e}) :
    T.innerFaceMatrix a b = T.exchangeMatrix a ⟨b, b.2⟩ := by
  rw [innerFaceMatrix_apply, FaceMatrixSanity.faceMatrix_eq_skewAdjacency T]
  rfl

/-- When the triangulation has no boundary edge, every edge is an inner edge and `Q̊` is the
whole face matrix. -/
theorem innerFaceMatrix_of_forall_isInteriorEdge (h : ∀ e, T.IsInteriorEdge e) :
    T.innerFaceMatrix.submatrix (fun e => ⟨e, h e⟩) (fun e => ⟨e, h e⟩) = T.faceMatrix := by
  ext i j
  rw [Matrix.submatrix_apply, innerFaceMatrix_apply]

/-- **Lê's relation between the face matrix and the vertex matrix.**  For a triangulation all
of whose vertices lie on the boundary, let `H` be the face matrix restricted to the rows of the
inner edges and `P` the vertex matrix, which is the orientation matrix of the triangulation.
Then `H P Hᵀ = -4 Q̊`. -/
theorem mul_orientationMatrix_mul_transpose [Fintype E]
    (hT : ∀ p : T.Vertex, T.IsBoundaryVertex p) :
    T.faceMatrix.submatrix (fun a : {e : E // T.IsInteriorEdge e} => (a : E)) id *
        T.orientationMatrix *
        (T.faceMatrix.submatrix (fun a : {e : E // T.IsInteriorEdge e} => (a : E)) id).transpose =
      (-4 : ℤ) • T.innerFaceMatrix := by
  have hQ : T.faceMatrix = T.skewAdjacency :=
    FaceMatrixSanity.faceMatrix_eq_skewAdjacency T
  ext a b
  have h1 : ∀ i : E, ∑ j, T.orientationMatrix i j * T.faceMatrix b j =
      -(if i = (b : E) then 4 else 0) := by
    intro i
    have h := T.orientationMatrix_mul_skewAdjacency_apply hT i b b.2
    rw [Matrix.mul_apply, ← hQ] at h
    rw [← h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [FaceMatrixSanity.faceMatrix_skew T b j]
    ring
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq,
    Matrix.smul_apply, innerFaceMatrix_apply, h1]
  simp [mul_comm]

end

/-! ### Values -/

/-- The ideal triangle, triangulated by itself: the side `k` lies on the edge `k`. -/
def tri : IdealTriangulation (IdealRealization fun (_ : Unit) (k : Fin 3) => k) Unit (Fin 3) :=
  ofSide _ (by decide) (by unfold SideLeTwo; decide)

/-- The labelling of the square cut by the diagonal `0`, with the sides `1, 2` on one triangle
and `3, 4` on the other. -/
def quadSide : Fin 2 → Fin 3 → Fin 5 := ![![1, 2, 0], ![0, 3, 4]]

/-- The square, glued from two ideal triangles along one side of each. -/
def quad : IdealTriangulation (IdealRealization quadSide) (Fin 2) (Fin 5) :=
  ofSide quadSide (by decide) (by unfold SideLeTwo; decide)

/-- The labelling of the pentagon cut by the two diagonals `5` and `6` from one vertex; the
sides of the pentagon are `0, 1, 2, 3, 4` in counterclockwise order. -/
def pentSide : Fin 3 → Fin 3 → Fin 7 := ![![0, 1, 5], ![5, 2, 6], ![6, 3, 4]]

/-- The pentagon, glued from three ideal triangles. -/
def pent : IdealTriangulation (IdealRealization pentSide) (Fin 3) (Fin 7) :=
  ofSide pentSide (by decide) (by unfold SideLeTwo; decide)

/-- The labelling of the annulus with one marked point on each boundary circle: two arcs `0`
and `1` join the two marked points, `2` is the outer and `3` the inner boundary edge. -/
def annSide : Fin 2 → Fin 3 → Fin 4 := ![![2, 0, 1], ![1, 3, 0]]

/-- The annulus, glued from two ideal triangles along two sides of each. -/
def ann : IdealTriangulation (IdealRealization annSide) (Fin 2) (Fin 4) :=
  ofSide annSide (by decide) (by unfold SideLeTwo; decide)

/-- The labelling of the once-punctured torus: two triangles with the same three edges. -/
def torusSide : Fin 2 → Fin 3 → Fin 3 := fun _ k => k

/-- The once-punctured torus, glued from two ideal triangles along all their sides. -/
def torus : IdealTriangulation (IdealRealization torusSide) (Fin 2) (Fin 3) :=
  ofSide torusSide (fun e => ⟨0, e, rfl⟩) (by unfold SideLeTwo; decide)

/-- The labelling of the once-punctured digon: a triangle folded along the edge `0`, inside the
loop `1`, and a triangle between the loop and the two boundary edges `2` and `3`. -/
def digonSide : Fin 2 → Fin 3 → Fin 4 := ![![0, 0, 1], ![1, 2, 3]]

/-- The once-punctured digon, glued from two ideal triangles, one of them folded. -/
def digon : IdealTriangulation (IdealRealization digonSide) (Fin 2) (Fin 4) :=
  ofSide digonSide (by decide) (by unfold SideLeTwo; decide)

/-- The ideal triangle has no inner edge: its matrix `Q̊` has no row and no column, and is the
only matrix of this size. -/
theorem innerFaceMatrix_tri :
    IsEmpty {e : Fin 3 // tri.IsInteriorEdge e} ∧
      ∀ M : Matrix {e : Fin 3 // tri.IsInteriorEdge e} {e : Fin 3 // tri.IsInteriorEdge e} ℤ,
        M = tri.innerFaceMatrix := by
  have key : ∀ e : Fin 3, ∃! p : Unit × Fin 3, (fun (_ : Unit) (k : Fin 3) => k) p.1 p.2 = e := by
    unfold ExistsUnique
    decide
  have h : IsEmpty {e : Fin 3 // tri.IsInteriorEdge e} := ⟨fun a => a.2 (key a.1)⟩
  exact ⟨h, fun M => Matrix.ext fun a => h.elim a⟩

/-- In the square cut by a diagonal the diagonal is the only inner edge, and `Q̊` is the zero
matrix of size one, although the face matrix of the square is not zero: the sides of the
square, which are consecutive sides of the two triangles, are left out. -/
theorem innerFaceMatrix_quad :
    quad.IsInteriorEdge 0 ∧ (∀ a : {e : Fin 5 // quad.IsInteriorEdge e}, (a : Fin 5) = 0) ∧
      quad.innerFaceMatrix = 0 ∧ quad.faceMatrix 1 2 = 1 := by
  have key : ∀ e : Fin 5, (∃! p : Fin 2 × Fin 3, quadSide p.1 p.2 = e) ↔ e ≠ 0 := by
    unfold ExistsUnique
    decide
  have hcol : ∀ a : {e : Fin 5 // quad.IsInteriorEdge e}, (a : Fin 5) = 0 := fun a => by
    by_contra h
    exact a.2 ((key _).2 h)
  refine ⟨fun h => (key 0).1 h rfl, hcol, ?_, by decide⟩
  ext a b
  rw [Matrix.zero_apply, innerFaceMatrix_apply, hcol a, hcol b]
  decide

/-- The inner edges of the pentagon cut by two diagonals are the diagonals `5` and `6`. -/
theorem pent_isInteriorEdge : pent.IsInteriorEdge 5 ∧ pent.IsInteriorEdge 6 ∧
    ∀ a : {e : Fin 7 // pent.IsInteriorEdge e}, (a : Fin 7) = 5 ∨ (a : Fin 7) = 6 := by
  have key : ∀ e : Fin 7, (∃! p : Fin 3 × Fin 3, pentSide p.1 p.2 = e) ↔ e ≠ 5 ∧ e ≠ 6 := by
    unfold ExistsUnique
    decide
  refine ⟨fun h => ((key 5).1 h).1 rfl, fun h => ((key 6).1 h).2 rfl, fun a => ?_⟩
  by_contra h
  rw [not_or] at h
  exact a.2 ((key _).2 h)

/-- In the pentagon the diagonals `5` and `6` are inner edges, and `5` follows `6`
counterclockwise in the middle triangle: the entry of `Q̊` at `6`, `5` is `1` and the entry at
`5`, `6` is `-1`.  With the diagonals in the order `5`, `6` the matrix is the one with rows
`(0, -1)`, `(1, 0)`. -/
theorem innerFaceMatrix_pent :
    ∃ (h5 : pent.IsInteriorEdge 5) (h6 : pent.IsInteriorEdge 6),
      pent.innerFaceMatrix ⟨6, h6⟩ ⟨5, h5⟩ = 1 ∧ pent.innerFaceMatrix ⟨5, h5⟩ ⟨6, h6⟩ = -1 := by
  refine ⟨pent_isInteriorEdge.1, pent_isInteriorEdge.2.1, ?_⟩
  rw [innerFaceMatrix_apply, innerFaceMatrix_apply]
  decide

/-- The matrix `Q̊` of the pentagon is not symmetric and not zero. -/
theorem innerFaceMatrix_pent_ne :
    pent.innerFaceMatrix.transpose ≠ pent.innerFaceMatrix ∧ pent.innerFaceMatrix ≠ 0 := by
  obtain ⟨h5, h6, h⟩ := innerFaceMatrix_pent
  constructor
  · intro hs
    have h2 := congrFun (congrFun hs ⟨5, h5⟩) ⟨6, h6⟩
    rw [Matrix.transpose_apply, h.1, h.2] at h2
    exact absurd h2 (by decide)
  · intro h0
    have h2 := congrFun (congrFun h0 ⟨6, h6⟩) ⟨5, h5⟩
    rw [h.1, Matrix.zero_apply] at h2
    exact absurd h2 (by decide)

/-- The vertex of each corner of the pentagon: the corners `(0, 0)`, `(1, 0)`, `(2, 0)` lie at
the common vertex of the two diagonals. -/
def pentVertex : Fin 3 × Fin 3 → Fin 5 := fun c =>
  (![![0, 1, 2], ![0, 2, 3], ![0, 3, 4]] : Fin 3 → Fin 3 → Fin 5) c.1 c.2

/-- The rank of each corner of the pentagon in the chain of corners at its vertex, counted
counterclockwise from the boundary. -/
def pentRank : Fin 3 × Fin 3 → ℕ := fun c =>
  (![![0, 0, 1], ![1, 0, 1], ![2, 0, 0]] : Fin 3 → Fin 3 → ℕ) c.1 c.2

/-- Lê's relation in the pentagon, at the two diagonals: the entry of `H P Hᵀ` at `6`, `5` is
`-4`, which is `-4` times the entry `1` of `Q̊`. -/
theorem pent_mul_orientationMatrix_mul_transpose
    (a b : {e : Fin 7 // pent.IsInteriorEdge e}) (ha : (a : Fin 7) = 6) (hb : (b : Fin 7) = 5) :
    (pent.faceMatrix.submatrix (fun a : {e : Fin 7 // pent.IsInteriorEdge e} => (a : Fin 7)) id *
        pent.orientationMatrix *
        (pent.faceMatrix.submatrix (fun a : {e : Fin 7 // pent.IsInteriorEdge e} => (a : Fin 7))
          id).transpose) a b = -4 ∧
      (-4 : ℤ) * pent.innerFaceMatrix a b = -4 := by
  have key : (pent.faceMatrix * Surface.orientationMatrix pentSide *
      pent.faceMatrix.transpose) 6 5 = -4 ∧ (-4 : ℤ) * pent.faceMatrix 6 5 = -4 := by
    rw [orientationMatrix_eq_of_rank pentSide pentVertex pentRank
      (by unfold CornerGlued; decide) (by unfold CornerGlued; decide) (by decide)]
    decide
  rw [innerFaceMatrix_apply, ha, hb]
  refine ⟨?_, key.2⟩
  rw [← key.1]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq, ha, hb]
  rfl

/-- The two arcs of the annulus are inner edges. -/
theorem ann_isInteriorEdge : ann.IsInteriorEdge 0 ∧ ann.IsInteriorEdge 1 := by
  have key : (¬ ∃! p : Fin 2 × Fin 3, annSide p.1 p.2 = 0) ∧
      ¬ ∃! p : Fin 2 × Fin 3, annSide p.1 p.2 = 1 := by
    unfold ExistsUnique
    decide
  exact key

/-- In the annulus with one marked point on each boundary circle the two arcs `0` and `1` are
inner edges; they are consecutive sides of both triangles, in the same sense, and the entries
of `Q̊` are `2` and `-2`. -/
theorem innerFaceMatrix_ann :
    ∃ (h0 : ann.IsInteriorEdge 0) (h1 : ann.IsInteriorEdge 1),
      ann.innerFaceMatrix ⟨0, h0⟩ ⟨1, h1⟩ = 2 ∧ ann.innerFaceMatrix ⟨1, h1⟩ ⟨0, h0⟩ = -2 := by
  refine ⟨ann_isInteriorEdge.1, ann_isInteriorEdge.2, ?_⟩
  rw [innerFaceMatrix_apply, innerFaceMatrix_apply]
  decide

/-- The once-punctured torus has no boundary edge, and its matrix `Q̊` is its whole face
matrix, with the entries `±2`. -/
theorem innerFaceMatrix_torus :
    (∀ e : Fin 3, torus.IsInteriorEdge e) ∧
      ∀ a b : {e : Fin 3 // torus.IsInteriorEdge e},
        torus.innerFaceMatrix a b = !![0, 2, -2; -2, 0, 2; 2, -2, 0] a b := by
  have key : ∀ e : Fin 3, ¬ ∃! p : Fin 2 × Fin 3, torusSide p.1 p.2 = e := by
    unfold ExistsUnique
    decide
  refine ⟨key, fun a b => ?_⟩
  have hQ : torus.faceMatrix = !![0, 2, -2; -2, 0, 2; 2, -2, 0] := by decide
  rw [innerFaceMatrix_apply, hQ]

/-- The folded side `0` and the loop `1` of the once-punctured digon are inner edges. -/
theorem digon_isInteriorEdge : digon.IsInteriorEdge 0 ∧ digon.IsInteriorEdge 1 := by
  have key : (¬ ∃! p : Fin 2 × Fin 3, digonSide p.1 p.2 = 0) ∧
      ¬ ∃! p : Fin 2 × Fin 3, digonSide p.1 p.2 = 1 := by
    unfold ExistsUnique
    decide
  exact key

/-- The once-punctured digon is cut into a triangle folded along the edge `0`, inside the loop
`1`, and a triangle between the loop and the two boundary edges.  The edges `0` and `1` are
inner edges; they are consecutive sides of the folded triangle in both senses, and `Q̊` is zero
at them. -/
theorem innerFaceMatrix_digon :
    ∃ (h0 : digon.IsInteriorEdge 0) (h1 : digon.IsInteriorEdge 1),
      digon.innerFaceMatrix ⟨0, h0⟩ ⟨1, h1⟩ = 0 ∧ digon.innerFaceMatrix ⟨1, h1⟩ ⟨0, h0⟩ = 0 := by
  refine ⟨digon_isInteriorEdge.1, digon_isInteriorEdge.2, ?_⟩
  rw [innerFaceMatrix_apply, innerFaceMatrix_apply]
  decide

end InnerFaceMatrixSanity

end Surface
