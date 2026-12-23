/-
Tests for `Surface.IdealTriangulation.vertexMatrix`.
-/
import Canon.Surface.IdealTriangulation.VertexMatrix
import Canon.Surface.IdealTriangulation.InnerFaceMatrix
import Canon.Surface.IdealTriangulation.ExchangeMatrix.Sanity
import Canon.Surface.IdealTriangulation.FaceMatrix.Sanity
import Canon.Lemmas.Cluster.SquareSeed
import Canon.Lemmas.Surface.DartPattern.OrientationMatrix
import Canon.Lemmas.Surface.IdealTriangulation.ClockwiseSign
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the vertex matrix

The vertex matrix of a triangulation, the sum of the local clockwise signs of the half-edges of
two edges, is the orientation matrix of Muller, a signed count of pairs of corners.  It is
antisymmetric with zero diagonal.  When the corners at every vertex form a chain from the
boundary to the boundary, an entry is a signed count of pairs of corners at a common vertex, the
first not after the second in the chain: this is the count of the pairs of half-edges at a
common vertex with the first clockwise to the second.  For a triangulation all of whose vertices lie on the boundary the
vertex matrix `P` satisfies Lê's relations `P Hᵀ = -4 id` and `H P Hᵀ = -4 Q̊` with the face
matrix, where `H` is the face matrix restricted to the rows of the inner edges.  Without
boundary edges the matrix is zero.

Values: in the ideal triangle the vertex matrix is the negative of the face matrix; in the
square cut by a diagonal two sides of the square that meet at an end of the diagonal have the
entry `±1` although they are sides of different triangles; in the pentagon cut by two diagonals
from one vertex the entry at the diagonals is `±1`; in the annulus with one marked point on
each boundary circle the two arcs meet at both marked points and have the entry `±2`, and the
boundary loops have zero entries; the once-punctured torus, outside the source's setting, has
the zero matrix.
-/

namespace Surface

namespace VertexMatrixSanity

open IdealTriangulation

/-! ### Properties -/

section

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F]
  (T : IdealTriangulation S F E)

/-- Lê's vertex matrix is Muller's orientation matrix of the triangulation: the pairs of
half-edges at a common vertex, the first clockwise to the second, are the pairs of corners that
the orientation matrix counts. -/
theorem vertexMatrix_eq_orientationMatrix : T.vertexMatrix = T.orientationMatrix := by
  ext a b
  rw [IdealTriangulation.vertexMatrix, Matrix.of_apply]
  exact T.finsum_clockwiseSign_eq_orientationMatrix a b

/-- The vertex matrix is antisymmetric: exchanging the two half-edges of a pair exchanges
clockwise and counterclockwise. -/
theorem vertexMatrix_transpose : T.vertexMatrix.transpose = -T.vertexMatrix := by
  ext a b
  rw [Matrix.transpose_apply, Matrix.neg_apply, vertexMatrix_eq_orientationMatrix]
  exact ExchangeMatrixSanity.orientationMatrix_skew T b a

/-- The diagonal of the vertex matrix vanishes: two half-edges of the same edge contribute
nothing. -/
theorem vertexMatrix_self (a : E) : T.vertexMatrix a a = 0 := by
  rw [vertexMatrix_eq_orientationMatrix]
  exact ExchangeMatrixSanity.orientationMatrix_self T a

/-- The entries count pairs of half-edges.  Suppose every corner of a face has a label `v`, its
vertex, and a rank `rk`, its place in the chain of the corners at that vertex, counted
counterclockwise from the boundary: the next corner counterclockwise has the same label and the
next rank, every corner of nonzero rank is the next one of some corner, and a corner is
determined by its label and its rank.  The half-edges at a vertex are, in counterclockwise
order, the sides that start at the corners of its chain, followed by the side that ends at the
last corner.  So a pair of half-edges at one vertex, the first clockwise to the second, is a
pair of corners `c`, `c'` at that vertex with `c` not after `c'`, the first half-edge being the
side that starts at `c` and the second the side that ends at `c'`.  The entry at `a`, `b` is
the number of such pairs with the first half-edge on `a` and the second on `b`, minus the
number of those with the first on `b` and the second on `a`. -/
theorem vertexMatrix_eq_of_rank [DecidableEq E] {β : Type*} [DecidableEq β]
    (v : F × Fin 3 → β) (rk : F × Fin 3 → ℕ)
    (h1 : ∀ c d, CornerGlued T.side d c → v c = v d ∧ rk d = rk c + 1)
    (h2 : ∀ d, rk d ≠ 0 → ∃ c, CornerGlued T.side d c)
    (h3 : ∀ c d, v c = v d → rk c = rk d → c = d) (a b : E) :
    T.vertexMatrix a b = ∑ c : F × Fin 3, ∑ c' : F × Fin 3,
      if v c = v c' ∧ rk c ≤ rk c' then
        ((if T.side c.1 c.2 = a ∧ T.side c'.1 (c'.2 + 2) = b then 1 else 0) -
          (if T.side c.1 c.2 = b ∧ T.side c'.1 (c'.2 + 2) = a then 1 else 0))
      else 0 := by
  rw [vertexMatrix_eq_orientationMatrix,
    ExchangeMatrixSanity.orientationMatrix_eq_of_rank T v rk h1 h2 h3, Matrix.of_apply]

/-- **Lê's relation (9)**, which is Muller's compatibility of the orientation matrix with the
exchange matrix.  For a triangulation all of whose vertices lie on the boundary, let `H` be the
face matrix restricted to the rows of the inner edges.  Then `P Hᵀ` is `-4` times the matrix
with the entry `1` at an inner edge and itself and `0` elsewhere. -/
theorem vertexMatrix_mul_transpose_apply [Fintype E] [DecidableEq E]
    (hT : ∀ p : T.Vertex, T.IsBoundaryVertex p) (a : E) (b : {e : E // T.IsInteriorEdge e}) :
    (T.vertexMatrix *
        (T.faceMatrix.submatrix (fun a : {e : E // T.IsInteriorEdge e} => (a : E)) id).transpose)
      a b = if a = (b : E) then -4 else 0 := by
  have hQ : T.faceMatrix = T.skewAdjacency :=
    FaceMatrixSanity.faceMatrix_eq_skewAdjacency T
  have h := T.orientationMatrix_mul_skewAdjacency_apply hT a b b.2
  rw [Matrix.mul_apply, ← hQ] at h
  have h2 : ∑ j, T.orientationMatrix a j * T.faceMatrix b j =
      -∑ j, T.orientationMatrix a j * T.faceMatrix j b := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [FaceMatrixSanity.faceMatrix_skew T b j]
    ring
  rw [Matrix.mul_apply, vertexMatrix_eq_orientationMatrix]
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  rw [h2, h]
  split_ifs <;> simp

/-- **Lê's Lemma 4.4(a).**  For a triangulation all of whose vertices lie on the boundary, with
`H` the face matrix restricted to the rows of the inner edges and `Q̊` its restriction to the
rows and the columns of the inner edges, `H P Hᵀ = -4 Q̊`. -/
theorem mul_vertexMatrix_mul_transpose [Fintype E] [DecidableEq E]
    (hT : ∀ p : T.Vertex, T.IsBoundaryVertex p) :
    T.faceMatrix.submatrix (fun a : {e : E // T.IsInteriorEdge e} => (a : E)) id *
        T.vertexMatrix *
        (T.faceMatrix.submatrix (fun a : {e : E // T.IsInteriorEdge e} => (a : E)) id).transpose =
      (-4 : ℤ) • T.innerFaceMatrix := by
  ext a b
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [vertexMatrix_mul_transpose_apply T hT, Matrix.submatrix_apply, id_eq,
    Matrix.smul_apply, IdealTriangulation.innerFaceMatrix]
  simp [mul_comm]

/-- The default outside the source's setting: in a triangulation without boundary edges every
vertex lies in the interior of the surface, every pair of half-edges at a vertex is counted
both ways, and the vertex matrix is zero. -/
theorem vertexMatrix_eq_zero_of_forall_isInteriorEdge (h : ∀ e, T.IsInteriorEdge e) :
    T.vertexMatrix = 0 := by
  rw [vertexMatrix_eq_orientationMatrix]
  exact ExchangeMatrixSanity.orientationMatrix_eq_zero_of_forall_not_isBoundaryEdge T h

end

/-! ### Values -/

/-- The labelling of the ideal triangle: the side `k` lies on the edge `k`. -/
def triSide : Unit → Fin 3 → Fin 3 := fun _ k => k

/-- The ideal triangle, triangulated by itself. -/
def tri : IdealTriangulation (IdealRealization triSide) Unit (Fin 3) :=
  ofSide triSide (by decide) (by unfold SideLeTwo; decide)

/-- The labelling of the square cut by the diagonal `0`: the sides of the square are
`1, 2, 3, 4` in counterclockwise order, and the diagonal joins the common vertex of `4` and `1`
to the common vertex of `2` and `3`. -/
def quadSide : Fin 2 → Fin 3 → Fin 5 := ![![1, 2, 0], ![0, 3, 4]]

/-- The square, glued from two ideal triangles along one side of each. -/
def quad : IdealTriangulation (IdealRealization quadSide) (Fin 2) (Fin 5) :=
  ofSide quadSide (by decide) (by unfold SideLeTwo; decide)

/-- The vertex of each corner of the square: the corners `(0, 0)` and `(1, 0)` lie at one end
of the diagonal and the corners `(0, 2)` and `(1, 1)` at the other. -/
def quadVertex : Fin 2 × Fin 3 → Fin 4 := fun c =>
  (![![0, 1, 2], ![0, 2, 3]] : Fin 2 → Fin 3 → Fin 4) c.1 c.2

/-- The rank of each corner of the square in the chain of corners at its vertex, counted
counterclockwise from the boundary. -/
def quadRank : Fin 2 × Fin 3 → ℕ := fun c =>
  (![![0, 0, 1], ![1, 0, 0]] : Fin 2 → Fin 3 → ℕ) c.1 c.2

/-- The labelling of the pentagon cut by the two diagonals `5` and `6` from one vertex; the
sides of the pentagon are `0, 1, 2, 3, 4` in counterclockwise order. -/
def pentSide : Fin 3 → Fin 3 → Fin 7 := ![![0, 1, 5], ![5, 2, 6], ![6, 3, 4]]

/-- The pentagon, glued from three ideal triangles. -/
def pent : IdealTriangulation (IdealRealization pentSide) (Fin 3) (Fin 7) :=
  ofSide pentSide (by decide) (by unfold SideLeTwo; decide)

/-- The vertex of each corner of the pentagon: the corners `(0, 0)`, `(1, 0)`, `(2, 0)` lie at
the common vertex of the two diagonals. -/
def pentVertex : Fin 3 × Fin 3 → Fin 5 := fun c =>
  (![![0, 1, 2], ![0, 2, 3], ![0, 3, 4]] : Fin 3 → Fin 3 → Fin 5) c.1 c.2

/-- The rank of each corner of the pentagon in the chain of corners at its vertex, counted
counterclockwise from the boundary. -/
def pentRank : Fin 3 × Fin 3 → ℕ := fun c =>
  (![![0, 0, 1], ![1, 0, 1], ![2, 0, 0]] : Fin 3 → Fin 3 → ℕ) c.1 c.2

/-- The labelling of the annulus with one marked point on each boundary circle: two arcs `0`
and `1` join the two marked points, `2` is the outer and `3` the inner boundary edge. -/
def annSide : Fin 2 → Fin 3 → Fin 4 := ![![2, 0, 1], ![1, 3, 0]]

/-- The annulus, glued from two ideal triangles along two sides of each. -/
def ann : IdealTriangulation (IdealRealization annSide) (Fin 2) (Fin 4) :=
  ofSide annSide (by decide) (by unfold SideLeTwo; decide)

/-- The vertex of each corner of the annulus: `0` is the marked point of the outer circle and
`1` the marked point of the inner circle. -/
def annVertex : Fin 2 × Fin 3 → Fin 2 := fun c =>
  (![![0, 0, 1], ![0, 1, 1]] : Fin 2 → Fin 3 → Fin 2) c.1 c.2

/-- The rank of each corner of the annulus in the chain of corners at its vertex, counted
counterclockwise from the boundary. -/
def annRank : Fin 2 × Fin 3 → ℕ := fun c =>
  (![![0, 2, 1], ![1, 0, 2]] : Fin 2 → Fin 3 → ℕ) c.1 c.2

/-- The labelling of the once-punctured torus: two triangles with the same three edges. -/
def torusSide : Fin 2 → Fin 3 → Fin 3 := fun _ k => k

/-- The once-punctured torus, glued from two ideal triangles along all their sides. -/
def torus : IdealTriangulation (IdealRealization torusSide) (Fin 2) (Fin 3) :=
  ofSide torusSide (fun e => ⟨0, e, rfl⟩) (by unfold SideLeTwo; decide)

/-- The vertex matrix of the ideal triangle.  At the vertex where the side `0` ends and the
side `1` starts, the half-edge of `1` is clockwise to the half-edge of `0`: the entry at `1`,
`0` is `1` and the entry at `0`, `1` is `-1`. -/
theorem vertexMatrix_tri : tri.vertexMatrix = !![0, -1, 1; 1, 0, -1; -1, 1, 0] := by
  rw [vertexMatrix_eq_orientationMatrix]
  change Surface.orientationMatrix triSide = _
  rw [Surface.orientationMatrix_eq_of_rank triSide (fun c => c.2) (fun _ => 0)
    (by unfold CornerGlued; decide) (fun b hb => absurd rfl hb) (by decide)]
  decide

/-- In the ideal triangle the vertex matrix is the negative of the face matrix, and it is not
the face matrix. -/
theorem vertexMatrix_tri_eq_neg_faceMatrix :
    tri.vertexMatrix = -tri.faceMatrix ∧ tri.vertexMatrix ≠ tri.faceMatrix := by
  rw [vertexMatrix_tri]
  decide

/-- The vertex matrix of the square cut by a diagonal.  At one end of the diagonal `0` the
half-edges are, in counterclockwise order, those of `1`, `0`, `4`; at the other end, those of
`3`, `0`, `2`; at the two other corners of the square, those of `2`, `1` and of `4`, `3`. -/
theorem vertexMatrix_quad :
    quad.vertexMatrix =
      !![0, -1, 1, -1, 1; 1, 0, -1, 0, 1; -1, 1, 0, -1, 0; 1, 0, 1, 0, -1; -1, -1, 0, 1, 0] := by
  rw [vertexMatrix_eq_orientationMatrix]
  change Surface.orientationMatrix quadSide = _
  rw [Surface.orientationMatrix_eq_of_rank quadSide quadVertex quadRank
    (by unfold CornerGlued; decide) (by unfold CornerGlued; decide) (by decide)]
  decide

/-- The sides `1` and `4` of the square meet at an end of the diagonal, on the two sides of the
diagonal.  They are not sides of a common triangle, so their entry in the face matrix
vanishes, but the half-edge of `1` is clockwise to the half-edge of `4`: the vertex matrix is
neither the face matrix nor its negative. -/
theorem vertexMatrix_quad_one_four :
    quad.vertexMatrix 1 4 = 1 ∧ quad.vertexMatrix 4 1 = -1 ∧ quad.faceMatrix 1 4 = 0 := by
  rw [vertexMatrix_quad]
  decide

/-- Lê's relation (9) in the square, whose only inner edge is the diagonal `0`: the row of the
diagonal in the face matrix pairs with the row of an edge in the vertex matrix to `-4` for the
diagonal itself and to `0` for the four sides. -/
theorem vertexMatrix_quad_mul_faceMatrix (a : Fin 5) :
    ∑ c, quad.vertexMatrix a c * quad.faceMatrix 0 c = if a = 0 then -4 else 0 := by
  rw [vertexMatrix_quad]
  revert a
  decide

/-- In the pentagon the diagonals `5` and `6` meet only at their common vertex, where the
half-edge of `5` is clockwise to the half-edge of `6`: the entry at `5`, `6` is `1` and the
entry at `6`, `5` is `-1`.  In the face matrix the signs are the opposite ones. -/
theorem vertexMatrix_pent :
    pent.vertexMatrix 5 6 = 1 ∧ pent.vertexMatrix 6 5 = -1 ∧ pent.faceMatrix 5 6 = -1 := by
  rw [vertexMatrix_eq_of_rank pent pentVertex pentRank
    (by unfold CornerGlued; decide) (by unfold CornerGlued; decide) (by decide),
    vertexMatrix_eq_of_rank pent pentVertex pentRank
    (by unfold CornerGlued; decide) (by unfold CornerGlued; decide) (by decide)]
  decide

/-- The sides `0` and `4` of the pentagon meet at the common vertex of the two diagonals, with
the two diagonals between them: the half-edge of `0` is clockwise to the half-edge of `4`,
and the entry is `1`, although the two sides lie on triangles without a common side. -/
theorem vertexMatrix_pent_zero_four :
    pent.vertexMatrix 0 4 = 1 ∧ pent.faceMatrix 0 4 = 0 := by
  rw [vertexMatrix_eq_of_rank pent pentVertex pentRank
    (by unfold CornerGlued; decide) (by unfold CornerGlued; decide) (by decide)]
  decide

/-- The vertex matrix of the annulus with one marked point on each boundary circle.  The two
arcs `0` and `1` meet at both marked points, and at each of them the half-edge of `1` is
clockwise to the half-edge of `0`: the entries are `2` and `-2`.  Each boundary edge is a loop,
whose two half-edges at its marked point are the first and the last one there; every other
half-edge is clockwise to one of them and counterclockwise to the other, and the entries of the
boundary edges vanish. -/
theorem vertexMatrix_ann :
    ann.vertexMatrix = !![0, -2, 0, 0; 2, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  rw [vertexMatrix_eq_orientationMatrix]
  change Surface.orientationMatrix annSide = _
  rw [Surface.orientationMatrix_eq_of_rank annSide annVertex annRank
    (by unfold CornerGlued; decide) (by unfold CornerGlued; decide) (by decide)]
  decide

/-- The once-punctured torus has no boundary edge: its only vertex lies in the interior of the
surface, which the source excludes, and its vertex matrix is zero, while its face matrix is
not. -/
theorem vertexMatrix_torus : torus.vertexMatrix = 0 ∧ torus.faceMatrix 0 1 = 2 := by
  have key : ∀ e : Fin 3, ¬ ∃! p : Fin 2 × Fin 3, torusSide p.1 p.2 = e := by
    unfold ExistsUnique
    decide
  exact ⟨vertexMatrix_eq_zero_of_forall_isInteriorEdge torus key, by decide⟩

end VertexMatrixSanity

end Surface
