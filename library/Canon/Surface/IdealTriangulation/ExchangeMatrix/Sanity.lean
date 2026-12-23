/-
Tests for `Surface.IdealTriangulation.exchangeMatrix` and
`Surface.IdealTriangulation.orientationMatrix`.
-/
import Canon.Surface.IdealTriangulation.ExchangeMatrix
import Canon.Surface.IdealTriangulation.Moves.Sanity
import Canon.Surface.IdealTriangulation.Vertex.Sanity
import Canon.Surface.IdealTriangulation.Witnesses.Triangle
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.IdealVertex
import Canon.Lemmas.Surface.DartPattern.FlipSide
import Canon.Lemmas.Surface.DartPattern.OrientationMatrix
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the exchange matrix and the orientation matrix of an ideal triangulation

Exchange matrix.  Values: the single triangle has no column; the square cut by a diagonal has the
single column of the diagonal, with the four sides of the square as neighbours in alternating
signs, and the flip of the diagonal negates that column; the pentagon cut by two diagonals has
the principal part of type `A₂`; the annulus with one marked point on each boundary circle has
that of the Kronecker quiver; the once-punctured torus has the Markov quiver.  The columns are
named with the proofs that they are not boundary edges.  Properties: the entries are those of
the skew-adjacency matrix, the square part at the non-boundary edges is skew-symmetric, and
the entries count corners and every column sums to zero.

A diagonal exchange is a mutation: for two triangulations related by a diagonal exchange, all
the ideal vertices lying on the boundary, the exchange matrix of the second is the mutation of
the exchange matrix of the first at the exchanged edge, and the orientation matrix becomes
`Eᵀ * Λ * E`.  This is checked in general, for the unit square cut by its two diagonals, and by
computing both sides for the pentagon, where the mutation has a product term.

Sinks and cuts.  A non-boundary edge whose two following sides, in the two triangles at it, are
boundary edges is a sink: the entries of its column at the non-boundary edges are non-negative,
and the entry at the third side of a triangle is positive (Muller, Lemma 9.6); the mirror
position gives a source; in the pentagon one diagonal is a sink and the other a source.  Cutting
along an edge deletes its row and its column (Muller, Proposition 9.3): when two boundary edges
of a triangulation are glued, the exchange matrix of the glued triangulation has the same
entries away from the new edge, whose row is the sum of the rows of the two glued edges; the
square is the annulus cut along an arc.

At a self-folded triangle, which needs a puncture, the folded side has a zero row and a zero
column: in general and in the once-punctured digon.

Orientation matrix.  Values: the single triangle, where it is the negative of the skew-adjacency
matrix; the square, where two sides of the square that are not adjacent in a triangle but end at
the same corner of the square have a nonzero entry; the pentagon and the annulus.  Properties:
skew-symmetry, a rule to compute it from a ranking of the corners at each vertex, and the
compatibility with the exchange matrix: for every triangulation all of whose ideal vertices lie
on the boundary, and in the examples, the product of the orientation matrix with the exchange
matrix is four times the inclusion of the non-boundary edges.  The default at a vertex in the
interior: the matrix of a triangulation without boundary edges vanishes, as for the
once-punctured torus, and in the once-punctured digon the end at the puncture counts for
nothing.
-/

namespace Surface

namespace ExchangeMatrixSanity

open IdealTriangulation

/-! ### Properties -/

section

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [DecidableEq E]
  (T : IdealTriangulation S F E)

/-- The entries of the exchange matrix are those of the skew-adjacency matrix, at the columns of
the edges that are not boundary edges. -/
theorem exchangeMatrix_apply (i : E) (j : {e : E // ¬ T.IsBoundaryEdge e}) :
    T.exchangeMatrix i j = T.skewAdjacency i j :=
  rfl

/-- The square part at the non-boundary edges is skew-symmetric. -/
theorem exchangeMatrix_skew (i j : {e : E // ¬ T.IsBoundaryEdge e}) :
    T.exchangeMatrix (i : E) j = -T.exchangeMatrix (j : E) i :=
  T.skewAdjacency_apply_eq_neg i j

/-- The entry of a column in its own row vanishes. -/
theorem exchangeMatrix_self (j : {e : E // ¬ T.IsBoundaryEdge e}) :
    T.exchangeMatrix (j : E) j = 0 := by
  have h := exchangeMatrix_skew T j j
  omega

/-- The row of an edge `i` at the column `j` counts the corners of the triangulation: those at
which `i` is followed counterclockwise around the triangle by `j`, minus those at which `j` is
followed by `i`. -/
theorem exchangeMatrix_eq_sum (i : E) (j : {e : E // ¬ T.IsBoundaryEdge e}) :
    T.exchangeMatrix i j = ∑ f, ∑ k : Fin 3,
      ((if T.side f k = i ∧ T.side f (k + 1) = j then 1 else 0) -
        (if T.side f k = j ∧ T.side f (k + 1) = i then 1 else 0)) :=
  rfl

/-- Every column sums to zero: a non-boundary edge has as many neighbours that follow it clockwise
as neighbours that it follows. -/
theorem sum_exchangeMatrix [Fintype E]
    (j : {e : E // ¬ T.IsBoundaryEdge e}) : ∑ i, T.exchangeMatrix i j = 0 := by
  simp only [exchangeMatrix_eq_sum T]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, ite_and,
    eq_comm (b := (j : E))]
  have h : ∀ g : Fin 3 → ℤ, ∑ k, g (k + 1) = ∑ k, g k := fun g =>
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun k => rfl
  rw [h fun k => if (j : E) = T.side f k then 1 else 0]
  simp

omit [Fintype F] [DecidableEq E] in
/-- An edge that is two consecutive sides of one face, the folded side of a self-folded
triangle, is not a boundary edge: it is a column of the exchange matrix. -/
theorem not_isBoundaryEdge_of_side_eq (f : F) (k : Fin 3) (h : T.side f k = T.side f (k + 1)) :
    ¬ T.IsBoundaryEdge (T.side f k) := by
  intro hb
  have h1 : ((f, k) : F × Fin 3) = (f, k + 1) := hb.unique rfl h.symm
  have h2 : ∀ k : Fin 3, k ≠ k + 1 := by decide
  exact h2 k (congrArg Prod.snd h1)

/-- At a self-folded triangle the folded side has a zero row and a zero column: if an edge is two
consecutive sides of one face, so that it ends at a puncture inside the loop formed by the third
side, the pairs of its ends cancel.  No triangle is self-folded when all the marked points lie
on the boundary. -/
theorem exchangeMatrix_of_side_eq (f : F) (k : Fin 3) (h : T.side f k = T.side f (k + 1)) :
    (∀ j, T.exchangeMatrix (T.side f k) j = 0) ∧
      ∀ i, T.exchangeMatrix i ⟨T.side f k, not_isBoundaryEdge_of_side_eq T f k h⟩ = 0 := by
  refine ⟨fun j => T.skewAdjacency_side_eq_zero h j, fun i => ?_⟩
  change T.skewAdjacency i (T.side f k) = 0
  rw [T.skewAdjacency_apply_eq_neg i, T.skewAdjacency_side_eq_zero h, neg_zero]

end

/-! ### Values -/

/-- The single triangle has no edge that is not a boundary edge, so its exchange matrix has no
column. -/
theorem triangle_isEmpty : IsEmpty {e : Fin 3 // ¬ triangle.IsBoundaryEdge e} := by
  refine ⟨fun j => j.2 ⟨((), j.1), rfl, ?_⟩⟩
  rintro ⟨u, k⟩ h
  exact Prod.ext rfl h

/-- The labelling of the square cut by the diagonal `0`, with sides `1, 2` on one triangle and
`3, 4` on the other. -/
def quadSide : Fin 2 → Fin 3 → Fin 5 := ![![1, 2, 0], ![0, 3, 4]]

/-- The square obtained by gluing two ideal triangles along one side of each. -/
def quad : IdealTriangulation (IdealRealization quadSide) (Fin 2) (Fin 5) :=
  ofSide quadSide (by decide) (by unfold SideLeTwo; decide)

/-- The boundary edges of the square are its four sides. -/
theorem quad_isBoundaryEdge_iff (e : Fin 5) : quad.IsBoundaryEdge e ↔ e ≠ 0 := by
  have key : ∀ e : Fin 5, (∃! p : Fin 2 × Fin 3, quadSide p.1 p.2 = e) ↔ e ≠ 0 := by
    unfold ExistsUnique
    decide
  exact key e

/-- The diagonal is the only column of the exchange matrix of the square. -/
theorem quad_column_eq (j : {e : Fin 5 // ¬ quad.IsBoundaryEdge e}) : (j : Fin 5) = 0 := by
  by_contra h
  exact j.2 ((quad_isBoundaryEdge_iff _).2 h)

/-- The column of the diagonal of the square: the four sides of the square are its neighbours,
with alternating signs around the square. -/
theorem quad_exchangeMatrix (j : {e : Fin 5 // ¬ quad.IsBoundaryEdge e}) :
    (fun i => quad.exchangeMatrix i j) = ![0, -1, 1, -1, 1] := by
  have key : (fun i => quad.skewAdjacency i 0) = ![0, -1, 1, -1, 1] := by decide
  rw [← key]
  funext i
  change quad.skewAdjacency i j = quad.skewAdjacency i 0
  rw [quad_column_eq j]

/-- The diagonal of the square is not a boundary edge: the exchange matrix of the square has a
column. -/
theorem quad_not_isBoundaryEdge_zero : ¬ quad.IsBoundaryEdge 0 := fun h =>
  (quad_isBoundaryEdge_iff 0).1 h rfl

/-- The column of the diagonal of the square, named with the proof that the diagonal is not a
boundary edge. -/
theorem quad_exchangeMatrix_zero :
    (fun i => quad.exchangeMatrix i ⟨0, quad_not_isBoundaryEdge_zero⟩) = ![0, -1, 1, -1, 1] :=
  quad_exchangeMatrix _

/-- The labelling of the pentagon cut by the two diagonals `5` and `6` from one vertex; the
sides of the pentagon are `0, 1, 2, 3, 4` in counterclockwise order. -/
def pentSide : Fin 3 → Fin 3 → Fin 7 := ![![0, 1, 5], ![5, 2, 6], ![6, 3, 4]]

/-- The pentagon obtained by gluing three ideal triangles. -/
def pent : IdealTriangulation (IdealRealization pentSide) (Fin 3) (Fin 7) :=
  ofSide pentSide (by decide) (by unfold SideLeTwo; decide)

/-- The non-boundary edges of the pentagon are its two diagonals. -/
theorem pent_isBoundaryEdge_iff (e : Fin 7) : pent.IsBoundaryEdge e ↔ e ≠ 5 ∧ e ≠ 6 := by
  have key : ∀ e : Fin 7, (∃! p : Fin 3 × Fin 3, pentSide p.1 p.2 = e) ↔ e ≠ 5 ∧ e ≠ 6 := by
    unfold ExistsUnique
    decide
  exact key e

/-- The two diagonals of the pentagon are not boundary edges: its exchange matrix has two
columns. -/
theorem pent_not_isBoundaryEdge : ¬ pent.IsBoundaryEdge 5 ∧ ¬ pent.IsBoundaryEdge 6 :=
  ⟨fun h => ((pent_isBoundaryEdge_iff 5).1 h).1 rfl,
    fun h => ((pent_isBoundaryEdge_iff 6).1 h).2 rfl⟩

/-- The square part of the exchange matrix of the pentagon is the exchange matrix of type `A₂`:
the entry at the diagonals `6`, `5` is `1`. -/
theorem pent_exchangeMatrix :
    pent.exchangeMatrix 6 ⟨5, pent_not_isBoundaryEdge.1⟩ = 1 ∧
      pent.exchangeMatrix 5 ⟨6, pent_not_isBoundaryEdge.2⟩ = -1 := by
  have key : pent.skewAdjacency 6 5 = 1 ∧ pent.skewAdjacency 5 6 = -1 := by decide
  exact key

/-- The two columns of the exchange matrix of the pentagon, with the rows of the boundary edges:
the diagonal `5` has the neighbours `0, 1, 2, 6` and the diagonal `6` the neighbours
`2, 3, 4, 5`. -/
theorem pent_exchangeMatrix_columns :
    (fun i => pent.exchangeMatrix i ⟨5, pent_not_isBoundaryEdge.1⟩) =
        ![-1, 1, -1, 0, 0, 0, 1] ∧
      (fun i => pent.exchangeMatrix i ⟨6, pent_not_isBoundaryEdge.2⟩) =
        ![0, 0, 1, -1, 1, -1, 0] := by
  have key : (fun i => pent.skewAdjacency i 5) = ![-1, 1, -1, 0, 0, 0, 1] ∧
      (fun i => pent.skewAdjacency i 6) = ![0, 0, 1, -1, 1, -1, 0] := by decide
  exact key

/-- The labelling of the annulus with one marked point on each boundary circle: two arcs `0`
and `1` join the two marked points, `2` is the outer and `3` the inner boundary edge. -/
def annSide : Fin 2 → Fin 3 → Fin 4 := ![![2, 0, 1], ![1, 3, 0]]

/-- The annulus obtained by gluing two ideal triangles along two sides of each. -/
def ann : IdealTriangulation (IdealRealization annSide) (Fin 2) (Fin 4) :=
  ofSide annSide (by decide) (by unfold SideLeTwo; decide)

/-- The two arcs of the annulus are not boundary edges, and its two boundary edges are. -/
theorem ann_isBoundaryEdge_iff (e : Fin 4) : ann.IsBoundaryEdge e ↔ e = 2 ∨ e = 3 := by
  have key : ∀ e : Fin 4, (∃! p : Fin 2 × Fin 3, annSide p.1 p.2 = e) ↔ e = 2 ∨ e = 3 := by
    unfold ExistsUnique
    decide
  exact key e

/-- The two arcs of the annulus are not boundary edges: its exchange matrix has two columns. -/
theorem ann_not_isBoundaryEdge : ¬ ann.IsBoundaryEdge 0 ∧ ¬ ann.IsBoundaryEdge 1 := by
  have key : ∀ e : Fin 4, e = 0 ∨ e = 1 → ¬ (e = 2 ∨ e = 3) := by decide
  exact ⟨fun h => key 0 (Or.inl rfl) ((ann_isBoundaryEdge_iff 0).1 h),
    fun h => key 1 (Or.inr rfl) ((ann_isBoundaryEdge_iff 1).1 h)⟩

/-- The square part of the exchange matrix of the annulus is that of the Kronecker quiver: the
two arcs are neighbours at both marked points. -/
theorem ann_exchangeMatrix :
    ann.exchangeMatrix 0 ⟨1, ann_not_isBoundaryEdge.2⟩ = 2 ∧
      ann.exchangeMatrix 1 ⟨0, ann_not_isBoundaryEdge.1⟩ = -2 := by
  have key : ann.skewAdjacency 0 1 = 2 ∧ ann.skewAdjacency 1 0 = -2 := by decide
  exact key

/-- The labelling of the once-punctured torus: two triangles with the same three edges. -/
def torusSide : Fin 2 → Fin 3 → Fin 3 := fun _ k => k

/-- The once-punctured torus, glued from two ideal triangles along all their sides. -/
def torus : IdealTriangulation (IdealRealization torusSide) (Fin 2) (Fin 3) :=
  ofSide torusSide (fun e => ⟨0, e, rfl⟩) (by unfold SideLeTwo; decide)

/-- The once-punctured torus has no boundary edge: every edge is a column of its exchange
matrix. -/
theorem torus_not_isBoundaryEdge (e : Fin 3) : ¬ torus.IsBoundaryEdge e := by
  have key : ∀ e : Fin 3, ¬ ∃! p : Fin 2 × Fin 3, torusSide p.1 p.2 = e := by
    unfold ExistsUnique
    decide
  exact key e

/-- The exchange matrix of the once-punctured torus is the Markov quiver: every arrow is
doubled. -/
theorem torus_exchangeMatrix (i : Fin 3) (j : {e : Fin 3 // ¬ torus.IsBoundaryEdge e}) :
    torus.exchangeMatrix i j = !![0, 2, -2; -2, 0, 2; 2, -2, 0] i j := by
  have key : torus.skewAdjacency = !![0, 2, -2; -2, 0, 2; 2, -2, 0] := by decide
  rw [← key]
  rfl

/-- The labelling of the square cut by its other diagonal: the flip of the square `quadSide` at
its diagonal `0`, which now joins the two other corners of the square. -/
def flipQuadSide : Fin 2 → Fin 3 → Fin 5 := ![![1, 0, 4], ![2, 3, 0]]

/-- The flipped square. -/
def flipQuad : IdealTriangulation (IdealRealization flipQuadSide) (Fin 2) (Fin 5) :=
  ofSide flipQuadSide (by decide) (by unfold SideLeTwo; decide)

/-- A flip acts on the exchange matrix as the mutation at the flipped edge: the column of the
new diagonal of the square is the negative of the column of the old diagonal. -/
theorem flipQuad_exchangeMatrix (j : {e : Fin 5 // ¬ flipQuad.IsBoundaryEdge e}) :
    (fun i => flipQuad.exchangeMatrix i j) = ![0, 1, -1, 1, -1] := by
  have hb : ∀ e : Fin 5, (∃! p : Fin 2 × Fin 3, flipQuadSide p.1 p.2 = e) ↔ e ≠ 0 := by
    unfold ExistsUnique
    decide
  have hj : (j : Fin 5) = 0 := by
    by_contra h
    exact j.2 ((hb _).2 h)
  have key : (fun i => flipQuad.skewAdjacency i 0) = ![0, 1, -1, 1, -1] := by decide
  rw [← key]
  funext i
  change flipQuad.skewAdjacency i j = flipQuad.skewAdjacency i 0
  rw [hj]

/-- The labelling of the once-punctured digon: the self-folded triangle `0`, whose sides `0` and
`1` lie on the edge `0` that ends at the puncture and whose third side is the loop `1` around the
puncture, and the triangle `1` between the loop and the two boundary edges `2` and `3`. -/
def digonSide : Fin 2 → Fin 3 → Fin 4 := ![![0, 0, 1], ![1, 2, 3]]

/-- The once-punctured digon, glued from a self-folded triangle and a second triangle. -/
def digon : IdealTriangulation (IdealRealization digonSide) (Fin 2) (Fin 4) :=
  ofSide digonSide (by decide) (by unfold SideLeTwo; decide)

/-- The folded side and the loop of the once-punctured digon are not boundary edges. -/
theorem digon_not_isBoundaryEdge : ¬ digon.IsBoundaryEdge 0 ∧ ¬ digon.IsBoundaryEdge 1 := by
  have key : (¬ ∃! p : Fin 2 × Fin 3, digonSide p.1 p.2 = 0) ∧
      ¬ ∃! p : Fin 2 × Fin 3, digonSide p.1 p.2 = 1 := by
    unfold ExistsUnique
    decide
  exact key

/-- The exchange matrix of the once-punctured digon.  The column of the loop `1` holds the two
boundary edges, and the folded side `0` has a zero column and a zero row. -/
theorem digon_exchangeMatrix :
    (fun i => digon.exchangeMatrix i ⟨0, digon_not_isBoundaryEdge.1⟩) = ![0, 0, 0, 0] ∧
      (fun i => digon.exchangeMatrix i ⟨1, digon_not_isBoundaryEdge.2⟩) = ![0, 0, -1, 1] ∧
      digon.exchangeMatrix 0 = 0 := by
  have key : (fun i => digon.skewAdjacency i 0) = ![0, 0, 0, 0] ∧
      (fun i => digon.skewAdjacency i 1) = ![0, 0, -1, 1] ∧
      digon.skewAdjacency 0 = 0 := by decide
  exact ⟨key.1, key.2.1, funext fun j => congrFun key.2.2 j⟩

/-! ### A diagonal exchange is a mutation -/

section

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [DecidableEq F]
  [DecidableEq E] {T T' : IdealTriangulation S F E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- Flip = mutation (Fomin, Shapiro and Thurston, Proposition 4.8; Muller, Theorem 7.9).  Let the
ideal triangulation `T'` be obtained from `T` by the diagonal exchange at an edge, all the ideal
vertices of `T` lying on the boundary.  Then the two triangulations have the same boundary
edges, the exchanged edge is not one of them, and the exchange matrix of `T'` is the mutation of
the exchange matrix of `T` at the exchanged edge. -/
theorem exchangeMatrix_of_isDiagonalExchange (hex : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂)
    (hT : ∀ p : T.Vertex, T.IsBoundaryVertex p) :
    (∀ e, T'.IsBoundaryEdge e ↔ T.IsBoundaryEdge e) ∧ ¬ T.IsBoundaryEdge (T.side f₁ k₁) ∧
      ∀ (i j : E) (hj' : ¬ T'.IsBoundaryEdge j) (hj : ¬ T.IsBoundaryEdge j)
        (hk : ¬ T.IsBoundaryEdge (T.side f₁ k₁)),
        T'.exchangeMatrix i ⟨j, hj'⟩ =
          Cluster.matrixMutation Subtype.val T.exchangeMatrix ⟨T.side f₁ k₁, hk⟩ i ⟨j, hj⟩ :=
  ⟨hex.isBoundaryEdge_iff, hex.not_isBoundaryEdge,
    fun i j hj' _ _ => hex.exchangeMatrix_apply hT i ⟨j, hj'⟩⟩

/-- Flip = mutation for the whole skew-adjacency matrix, of which the exchange matrix holds the
columns at the edges that are not boundary edges. -/
theorem skewAdjacency_of_isDiagonalExchange (hex : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂)
    (hT : ∀ p : T.Vertex, T.IsBoundaryVertex p) :
    T'.skewAdjacency = Cluster.matrixMutation id T.skewAdjacency (T.side f₁ k₁) :=
  hex.skewAdjacency_eq hT

end

/-- The diagonal of the unit square cut by a diagonal is not a boundary edge, before and after
the exchange of the diagonal. -/
theorem square_not_isBoundaryEdge_zero :
    ¬ square.IsBoundaryEdge 0 ∧ ¬ squareFlip.IsBoundaryEdge 0 := by
  have h : ¬ square.IsBoundaryEdge 0 := fun h =>
    (VertexSanity.square_isBoundaryEdge_iff 0).1 h rfl
  exact ⟨h, fun h' => h
    ((IdealTriangulationMovesSanity.isDiagonalExchange_square.1.isBoundaryEdge_iff 0).1 h')⟩

/-- The flip test applies to the unit square: the square cut by the diagonal from `(1, 0)` to
`(0, 1)` is obtained by a diagonal exchange from the square cut by the other diagonal, whose four
ideal vertices lie on the boundary.  So the column of the new diagonal is the mutation at the
diagonal of the column of the old diagonal, its negative. -/
theorem squareFlip_exchangeMatrix (i : Fin 5) :
    squareFlip.exchangeMatrix i ⟨0, square_not_isBoundaryEdge_zero.2⟩ =
        Cluster.matrixMutation Subtype.val square.exchangeMatrix
          ⟨0, square_not_isBoundaryEdge_zero.1⟩ i ⟨0, square_not_isBoundaryEdge_zero.1⟩ ∧
      squareFlip.exchangeMatrix i ⟨0, square_not_isBoundaryEdge_zero.2⟩ =
        -square.exchangeMatrix i ⟨0, square_not_isBoundaryEdge_zero.1⟩ := by
  have h := (exchangeMatrix_of_isDiagonalExchange
    IdealTriangulationMovesSanity.isDiagonalExchange_square.1
    VertexSanity.square_isBoundaryVertex).2.2 i 0 square_not_isBoundaryEdge_zero.2
    square_not_isBoundaryEdge_zero.1 square_not_isBoundaryEdge_zero.1
  exact ⟨h, h.trans (if_pos (Or.inr rfl))⟩

/-- The labelling of the pentagon after the diagonal exchange at the diagonal `5`: in the square
with the sides `0, 1, 2, 6` the diagonal `5` now joins the two other corners. -/
def flipPentSide : Fin 3 → Fin 3 → Fin 7 := ![![1, 2, 5], ![5, 6, 0], ![6, 3, 4]]

/-- The labelling `flipPentSide` is the diagonal exchange of the labelling of the pentagon in
the square formed by the faces `0` and `1`, glued along the diagonal `5`. -/
theorem flipSide_pentSide : flipSide pentSide 0 2 1 0 = flipPentSide := by decide

/-- The pentagon cut by the diagonals `5` and `6` after the exchange of the diagonal `5`. -/
def flipPent : IdealTriangulation (IdealRealization flipPentSide) (Fin 3) (Fin 7) :=
  ofSide flipPentSide (by decide) (by unfold SideLeTwo; decide)

/-- The two diagonals of the flipped pentagon are not boundary edges. -/
theorem flipPent_not_isBoundaryEdge :
    ¬ flipPent.IsBoundaryEdge 5 ∧ ¬ flipPent.IsBoundaryEdge 6 := by
  have key : (¬ ∃! p : Fin 3 × Fin 3, flipPentSide p.1 p.2 = 5) ∧
      ¬ ∃! p : Fin 3 × Fin 3, flipPentSide p.1 p.2 = 6 := by
    unfold ExistsUnique
    decide
  exact key

/-- The two columns of the exchange matrix of the flipped pentagon.  The column of the exchanged
diagonal `5` is the negative of its column before the exchange.  In the column of the diagonal
`6` the entry in the row of `5` changes sign, the entry in the row of the side `0` changes from
`0` to `-1` and the entry in the row of the side `2` from `1` to `0`: these are the rows whose
entry in the column of `5` was negative, the entry of `5` in the column of `6` being `-1`. -/
theorem flipPent_exchangeMatrix_columns :
    (fun i => flipPent.exchangeMatrix i ⟨5, flipPent_not_isBoundaryEdge.1⟩) =
        ![1, -1, 1, 0, 0, 0, -1] ∧
      (fun i => flipPent.exchangeMatrix i ⟨6, flipPent_not_isBoundaryEdge.2⟩) =
        ![-1, 0, 0, -1, 1, 1, 0] := by
  have key : (fun i => flipPent.skewAdjacency i 5) = ![1, -1, 1, 0, 0, 0, -1] ∧
      (fun i => flipPent.skewAdjacency i 6) = ![-1, 0, 0, -1, 1, 1, 0] := by decide
  exact key

/-- Flip = mutation in the pentagon, computed on both sides: every entry of the exchange matrix
of the flipped pentagon is the entry of the mutation at the diagonal `5` of the exchange matrix
of the pentagon. -/
theorem flipPent_exchangeMatrix_eq_matrixMutation (i : Fin 7)
    (j : {e : Fin 7 // ¬ pent.IsBoundaryEdge e}) (hj : ¬ flipPent.IsBoundaryEdge j) :
    flipPent.exchangeMatrix i ⟨j, hj⟩ =
      Cluster.matrixMutation Subtype.val pent.exchangeMatrix ⟨5, pent_not_isBoundaryEdge.1⟩
        i j := by
  have key : flipPent.skewAdjacency =
      Cluster.matrixMutation id pent.skewAdjacency 5 := by
    decide
  change flipPent.skewAdjacency i j = _
  rw [key]
  simp only [exchangeMatrix, Matrix.submatrix_apply, id, Cluster.matrixMutation, Matrix.of_apply,
    Subtype.ext_iff]

/-! ### Sinks and sources (Muller, Lemma 9.6) -/

section Sink

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [DecidableEq E]
  (T : IdealTriangulation S F E)

omit [Fintype F] [DecidableEq E] in
/-- Let the edge `y` be the side `k` of the face `f` and the side `m` of the face `g`, and let
the sides that follow it in these two faces be boundary edges.  Then no corner leads from `y` to
an edge that is not a boundary edge. -/
theorem not_side_eq_and_of_sink {f g : F} {k m : Fin 3} (hne : (f, k) ≠ (g, m)) {y : E}
    (hf : T.side f k = y) (hg : T.side g m = y) (hf' : T.IsBoundaryEdge (T.side f (k + 1)))
    (hg' : T.IsBoundaryEdge (T.side g (m + 1))) {l : E} (hl : ¬ T.IsBoundaryEdge l) (f' : F)
    (k' : Fin 3) : ¬ (T.side f' k' = y ∧ T.side f' (k' + 1) = l) := by
  rintro ⟨h3, h4⟩
  rcases T.side_le_two (f', k') (f, k) (g, m) (h3.trans hf.symm) (hf.trans hg.symm)
    with h5 | h5 | h5
  · cases h5
    exact hl (h4 ▸ hf')
  · exact hne h5
  · cases h5
    exact hl (h4 ▸ hg')

/-- Muller's Lemma 9.6.  In a triangulation, let the non-boundary
edge `y` be the side `k` of the face `f` and the side `m` of the face `g`, and let the sides that
follow it in these two faces be boundary edges.  Then `y` is a sink: the entries of its column
of the exchange matrix at the non-boundary edges are non-negative. -/
theorem exchangeMatrix_nonneg_of_sink {f g : F} {k m : Fin 3}
    (hne : (f, k) ≠ (g, m))
    (y : {e : E // ¬ T.IsBoundaryEdge e}) (hf : T.side f k = y) (hg : T.side g m = y)
    (hf' : T.IsBoundaryEdge (T.side f (k + 1))) (hg' : T.IsBoundaryEdge (T.side g (m + 1)))
    (l : {e : E // ¬ T.IsBoundaryEdge e}) : 0 ≤ T.exchangeMatrix (l : E) y := by
  rw [exchangeMatrix_eq_sum T]
  refine Finset.sum_nonneg fun f' _ => Finset.sum_nonneg fun k' _ => ?_
  rw [if_neg (not_side_eq_and_of_sink T hne hf hg hf' hg' l.2 f' k'), sub_zero]
  split_ifs <;> simp

/-- Muller's Lemma 9.6, the positive entry.  In the position of `exchangeMatrix_nonneg_of_sink`,
the entry of the column of `y` at the third side `x` of the face `f` is positive when `x` is not
a boundary edge: `B_{xy} > 0`. -/
theorem exchangeMatrix_pos_of_sink {f g : F} {k m : Fin 3}
    (hne : (f, k) ≠ (g, m))
    (y : {e : E // ¬ T.IsBoundaryEdge e}) (hf : T.side f k = y) (hg : T.side g m = y)
    (hf' : T.IsBoundaryEdge (T.side f (k + 1))) (hg' : T.IsBoundaryEdge (T.side g (m + 1)))
    (hx : ¬ T.IsBoundaryEdge (T.side f (k + 2))) :
    0 < T.exchangeMatrix (T.side f (k + 2)) y := by
  rw [exchangeMatrix_eq_sum T]
  have h0 : ∀ (f' : F) (k' : Fin 3),
      0 ≤ ((if T.side f' k' = T.side f (k + 2) ∧ T.side f' (k' + 1) = (y : E) then (1 : ℤ)
        else 0) -
        (if T.side f' k' = (y : E) ∧ T.side f' (k' + 1) = T.side f (k + 2) then 1 else 0)) := by
    intro f' k'
    rw [if_neg (not_side_eq_and_of_sink T hne hf hg hf' hg' hx f' k'), sub_zero]
    split_ifs <;> simp
  have h3 : k + 2 + 1 = k := by
    fin_cases k <;> rfl
  have h1 : ((if T.side f (k + 2) = T.side f (k + 2) ∧ T.side f (k + 2 + 1) = (y : E)
      then (1 : ℤ) else 0) -
      (if T.side f (k + 2) = (y : E) ∧ T.side f (k + 2 + 1) = T.side f (k + 2) then 1 else 0)) =
      1 := by
    rw [if_neg (not_side_eq_and_of_sink T hne hf hg hf' hg' hx f (k + 2)), h3,
      if_pos ⟨rfl, hf⟩, sub_zero]
  have key : ∀ t : F → Fin 3 → ℤ, (∀ f' k', 0 ≤ t f' k') → t f (k + 2) = 1 →
      0 < ∑ f', ∑ k', t f' k' := by
    intro t ht h
    have h4 := Finset.single_le_sum (f := fun k' : Fin 3 => t f k') (fun k' _ => ht f k')
      (Finset.mem_univ (k + 2))
    have h5 := Finset.single_le_sum (f := fun f' : F => ∑ k' : Fin 3, t f' k')
      (fun f' _ => Finset.sum_nonneg fun k' _ => ht f' k') (Finset.mem_univ f)
    linarith
  exact key (fun f' k' =>
    ((if T.side f' k' = T.side f (k + 2) ∧ T.side f' (k' + 1) = (y : E) then (1 : ℤ) else 0) -
      (if T.side f' k' = (y : E) ∧ T.side f' (k' + 1) = T.side f (k + 2) then 1 else 0))) h0 h1

omit [Fintype F] [DecidableEq E] in
/-- Let the edge `y` be the side `k` of the face `f` and the side `m` of the face `g`, and let
the sides that come before it in these two faces be boundary edges.  Then no corner leads to `y`
from an edge that is not a boundary edge. -/
theorem not_side_eq_and_of_source {f g : F} {k m : Fin 3} (hne : (f, k) ≠ (g, m)) {y : E}
    (hf : T.side f k = y) (hg : T.side g m = y) (hf' : T.IsBoundaryEdge (T.side f (k + 2)))
    (hg' : T.IsBoundaryEdge (T.side g (m + 2))) {l : E} (hl : ¬ T.IsBoundaryEdge l) (f' : F)
    (k' : Fin 3) : ¬ (T.side f' k' = l ∧ T.side f' (k' + 1) = y) := by
  rintro ⟨h3, h4⟩
  have h6 : ∀ a : Fin 3, a + 1 + 2 = a := by decide
  rcases T.side_le_two (f', k' + 1) (f, k) (g, m) (h4.trans hf.symm) (hf.trans hg.symm)
    with h5 | h5 | h5
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h5
    rw [h6] at hf'
    exact hl (h3 ▸ hf')
  · exact hne h5
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h5
    rw [h6] at hg'
    exact hl (h3 ▸ hg')

/-- The mirror image of Muller's Lemma 9.6.  In a triangulation,
let the non-boundary edge `y` be the side `k` of the face `f` and the side `m` of the face `g`,
and let the sides that come before it in these two faces be boundary edges.  Then `y` is a
source: the entries of its column of the exchange matrix at the non-boundary edges are
non-positive. -/
theorem exchangeMatrix_nonpos_of_source {f g : F} {k m : Fin 3}
    (hne : (f, k) ≠ (g, m))
    (y : {e : E // ¬ T.IsBoundaryEdge e}) (hf : T.side f k = y) (hg : T.side g m = y)
    (hf' : T.IsBoundaryEdge (T.side f (k + 2))) (hg' : T.IsBoundaryEdge (T.side g (m + 2)))
    (l : {e : E // ¬ T.IsBoundaryEdge e}) : T.exchangeMatrix (l : E) y ≤ 0 := by
  rw [exchangeMatrix_eq_sum T]
  refine Finset.sum_nonpos fun f' _ => Finset.sum_nonpos fun k' _ => ?_
  rw [if_neg (not_side_eq_and_of_source T hne hf hg hf' hg' l.2 f' k'), zero_sub]
  split_ifs <;> simp

/-- The mirror image of Muller's Lemma 9.6, the negative entry.  In the position of
`exchangeMatrix_nonpos_of_source`, the entry of the column of `y` at the third side `x` of the
face `f` is negative when `x` is not a boundary edge. -/
theorem exchangeMatrix_neg_of_source {f g : F} {k m : Fin 3}
    (hne : (f, k) ≠ (g, m))
    (y : {e : E // ¬ T.IsBoundaryEdge e}) (hf : T.side f k = y) (hg : T.side g m = y)
    (hf' : T.IsBoundaryEdge (T.side f (k + 2))) (hg' : T.IsBoundaryEdge (T.side g (m + 2)))
    (hx : ¬ T.IsBoundaryEdge (T.side f (k + 1))) :
    T.exchangeMatrix (T.side f (k + 1)) y < 0 := by
  rw [exchangeMatrix_eq_sum T]
  have h0 : ∀ (f' : F) (k' : Fin 3),
      ((if T.side f' k' = T.side f (k + 1) ∧ T.side f' (k' + 1) = (y : E) then (1 : ℤ)
        else 0) -
        (if T.side f' k' = (y : E) ∧ T.side f' (k' + 1) = T.side f (k + 1) then 1 else 0)) ≤
        0 := by
    intro f' k'
    rw [if_neg (not_side_eq_and_of_source T hne hf hg hf' hg' hx f' k'), zero_sub]
    split_ifs <;> simp
  have h1 : ((if T.side f k = T.side f (k + 1) ∧ T.side f (k + 1) = (y : E) then (1 : ℤ)
      else 0) -
      (if T.side f k = (y : E) ∧ T.side f (k + 1) = T.side f (k + 1) then 1 else 0)) = -1 := by
    rw [if_neg (not_side_eq_and_of_source T hne hf hg hf' hg' hx f k), if_pos ⟨hf, rfl⟩,
      zero_sub]
  have key : ∀ t : F → Fin 3 → ℤ, (∀ f' k', t f' k' ≤ 0) → t f k = -1 →
      ∑ f', ∑ k', t f' k' < 0 := by
    intro t ht h
    have h4 := Finset.single_le_sum (f := fun k' : Fin 3 => -t f k')
      (fun k' _ => neg_nonneg.2 (ht f k')) (Finset.mem_univ k)
    have h5 := Finset.single_le_sum (f := fun f' : F => -∑ k' : Fin 3, t f' k')
      (fun f' _ => neg_nonneg.2 (Finset.sum_nonpos fun k' _ => ht f' k'))
      (Finset.mem_univ f)
    simp only [Finset.sum_neg_distrib] at h4 h5
    linarith
  exact key (fun f' k' =>
    ((if T.side f' k' = T.side f (k + 1) ∧ T.side f' (k' + 1) = (y : E) then (1 : ℤ) else 0) -
      (if T.side f' k' = (y : E) ∧ T.side f' (k' + 1) = T.side f (k + 1) then 1 else 0))) h0 h1

end Sink

/-! ### Cutting along an edge (Muller, Proposition 9.3) -/

section Cut

variable {S : Type*} [TopologicalSpace S] {F E : Type*}
  (T : IdealTriangulation S F E) {e₁ e₂ : E} (hne : e₁ ≠ e₂) (h₁ : T.IsBoundaryEdge e₁)
  (h₂ : T.IsBoundaryEdge e₂)

/-- An edge of the glued triangulation other than the new edge is the image of itself only. -/
theorem glueEdge_eq_mk_iff {b c : E} (hc₁ : c ≠ e₁) (hc₂ : c ≠ e₂) :
    glueEdge hne b = ⟨c, hc₂⟩ ↔ b = c := by
  by_cases hb : b = e₂
  · rw [hb, glueEdge_right, Subtype.mk.injEq]
    exact ⟨fun h => absurd h.symm hc₁, fun h => absurd h.symm hc₂⟩
  · rw [glueEdge_of_ne hne hb, Subtype.mk.injEq]

/-- Cutting along an edge, the boundary edges.  Let `T` be a triangulation with two boundary
edges `e₁`, `e₂`, and glue them: in the triangulation `T.glued` they become one edge `x`, and
`T` is `T.glued` cut along `x`.  The boundary edges of `T.glued` are the boundary edges of `T`
other than the two glued ones: the non-boundary edges of the cut surface are those of the surface
other than `x`. -/
theorem glued_isBoundaryEdge_iff (a : {a : E // a ≠ e₂}) :
    (T.glued hne h₁ h₂).IsBoundaryEdge a ↔ T.IsBoundaryEdge a ∧ (a : E) ≠ e₁ := by
  obtain ⟨a, ha₂⟩ := a
  change (∃! p : F × Fin 3, glueEdge hne (T.side p.1 p.2) = ⟨a, ha₂⟩) ↔ _
  constructor
  · rintro ⟨p, hp, huniq⟩
    have ha₁ : a ≠ e₁ := by
      rintro rfl
      obtain ⟨p₁, hp₁, -⟩ := h₁
      obtain ⟨p₂, hp₂, -⟩ := h₂
      have e1 : p₁ = p := huniq p₁ (by
        change glueEdge hne (T.side p₁.1 p₁.2) = _
        rw [hp₁, glueEdge_of_ne hne ha₂])
      have e2 : p₂ = p := huniq p₂ (by
        change glueEdge hne (T.side p₂.1 p₂.2) = _
        rw [hp₂, glueEdge_right])
      exact hne (hp₁.symm.trans ((congrArg (fun p : F × Fin 3 => T.side p.1 p.2)
        (e1.trans e2.symm)).trans hp₂))
    refine ⟨⟨p, (glueEdge_eq_mk_iff hne ha₁ ha₂).1 hp, fun q hq => huniq q ?_⟩, ha₁⟩
    exact (glueEdge_eq_mk_iff hne ha₁ ha₂).2 hq
  · rintro ⟨⟨p, hp, huniq⟩, ha₁⟩
    exact ⟨p, (glueEdge_eq_mk_iff hne ha₁ ha₂).2 hp, fun q hq =>
      huniq q ((glueEdge_eq_mk_iff hne ha₁ ha₂).1 hq)⟩

/-- Cutting along an edge: the edge `x` along which `T.glued` is cut to give `T` is not a
boundary edge of `T.glued`. -/
theorem glued_not_isBoundaryEdge : ¬ (T.glued hne h₁ h₂).IsBoundaryEdge ⟨e₁, hne⟩ := fun h =>
  ((glued_isBoundaryEdge_iff T hne h₁ h₂ _).1 h).2 rfl

/-- Gluing two boundary edges that are not sides of one face creates no self-folded triangle:
if the three sides of every face of `T` lie on three different edges, so do those of the faces of
`T.glued`. -/
theorem glued_side_injective (hT : ∀ f, Function.Injective (T.side f))
    (h12 : ∀ f k m, T.side f k = e₁ → T.side f m ≠ e₂) (f : F) :
    Function.Injective ((T.glued hne h₁ h₂).side f) := by
  intro a b hab
  rw [glued_side, glued_side] at hab
  rcases (glueEdge_eq_iff hne _ _).1 hab with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hT f h
  · exact absurd hb (h12 f a b ha)
  · exact absurd ha (h12 f b a hb)

variable [Fintype F] [DecidableEq E]

/-- Muller's Proposition 9.3, cutting is deleting.  Let `T` be a triangulation with two boundary
edges `e₁`, `e₂`, so that `T` is the triangulation `T.glued` cut along the edge `x` into which
they are glued.  Then the exchange matrix of the cut triangulation `T` is the exchange matrix of `T.glued`
without the row and the column of `x`: the entries at an edge `i` other than `e₁`, `e₂` and at a
non-boundary edge `j` of `T` are equal. -/
theorem glued_exchangeMatrix (i : E) (hi₁ : i ≠ e₁)
    (hi₂ : i ≠ e₂) (j : {e : E // ¬ T.IsBoundaryEdge e}) :
    (T.glued hne h₁ h₂).exchangeMatrix ⟨i, hi₂⟩
        ⟨⟨j, fun h => j.2 (h ▸ h₂)⟩,
          fun h => j.2 ((glued_isBoundaryEdge_iff T hne h₁ h₂ _).1 h).1⟩ =
      T.exchangeMatrix i j := by
  have hj₁ : (j : E) ≠ e₁ := fun h => j.2 (h ▸ h₁)
  have hj₂ : (j : E) ≠ e₂ := fun h => j.2 (h ▸ h₂)
  rw [exchangeMatrix_eq_sum _, exchangeMatrix_eq_sum T]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [glued_side, glueEdge_eq_mk_iff hne hi₁ hi₂, glueEdge_eq_mk_iff hne hj₁ hj₂]

/-- The glued edge is the image of the two edges that are glued. -/
theorem glueEdge_eq_left_iff {b : E} : glueEdge hne b = ⟨e₁, hne⟩ ↔ b = e₁ ∨ b = e₂ := by
  by_cases hb : b = e₂
  · rw [hb, glueEdge_right]
    exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
  · rw [glueEdge_of_ne hne hb, Subtype.mk.injEq]
    exact ⟨Or.inl, fun h => h.resolve_right hb⟩

/-- Cutting along an edge, the row of the edge: the row of the edge `x` along which `T.glued` is
cut is the sum of the rows of its two copies `e₁`, `e₂` in the cut triangulation `T`. -/
theorem glued_exchangeMatrix_left
    (j : {e : E // ¬ T.IsBoundaryEdge e}) :
    (T.glued hne h₁ h₂).exchangeMatrix ⟨e₁, hne⟩
        ⟨⟨j, fun h => j.2 (h ▸ h₂)⟩,
          fun h => j.2 ((glued_isBoundaryEdge_iff T hne h₁ h₂ _).1 h).1⟩ =
      T.exchangeMatrix e₁ j + T.exchangeMatrix e₂ j := by
  have hj₁ : (j : E) ≠ e₁ := fun h => j.2 (h ▸ h₁)
  have hj₂ : (j : E) ≠ e₂ := fun h => j.2 (h ▸ h₂)
  rw [exchangeMatrix_eq_sum _, exchangeMatrix_eq_sum T, exchangeMatrix_eq_sum T, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [glued_side, glueEdge_eq_left_iff hne, glueEdge_eq_mk_iff hne hj₁ hj₂]
  by_cases a₁ : T.side f k = e₁ <;> by_cases a₂ : T.side f k = e₂ <;>
    by_cases b₁ : T.side f (k + 1) = e₁ <;> by_cases b₂ : T.side f (k + 1) = e₂ <;>
    by_cases c₁ : T.side f k = (j : E) <;> by_cases c₂ : T.side f (k + 1) = (j : E) <;>
    simp_all

end Cut

/-! ### Sinks and sources in the pentagon -/

/-- Muller's Lemma 9.6 in the pentagon.  The diagonal `5` is the side `0` of the middle triangle
and the side `2` of the first one; the sides that follow it there are the sides `2` and `0` of
the pentagon.  So the diagonal `5` is a sink, and the entry of its column at the other diagonal,
the third side of the middle triangle, is positive: it is the value `1` of
`pent_exchangeMatrix`. -/
theorem pent_exchangeMatrix_pos : 0 < pent.exchangeMatrix 6 ⟨5, pent_not_isBoundaryEdge.1⟩ :=
  exchangeMatrix_pos_of_sink pent (f := 1) (g := 0) (k := 0) (m := 2) (by decide)
    ⟨5, pent_not_isBoundaryEdge.1⟩ rfl rfl
    (show pent.IsBoundaryEdge 2 from (pent_isBoundaryEdge_iff 2).2 (by decide))
    (show pent.IsBoundaryEdge 0 from (pent_isBoundaryEdge_iff 0).2 (by decide))
    pent_not_isBoundaryEdge.2

/-- The mirror image of Muller's Lemma 9.6 in the pentagon.  The diagonal `6` is the side `2` of
the middle triangle and the side `0` of the last one; the sides that come before it there are
the sides `2` and `4` of the pentagon.  So the diagonal `6` is a source, and the entry of its
column at the other diagonal is negative: it is the value `-1` of `pent_exchangeMatrix`. -/
theorem pent_exchangeMatrix_neg : pent.exchangeMatrix 5 ⟨6, pent_not_isBoundaryEdge.2⟩ < 0 :=
  exchangeMatrix_neg_of_source pent (f := 1) (g := 2) (k := 2) (m := 0) (by decide)
    ⟨6, pent_not_isBoundaryEdge.2⟩ rfl rfl
    (show pent.IsBoundaryEdge 2 from (pent_isBoundaryEdge_iff 2).2 (by decide))
    (show pent.IsBoundaryEdge 4 from (pent_isBoundaryEdge_iff 4).2 (by decide))
    pent_not_isBoundaryEdge.1

/-! ### Cutting the annulus into the square -/

/-- The sides `1` and `3` of the square, two opposite sides, are boundary edges. -/
theorem quad_isBoundaryEdge_one_three : quad.IsBoundaryEdge 1 ∧ quad.IsBoundaryEdge 3 :=
  ⟨(quad_isBoundaryEdge_iff 1).2 (by decide), (quad_isBoundaryEdge_iff 3).2 (by decide)⟩

/-- Muller's Proposition 9.3 for the annulus.  Gluing the opposite sides `1` and `3` of the
square gives an annulus with one marked point on each boundary circle, and the square is this
annulus cut along the arc `1`.  The diagonal `0` of the square is still a column of the exchange
matrix of the annulus; its entry at the side `2` is the entry `1` of the square, and its entry at
the arc `1` is the sum `-2` of the entries of the square at the sides `1` and `3`: the two arrows
of the Kronecker quiver, as in `ann_exchangeMatrix`. -/
theorem quad_glued_exchangeMatrix :
    ∃ h0 : ¬ (quad.glued (e₁ := 1) (e₂ := 3) (by decide) quad_isBoundaryEdge_one_three.1
        quad_isBoundaryEdge_one_three.2).IsBoundaryEdge ⟨0, by decide⟩,
      (quad.glued (e₁ := 1) (e₂ := 3) (by decide) quad_isBoundaryEdge_one_three.1
        quad_isBoundaryEdge_one_three.2).exchangeMatrix ⟨2, by decide⟩ ⟨⟨0, by decide⟩, h0⟩ = 1 ∧
      (quad.glued (e₁ := 1) (e₂ := 3) (by decide) quad_isBoundaryEdge_one_three.1
        quad_isBoundaryEdge_one_three.2).exchangeMatrix ⟨1, by decide⟩ ⟨⟨0, by decide⟩, h0⟩ =
        -2 := by
  have hq := congrFun quad_exchangeMatrix_zero
  refine ⟨fun h => quad_not_isBoundaryEdge_zero
    ((glued_isBoundaryEdge_iff quad _ _ _ _).1 h).1, ?_, ?_⟩
  · exact (glued_exchangeMatrix quad (by decide) quad_isBoundaryEdge_one_three.1
      quad_isBoundaryEdge_one_three.2 2 (by decide) (by decide)
      ⟨0, quad_not_isBoundaryEdge_zero⟩).trans (hq 2)
  · refine (glued_exchangeMatrix_left quad (by decide) quad_isBoundaryEdge_one_three.1
      quad_isBoundaryEdge_one_three.2
      ⟨0, quad_not_isBoundaryEdge_zero⟩).trans ?_
    rw [hq 1, hq 3]
    rfl

/-! ### The orientation matrix -/

section

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F]
  (T : IdealTriangulation S F E)

/-- The orientation matrix of an ideal triangulation is the signed count of pairs of corners of
the labelling of the sides of its faces. -/
theorem orientationMatrix_eq : T.orientationMatrix = Surface.orientationMatrix T.side :=
  rfl

/-- The orientation matrix is skew-symmetric. -/
theorem orientationMatrix_skew (i j : E) :
    T.orientationMatrix i j = -T.orientationMatrix j i := by
  classical
  simp only [IdealTriangulation.orientationMatrix, Surface.orientationMatrix, Matrix.of_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  split_ifs <;> simp

/-- The diagonal entries of the orientation matrix vanish. -/
theorem orientationMatrix_self (i : E) : T.orientationMatrix i i = 0 := by
  have h := orientationMatrix_skew T i i
  omega

/-- A rule to compute the orientation matrix.  Suppose every corner has a label `v`, its vertex,
and a rank `rk`, its place in the chain of the corners at that vertex, counted counterclockwise
from the boundary: the next corner counterclockwise has the same label and the next rank, every
corner of nonzero rank is the next one of some corner, and a corner is determined by its label
and its rank.  Then the entry at `i`, `j` is the sum, over the pairs of corners `c`, `c'` at one
vertex with `c` not after `c'`, of the signed count of `i`, `j` as the side that starts at `c`
and the side that ends at `c'`. -/
theorem orientationMatrix_eq_of_rank [DecidableEq E] {β : Type*} [DecidableEq β]
    (v : F × Fin 3 → β) (rk : F × Fin 3 → ℕ)
    (h1 : ∀ a b, CornerGlued T.side b a → v a = v b ∧ rk b = rk a + 1)
    (h2 : ∀ b, rk b ≠ 0 → ∃ a, CornerGlued T.side b a)
    (h3 : ∀ a b, v a = v b → rk a = rk b → a = b) :
    T.orientationMatrix = Matrix.of fun i j => ∑ c : F × Fin 3, ∑ c' : F × Fin 3,
      if v c = v c' ∧ rk c ≤ rk c' then
        ((if T.side c.1 c.2 = i ∧ T.side c'.1 (c'.2 + 2) = j then 1 else 0) -
          (if T.side c.1 c.2 = j ∧ T.side c'.1 (c'.2 + 2) = i then 1 else 0))
      else 0 := by
  classical
  ext i j
  simp only [IdealTriangulation.orientationMatrix, Surface.orientationMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  have key :=
    reflTransGen_iff_of_rank (r := fun p q => CornerGlued T.side q p) v rk h1 h2 h3 c c'
  by_cases h : v c = v c' ∧ rk c ≤ rk c'
  · rw [if_pos (key.2 h), if_pos h]
    congr
  · rw [if_neg (fun h' => h (key.1 h')), if_neg h]

/-- Compatibility, Muller's Proposition 7.8: for every ideal triangulation all of whose ideal
vertices lie on the boundary, the product of the orientation matrix with the exchange matrix is
four times the inclusion of the edges that are not boundary edges. -/
theorem orientationMatrix_mul_exchangeMatrix [Fintype E] [DecidableEq E]
    (hT : ∀ p : T.Vertex, T.IsBoundaryVertex p) :
    T.orientationMatrix * T.exchangeMatrix =
      Matrix.diagonal (fun _ : E => (4 : ℤ)) * Matrix.of fun (i : E)
        (j : {e : E // ¬ T.IsBoundaryEdge e}) => if i = (j : E) then (1 : ℤ) else 0 :=
  T.orientationMatrix_mul_exchangeMatrix hT

/-- The default at the vertices in the interior, in general: in a triangulation without boundary
edges every vertex is a puncture, the corners at each vertex form a cycle, and the orientation
matrix vanishes. -/
theorem orientationMatrix_eq_zero_of_forall_not_isBoundaryEdge
    (h : ∀ e, ¬ T.IsBoundaryEdge e) : T.orientationMatrix = 0 := by
  classical
  -- every side is glued to exactly one other side
  have hX : ∀ d : F × Fin 3, ∃ d' : F × Fin 3, d' ≠ d ∧ T.side d'.1 d'.2 = T.side d.1 d.2 := by
    intro d
    by_contra hne
    exact h (T.side d.1 d.2) ⟨d, rfl, fun q hq => by_contra fun hqd => hne ⟨q, hqd, hq⟩⟩
  choose tw htw_ne htw_side using hX
  have htw_unique : ∀ d d' : F × Fin 3, d' ≠ d → T.side d'.1 d'.2 = T.side d.1 d.2 →
      d' = tw d := by
    intro d d' hne hs
    rcases T.side_le_two d' (tw d) d (hs.trans (htw_side d).symm) (htw_side d) with h1 | h1 | h1
    · exact h1
    · exact absurd h1 (htw_ne d)
    · exact absurd h1 hne
  have htw_tw : ∀ d, tw (tw d) = d := fun d =>
    (htw_unique (tw d) d (htw_ne d).symm (htw_side d).symm).symm
  -- the next corner counterclockwise
  let σ : F × Fin 3 → F × Fin 3 := fun c => tw (c.1, c.2 + 2)
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    have h1 : ((a.1, a.2 + 2) : F × Fin 3) = (b.1, b.2 + 2) := by
      rw [← htw_tw (a.1, a.2 + 2), ← htw_tw (b.1, b.2 + 2)]
      exact congrArg tw hab
    exact Prod.ext (Prod.mk.inj h1).1 (add_right_cancel (Prod.mk.inj h1).2)
  let e : Equiv.Perm (F × Fin 3) :=
    Equiv.ofBijective σ ⟨hσ_inj, Finite.surjective_of_injective hσ_inj⟩
  have hR : ∀ c c' : F × Fin 3, CornerGlued T.side c' c ↔ c' = e c := by
    intro c c'
    constructor
    · rintro ⟨hne, hs⟩
      exact htw_unique (c.1, c.2 + 2) c' hne hs
    · rintro rfl
      exact ⟨htw_ne _, htw_side _⟩
  have hside : ∀ c : F × Fin 3, T.side (e c).1 (e c).2 = T.side c.1 (c.2 + 2) := fun c =>
    htw_side (c.1, c.2 + 2)
  -- the corners reached from a corner are those of its cycle
  have hQ : ∀ c c' : F × Fin 3,
      Relation.ReflTransGen (fun p q => CornerGlued T.side q p) c c' ↔ ∃ n : ℕ, (e ^ n) c = c' := by
    intro c c'
    constructor
    · intro hc
      induction hc with
      | refl => exact ⟨0, rfl⟩
      | tail _ hbc ih =>
        obtain ⟨n, rfl⟩ := ih
        exact ⟨n + 1, by rw [(hR _ _).1 hbc, pow_succ', Equiv.Perm.mul_apply]⟩
    · rintro ⟨n, rfl⟩
      induction n with
      | zero => exact Relation.ReflTransGen.refl
      | succ n ih =>
        refine ih.tail ((hR _ _).2 ?_)
        rw [pow_succ', Equiv.Perm.mul_apply]
  have hsymm : ∀ c c' : F × Fin 3, (∃ n : ℕ, (e ^ n) c = c') → ∃ n : ℕ, (e ^ n) c' = c := by
    rintro c c' ⟨n, rfl⟩
    refine ⟨n * (orderOf e - 1), ?_⟩
    have h1 : e ^ (n * (orderOf e - 1)) * e ^ n = 1 := by
      rw [← pow_add, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (orderOf_pos e),
        mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
    rw [← Equiv.Perm.mul_apply, h1, Equiv.Perm.one_apply]
  have hstep : ∀ c c' : F × Fin 3, (∃ n : ℕ, (e ^ n) c = c') ↔ ∃ n : ℕ, (e ^ n) c = e c' := by
    intro c c'
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
    · intro h1
      obtain ⟨m, hm⟩ := hsymm _ _ h1
      exact hsymm _ _ ⟨m + 1, by rw [pow_succ, Equiv.Perm.mul_apply, hm]⟩
  ext i j
  rw [Matrix.zero_apply]
  change Surface.orientationMatrix T.side i j = 0
  simp only [Surface.orientationMatrix, Matrix.of_apply]
  let G : F × Fin 3 → F × Fin 3 → ℤ := fun c d =>
    if ∃ n : ℕ, (e ^ n) c = d then
      ((if T.side c.1 c.2 = i ∧ T.side d.1 d.2 = j then 1 else 0) -
        (if T.side c.1 c.2 = j ∧ T.side d.1 d.2 = i then 1 else 0))
    else 0
  have h1 : ∀ c c' : F × Fin 3,
      (if Relation.ReflTransGen (fun p q => CornerGlued T.side q p) c c' then
        ((if T.side c.1 c.2 = i ∧ T.side c'.1 (c'.2 + 2) = j then (1 : ℤ) else 0) -
          (if T.side c.1 c.2 = j ∧ T.side c'.1 (c'.2 + 2) = i then 1 else 0))
      else 0) = G c (e c') := by
    intro c c'
    simp only [G, hQ, ← hstep, hside]
  have h2 : ∀ c d : F × Fin 3, G c d = -G d c := by
    intro c d
    simp only [G]
    by_cases hcd : ∃ n : ℕ, (e ^ n) c = d
    · rw [if_pos hcd, if_pos (hsymm _ _ hcd)]
      simp only [and_comm, neg_sub]
    · rw [if_neg hcd, if_neg (fun hdc => hcd (hsymm _ _ hdc)), neg_zero]
  have h3 : ∑ c : F × Fin 3, ∑ d : F × Fin 3, G c d = 0 := by
    have h4 : ∑ c : F × Fin 3, ∑ d : F × Fin 3, G c d =
        -∑ c : F × Fin 3, ∑ d : F × Fin 3, G c d := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun d _ => h2 d c
    omega
  refine Eq.trans ?_ h3
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Equiv.sum_comp e (G c)]
  exact Finset.sum_congr rfl fun c' _ => h1 c c'

end

/-- The labelling of the single triangle: the side `k` lies on the edge `k`. -/
def triSide : Unit → Fin 3 → Fin 3 := fun _ k => k

/-- The single triangle, triangulated by itself. -/
def tri : IdealTriangulation (IdealRealization triSide) Unit (Fin 3) :=
  ofSide triSide (by decide) (by unfold SideLeTwo; decide)

/-- The orientation matrix of the single triangle: at the vertex `0` the side `0` starts and the
side `2` ends, and the end of the side `0` is clockwise of the end of the side `2`, so the entry
at `0, 2` is `1`. -/
theorem tri_orientationMatrix : tri.orientationMatrix = !![0, -1, 1; 1, 0, -1; -1, 1, 0] := by
  rw [orientationMatrix_eq_of_rank tri (fun c => c.2) (fun _ => 0)
    (by unfold CornerGlued; decide) (fun b hb => absurd rfl hb) (by decide)]
  decide

/-- In a single triangle any two ends at a vertex are adjacent, and the orientation matrix is the
negative of the skew-adjacency matrix. -/
theorem tri_orientationMatrix_eq_neg_skewAdjacency :
    tri.orientationMatrix = -tri.skewAdjacency := by
  rw [tri_orientationMatrix]
  decide

/-- The vertex of each corner of the square: the corners `(0, 0)` and `(1, 0)` lie at one end of
the diagonal and the corners `(0, 2)` and `(1, 1)` at the other. -/
def quadVertex : Fin 2 × Fin 3 → Fin 4 := fun c =>
  (![![0, 1, 2], ![0, 2, 3]] : Fin 2 → Fin 3 → Fin 4) c.1 c.2

/-- The rank of each corner of the square in the chain of corners at its vertex. -/
def quadRank : Fin 2 × Fin 3 → ℕ := fun c =>
  (![![0, 0, 1], ![1, 0, 0]] : Fin 2 → Fin 3 → ℕ) c.1 c.2

/-- The orientation matrix of the square.  At one end of the diagonal `0` the ends are, in
counterclockwise order, those of the sides `1`, `0`, `4`; at the other end, those of `3`, `0`,
`2`; at the two other corners of the square, those of `2`, `1` and of `4`, `3`. -/
theorem quad_orientationMatrix :
    quad.orientationMatrix =
      !![0, -1, 1, -1, 1; 1, 0, -1, 0, 1; -1, 1, 0, -1, 0; 1, 0, 1, 0, -1; -1, -1, 0, 1, 0] := by
  rw [orientationMatrix_eq_of_rank quad quadVertex quadRank
    (by unfold CornerGlued; decide) (by unfold CornerGlued; decide) (by decide)]
  decide

/-- The sides `1` and `4` of the square end at the same corner of the square, on the two sides of
the diagonal: they are not adjacent in a triangle, so their entry in the skew-adjacency matrix
vanishes, but the end of `1` is clockwise of the end of `4`. -/
theorem quad_orientationMatrix_one_four :
    quad.orientationMatrix 1 4 = 1 ∧ quad.skewAdjacency 1 4 = 0 := by
  rw [quad_orientationMatrix]
  decide

/-- Compatibility in the square: the product of the orientation matrix with the exchange matrix
is four times the inclusion of the non-boundary edges. -/
theorem quad_orientationMatrix_mul_exchangeMatrix (i : Fin 5)
    (j : {e : Fin 5 // ¬ quad.IsBoundaryEdge e}) :
    (quad.orientationMatrix * quad.exchangeMatrix) i j = if i = (j : Fin 5) then 4 else 0 := by
  have key : ∀ i : Fin 5, (quad.orientationMatrix * quad.skewAdjacency) i 0 =
      if i = 0 then 4 else 0 := by
    rw [quad_orientationMatrix]
    decide
  rw [quad_column_eq j, ← key i]
  change ∑ l, quad.orientationMatrix i l * quad.skewAdjacency l j = _
  rw [quad_column_eq j]
  rfl

/-- The vertex of each corner of the pentagon: the corners `(0, 0)`, `(1, 0)`, `(2, 0)` lie at
the common vertex of the two diagonals. -/
def pentVertex : Fin 3 × Fin 3 → Fin 5 := fun c =>
  (![![0, 1, 2], ![0, 2, 3], ![0, 3, 4]] : Fin 3 → Fin 3 → Fin 5) c.1 c.2

/-- The rank of each corner of the pentagon in the chain of corners at its vertex. -/
def pentRank : Fin 3 × Fin 3 → ℕ := fun c =>
  (![![0, 0, 1], ![1, 0, 1], ![2, 0, 0]] : Fin 3 → Fin 3 → ℕ) c.1 c.2

/-- The orientation matrix of the pentagon in terms of the ranking of its corners. -/
theorem pent_orientationMatrix :
    pent.orientationMatrix = Matrix.of fun i j => ∑ c : Fin 3 × Fin 3, ∑ c' : Fin 3 × Fin 3,
      if pentVertex c = pentVertex c' ∧ pentRank c ≤ pentRank c' then
        ((if pentSide c.1 c.2 = i ∧ pentSide c'.1 (c'.2 + 2) = j then 1 else 0) -
          (if pentSide c.1 c.2 = j ∧ pentSide c'.1 (c'.2 + 2) = i then 1 else 0))
      else 0 :=
  orientationMatrix_eq_of_rank pent pentVertex pentRank
    (by unfold CornerGlued; decide) (by unfold CornerGlued; decide) (by decide)

/-- At the common vertex of the two diagonals of the pentagon the ends are, in counterclockwise
order, those of the side `0`, the diagonals `5` and `6`, and the side `4`: the end of `0` is
clockwise of all the others, although `0` is adjacent to `5` only. -/
theorem pent_orientationMatrix_values :
    pent.orientationMatrix 0 5 = 1 ∧ pent.orientationMatrix 0 6 = 1 ∧
      pent.orientationMatrix 0 4 = 1 ∧ pent.orientationMatrix 5 6 = 1 ∧
      pent.orientationMatrix 6 5 = -1 ∧ pent.orientationMatrix 1 3 = 0 := by
  rw [pent_orientationMatrix]
  decide

/-- Compatibility in the pentagon, at the columns of the two diagonals. -/
theorem pent_orientationMatrix_mul_skewAdjacency :
    (∀ i : Fin 7, (pent.orientationMatrix * pent.skewAdjacency) i 5 =
        if i = 5 then 4 else 0) ∧
      ∀ i : Fin 7, (pent.orientationMatrix * pent.skewAdjacency) i 6 =
        if i = 6 then 4 else 0 := by
  rw [pent_orientationMatrix]
  decide

/-- The vertex of each corner of the annulus: the marked point on the outer or on the inner
boundary circle. -/
def annVertex : Fin 2 × Fin 3 → Fin 2 := fun c =>
  (![![0, 0, 1], ![0, 1, 1]] : Fin 2 → Fin 3 → Fin 2) c.1 c.2

/-- The rank of each corner of the annulus in the chain of corners at its vertex. -/
def annRank : Fin 2 × Fin 3 → ℕ := fun c =>
  (![![0, 2, 1], ![1, 0, 2]] : Fin 2 → Fin 3 → ℕ) c.1 c.2

/-- The orientation matrix of the annulus.  At each of the two marked points the ends are, in
counterclockwise order, those of the boundary edge, the arc `1`, the arc `0` and the boundary
edge again: the two ends of a boundary edge cancel against each other. -/
theorem ann_orientationMatrix :
    ann.orientationMatrix = !![0, -2, 0, 0; 2, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  rw [orientationMatrix_eq_of_rank ann annVertex annRank
    (by unfold CornerGlued; decide) (by unfold CornerGlued; decide) (by decide)]
  decide

/-- Compatibility in the annulus, at the columns of the two arcs. -/
theorem ann_orientationMatrix_mul_skewAdjacency :
    (∀ i : Fin 4, (ann.orientationMatrix * ann.skewAdjacency) i 0 = if i = 0 then 4 else 0) ∧
      ∀ i : Fin 4, (ann.orientationMatrix * ann.skewAdjacency) i 1 = if i = 1 then 4 else 0 := by
  rw [ann_orientationMatrix]
  decide

/-- The default at a vertex in the interior.  The six corners of the once-punctured torus lie at
its puncture and form one cycle, so every pair of ends is counted in both orders: the matrix
vanishes. -/
theorem torus_orientationMatrix : torus.orientationMatrix = 0 :=
  orientationMatrix_eq_zero_of_forall_not_isBoundaryEdge torus torus_not_isBoundaryEdge

/-- The default at a vertex in the interior, next to marked points on the boundary: the
once-punctured digon.  The end of the folded side `0` at the puncture is alone at its vertex and
counts for nothing.  At the marked point where the loop `1` is based the ends are, in
counterclockwise order, those of the boundary edge `2`, the loop `1`, the folded side `0`, the
loop `1` again and the boundary edge `3`; at the other marked point, those of `3` and `2`. -/
theorem digon_orientationMatrix :
    digon.orientationMatrix = !![0, 0, -1, 1; 0, 0, -2, 2; 1, 2, 0, 0; -1, -2, 0, 0] := by
  classical
  let v : Fin 2 × Fin 3 → Fin 3 := fun c =>
    (![![0, 2, 0], ![0, 0, 1]] : Fin 2 → Fin 3 → Fin 3) c.1 c.2
  let rk : Fin 2 × Fin 3 → ℕ := fun c =>
    (![![2, 0, 1], ![3, 0, 0]] : Fin 2 → Fin 3 → ℕ) c.1 c.2
  have hdec : ∀ p q : Fin 2 × Fin 3, CornerGlued digonSide q p ↔
      (q.1, q.2) ≠ (p.1, p.2 + 2) ∧ digonSide q.1 q.2 = digonSide p.1 (p.2 + 2) := fun p q =>
    Iff.rfl
  have hstep : ∀ a b c : Fin 2 × Fin 3, (v a = v b ∧ rk a ≤ rk b) →
      ((c.1, c.2) ≠ (b.1, b.2 + 2) ∧ digonSide c.1 c.2 = digonSide b.1 (b.2 + 2)) →
      (v a = v c ∧ rk a ≤ rk c) := by decide
  have hpath : ∀ a b : Fin 2 × Fin 3, (v a = v b ∧ rk a ≤ rk b) → a = b ∨
      ∃ m, (v a = v m ∧ rk a ≤ rk m) ∧ rk m < rk b ∧
        ((b.1, b.2) ≠ (m.1, m.2 + 2) ∧ digonSide b.1 b.2 = digonSide m.1 (m.2 + 2)) := by
    decide
  have key : ∀ c c' : Fin 2 × Fin 3,
      Relation.ReflTransGen (fun p q => CornerGlued digonSide q p) c c' ↔
        v c = v c' ∧ rk c ≤ rk c' := by
    intro c c'
    constructor
    · intro h
      induction h with
      | refl => exact ⟨rfl, le_rfl⟩
      | tail _ hbc ih => exact hstep _ _ _ ih ((hdec _ _).1 hbc)
    · intro h
      induction hn : rk c' using Nat.strong_induction_on generalizing c' with
      | _ n ih =>
        rcases hpath c c' h with rfl | ⟨m, hm, hlt, hg⟩
        · exact Relation.ReflTransGen.refl
        · exact (ih (rk m) (hn ▸ hlt) m hm rfl).tail ((hdec _ _).2 hg)
  have hval : (Matrix.of fun i j => ∑ c : Fin 2 × Fin 3, ∑ c' : Fin 2 × Fin 3,
      if v c = v c' ∧ rk c ≤ rk c' then
        ((if digonSide c.1 c.2 = i ∧ digonSide c'.1 (c'.2 + 2) = j then (1 : ℤ) else 0) -
          (if digonSide c.1 c.2 = j ∧ digonSide c'.1 (c'.2 + 2) = i then 1 else 0))
      else 0) = !![0, 0, -1, 1; 0, 0, -2, 2; 1, 2, 0, 0; -1, -2, 0, 0] := by decide
  rw [← hval]
  ext i j
  change Surface.orientationMatrix digonSide i j = _
  simp only [Surface.orientationMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  by_cases h : v c = v c' ∧ rk c ≤ rk c'
  · rw [if_pos ((key c c').2 h), if_pos h]
    congr
  · rw [if_neg (fun h' => h ((key c c').1 h')), if_neg h]

section

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [DecidableEq F]
  [Fintype E] [DecidableEq E] {T T' : IdealTriangulation S F E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

open Matrix in
/-- A diagonal exchange mutates the orientation matrix (Muller, Theorem 7.9).  Let the ideal
triangulation `T'` be obtained from `T` by the diagonal exchange at an edge, all the ideal
vertices of `T` lying on the boundary.  Then the orientation matrix of `T'` is `Eᵀ * Λ * E`,
where `Λ` is the orientation matrix of `T` and `E` is the matrix of Berenstein and Zelevinsky
for the mutation at that edge of a matrix whose column at the edge is the column of the
skew-adjacency matrix of `T`: the compatibility matrix of the mutated quantum seed. -/
theorem orientationMatrix_of_isDiagonalExchange
    (hex : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (hT : ∀ p : T.Vertex, T.IsBoundaryVertex p)
    {ex : Finset E} (hk : T.side f₁ k₁ ∈ ex) (B : Matrix E ex ℤ)
    (hB : ∀ j, B j ⟨T.side f₁ k₁, hk⟩ = T.skewAdjacency j (T.side f₁ k₁)) :
    T'.orientationMatrix =
      (Cluster.QuantumSeed.mutationE B ⟨T.side f₁ k₁, hk⟩)ᵀ * T.orientationMatrix *
        Cluster.QuantumSeed.mutationE B ⟨T.side f₁ k₁, hk⟩ :=
  hex.orientationMatrix_eq hT hk B hB

end

/-- The vertex of each corner of the flipped square: the corners `(0, 1)` and `(1, 0)` lie at
one end of the new diagonal and the corners `(0, 2)` and `(1, 2)` at the other. -/
def flipQuadVertex : Fin 2 × Fin 3 → Fin 4 := fun c =>
  (![![0, 1, 3], ![1, 2, 3]] : Fin 2 → Fin 3 → Fin 4) c.1 c.2

/-- The rank of each corner of the flipped square in the chain of corners at its vertex. -/
def flipQuadRank : Fin 2 × Fin 3 → ℕ := fun c =>
  (![![0, 1, 0], ![0, 0, 1]] : Fin 2 → Fin 3 → ℕ) c.1 c.2

/-- The orientation matrix of the flipped square.  At one end of the new diagonal `0` the ends
are, in counterclockwise order, those of the sides `2`, `0`, `1`; at the other end, those of
`4`, `0`, `3`; at the two other corners of the square, those of `1`, `4` and of `3`, `2`. -/
theorem flipQuad_orientationMatrix :
    flipQuad.orientationMatrix =
      !![0, 1, -1, 1, -1; -1, 0, -1, 0, 1; 1, 1, 0, -1, 0; -1, 0, 1, 0, -1; 1, -1, 0, 1, 0] := by
  rw [orientationMatrix_eq_of_rank flipQuad flipQuadVertex flipQuadRank
    (by unfold CornerGlued; decide) (by unfold CornerGlued; decide) (by decide)]
  decide

open Matrix in
/-- The flip of the square mutates the orientation matrix: the orientation matrix of the flipped
square is `Eᵀ * Λ * E`, where `Λ` is the orientation matrix of the square and `E` is the identity
matrix except in the column of the diagonal, which holds `-1` on the diagonal and the positive
entries of the column `![0, -1, 1, -1, 1]` of the exchange matrix in the other rows. -/
theorem flipQuad_orientationMatrix_eq :
    flipQuad.orientationMatrix =
      (!![-1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 1, 0, 1, 0, 0; 0, 0, 0, 1, 0; 1, 0, 0, 0, 1] :
          Matrix (Fin 5) (Fin 5) ℤ)ᵀ * quad.orientationMatrix *
        !![-1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 1, 0, 1, 0, 0; 0, 0, 0, 1, 0; 1, 0, 0, 0, 1] := by
  rw [flipQuad_orientationMatrix, quad_orientationMatrix]
  decide

end ExchangeMatrixSanity

end Surface
