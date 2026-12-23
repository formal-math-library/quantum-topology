/-
Tests for `Surface.IdealTriangulation.skewAdjacency`, for the signed count of corners
`Surface.skewAdjacency` beneath it and for the folded edges.
-/
import Canon.Surface.IdealTriangulation.SkewAdjacency
import Canon.Surface.IdealTriangulation.EdgeForm
import Canon.Surface.IdealTriangulation.Flip
import Canon.Surface.IdealTriangulation.Moves
import Canon.Cluster.ExchangeMatrix
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.IdealTriangulation.SkewAdjacency
import Canon.Lemmas.Surface.DartPattern.FlipSide
import Canon.Lemmas.Surface.HalfEdge
import Canon.Lemmas.Surface.IdealRealization.MirroredSmooth
import Canon.Lemmas.FareySet.SignedAdjacencyCorners
import Canon.Lemmas.RefinedNotions.Surface.ClockwiseCorner
import Canon.Lemmas.RefinedNotions.Surface.ClockwiseEnds
import Canon.Lemmas.RefinedNotions.Surface.MullerSkewAdjacency
import Canon.Surface.IdealTriangulation.ClockwiseSign.Sanity
import Canon.Surface.IdealTriangulation.Smooth.Sanity
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.Notation
import Canon.Lemmas.Surface.IdealTriangulation.MirroredSkewAdjacency

/-!
# Tests for the skew-adjacency matrix

The signed count of corners of a labelling.  Values: the single triangle, the square cut by a
diagonal, the pentagon cut by two diagonals (type `A₂`), the annulus with one marked point on
each boundary circle (the Kronecker quiver), the once-punctured torus (the Markov quiver), a
self-folded triangle.  Properties: the entry is a signed count of corners, skew-symmetry, every
column sums to zero, the bound by `2`, invariance under renumbering the sides of a face by a
rotation and under relabelling the edges, change of sign under reversal of the orientation,
additivity over disjoint unions, and the comparison with the edge form of the Chekhov–Fock
algebra.

The matrix of an ideal triangulation is the count of the source.  For every triangulation the
entry is the number of pairs of ends that bound a corner in one sense, minus the number in the
other; when the vertices lie on the boundary these are exactly the pairs in which one end is
immediately clockwise of the other, clockwise with no end between.  On an oriented surface, with a
triangulation compatible with the orientation, the sides at a corner are clockwise of each other
for this orientation; the matrix depends on the orientation and the arcs alone, and the opposite
list of the sides has the opposite matrix and belongs to the opposite orientation.  The matrix is
skew-symmetric with entries between `-2` and `2` and its columns sum to zero.  Values: the triangle, the square,
the pentagon, the annulus and the once-punctured torus; with self-folded triangles, the
once-punctured monogon, the punctured digon and the twice-punctured monogon, where a folded edge
has a zero row and the matrix is not that of Fomin, Shapiro and Thurston; two ends alone at a
puncture cancel.  On a surface without punctures a diagonal exchange is a matrix mutation.

The signed adjacency matrix of Fomin, Shapiro and Thurston, at the arcs.  Formula (4.1), the sum
over the faces that are not self-folded; the negative of the skew-adjacency matrix when no face
is self-folded; skew-symmetry, the bound by `2`, the row of a folded arc; the adjacency matrix of
a lift to the universal cover.  Values: the two diagonals of the pentagon, the once-punctured
torus, and the two matrices of their Example 4.3 for the twice-punctured monogon, the second being
the mutation of the first, which fails for the skew-adjacency matrix.
-/

namespace Surface

namespace SkewAdjacencySanity

/-! ### Values of the signed count of corners -/

/-- The labelling of the single triangle: the side `k` lies on the edge `k`. -/
def triSide : Unit → Fin 3 → Fin 3 := fun _ k => k

/-- In the counterclockwise triangle with sides `0, 1, 2` the end of the side `1` is immediately
clockwise of the end of the side `0` at their common vertex: the entry at `0, 1` is `1`. -/
theorem skewAdjacency_triSide_zero_one : skewAdjacency triSide 0 1 = 1 := by
  decide

/-- In the triangle the entry at `1, 2` is `1`. -/
theorem skewAdjacency_triSide_one_two : skewAdjacency triSide 1 2 = 1 := by
  decide

/-- In the triangle the entry at `2, 0` is `1`. -/
theorem skewAdjacency_triSide_two_zero : skewAdjacency triSide 2 0 = 1 := by
  decide

/-- In the triangle the entry at `1, 0` is `-1`: the sign matters. -/
theorem skewAdjacency_triSide_one_zero : skewAdjacency triSide 1 0 = -1 := by
  decide

/-- The whole matrix of the triangle. -/
theorem skewAdjacency_triSide :
    skewAdjacency triSide = !![0, 1, -1; -1, 0, 1; 1, -1, 0] := by
  decide

/-- The labelling of the square cut by the diagonal `0`, with sides `1, 2` on one triangle and
`3, 4` on the other. -/
def quadSide : Fin 2 → Fin 3 → Fin 5 := ![![1, 2, 0], ![0, 3, 4]]

/-- The matrix of the square: the diagonal `0` has the four sides of the square as neighbours,
with alternating signs, and each triangle contributes one more pair of adjacent sides. -/
theorem skewAdjacency_quadSide :
    skewAdjacency quadSide =
      !![0, 1, -1, 1, -1; -1, 0, 1, 0, 0; 1, -1, 0, 0, 0; -1, 0, 0, 0, 1; 1, 0, 0, -1, 0] := by
  decide

/-- Opposite sides of the square are not adjacent. -/
theorem skewAdjacency_quadSide_opposite :
    skewAdjacency quadSide 1 3 = 0 ∧ skewAdjacency quadSide 2 4 = 0 := by
  decide

/-- The labelling of the pentagon cut by the two diagonals `5` and `6` from one vertex; the
sides of the pentagon are `0, 1, 2, 3, 4` in counterclockwise order. -/
def pentSide : Fin 3 → Fin 3 → Fin 7 := ![![0, 1, 5], ![5, 2, 6], ![6, 3, 4]]

/-- The two diagonals of the pentagon meet at one vertex, where the end of `5` is immediately
clockwise of the end of `6`: the part of the matrix at the diagonals is the exchange matrix of
type `A₂`. -/
theorem skewAdjacency_pentSide_diagonals :
    skewAdjacency pentSide 6 5 = 1 ∧ skewAdjacency pentSide 5 6 = -1 ∧
      skewAdjacency pentSide 5 5 = 0 ∧ skewAdjacency pentSide 6 6 = 0 := by
  decide

/-- The labelling of the annulus with one marked point on each boundary circle: two arcs `0`
and `1` join the two marked points, `2` is the outer and `3` the inner boundary edge. -/
def annSide : Fin 2 → Fin 3 → Fin 4 := ![![2, 0, 1], ![1, 3, 0]]

/-- In the annulus the two arcs are adjacent at both marked points, in the same sense: the part
of the matrix at the arcs is the exchange matrix of the Kronecker quiver, with entries `±2`. -/
theorem skewAdjacency_annSide_arcs :
    skewAdjacency annSide 0 1 = 2 ∧ skewAdjacency annSide 1 0 = -2 := by
  decide

/-- The rows of the two boundary edges of the annulus. -/
theorem skewAdjacency_annSide_boundary :
    skewAdjacency annSide 2 = ![1, -1, 0, 0] ∧ skewAdjacency annSide 3 = ![1, -1, 0, 0] := by
  decide

/-- The labelling of the once-punctured torus: two triangles with the same three edges. -/
def torusSide : Fin 2 → Fin 3 → Fin 3 := fun _ k => k

/-- The matrix of the once-punctured torus is twice that of a triangle: the Markov quiver. -/
theorem skewAdjacency_torusSide :
    skewAdjacency torusSide = !![0, 2, -2; -2, 0, 2; 2, -2, 0] := by
  decide

/-- The labelling of the once-punctured monogon: one self-folded triangle, whose sides `1` and
`2` are glued along the edge `1`, which ends at the puncture inside the loop `0`. -/
def monogonSide : Unit → Fin 3 → Fin 2 := fun _ => ![0, 1, 1]

/-- In a self-folded triangle the two corners at the ends of the loop cancel: the signed count
of corners vanishes. -/
theorem skewAdjacency_monogonSide : skewAdjacency monogonSide = 0 := by
  decide

/-- The labelling of the once-punctured digon with sides `0` and `1`: the loop `2` at one vertex
of the digon goes around the puncture and cuts off the triangle with sides `0, 2, 1`, read
counterclockwise; inside the loop, the edge `3` joins its base point to the puncture, and the
second triangle is folded along it. -/
def digonSide : Fin 2 → Fin 3 → Fin 4 := ![![0, 2, 1], ![2, 3, 3]]

/-- In the punctured digon the signed count of corners sees the triangle with sides `0, 2, 1`
only: the row of the folded edge `3` is zero. -/
theorem skewAdjacency_digonSide :
    skewAdjacency digonSide = !![0, -1, 1, 0; 1, 0, -1, 0; -1, 1, 0, 0; 0, 0, 0, 0] := by
  decide

/-! ### Properties of the signed count of corners -/

section

variable {F E : Type*} [Fintype F] [DecidableEq E]

/-- The entry at `i`, `j` written out as a sum over the corners. -/
theorem skewAdjacency_apply (side : F → Fin 3 → E) (i j : E) :
    skewAdjacency side i j = ∑ f, ∑ k : Fin 3,
      ((if side f k = i ∧ side f (k + 1) = j then 1 else 0) -
        (if side f k = j ∧ side f (k + 1) = i then 1 else 0)) :=
  rfl

/-- The entry at `i`, `j` is the number of corners at which `i` is followed counterclockwise
around the triangle by `j`, minus the number of corners at which `j` is followed by `i`. -/
theorem skewAdjacency_eq_card_sub_card (side : F → Fin 3 → E) (i j : E) :
    skewAdjacency side i j =
      (Fintype.card {p : F × Fin 3 // side p.1 p.2 = i ∧ side p.1 (p.2 + 1) = j} : ℤ) -
        Fintype.card {p : F × Fin 3 // side p.1 p.2 = j ∧ side p.1 (p.2 + 1) = i} := by
  classical
  rw [skewAdjacency_apply, Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter,
    Finset.card_filter, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- The matrix is skew-symmetric. -/
theorem skewAdjacency_skew (side : F → Fin 3 → E) (i j : E) :
    skewAdjacency side i j = -skewAdjacency side j i := by
  simp only [skewAdjacency_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The transpose of the matrix is its negative. -/
theorem skewAdjacency_transpose (side : F → Fin 3 → E) :
    (skewAdjacency side).transpose = -skewAdjacency side := by
  ext i j
  exact skewAdjacency_skew side j i

/-- The diagonal entries vanish. -/
theorem skewAdjacency_self (side : F → Fin 3 → E) (i : E) : skewAdjacency side i i = 0 := by
  have h := skewAdjacency_skew side i i
  omega

/-- An edge that is the side of no triangle has a zero row. -/
theorem skewAdjacency_eq_zero_of_forall_ne (side : F → Fin 3 → E) (i j : E)
    (hi : ∀ f k, side f k ≠ i) : skewAdjacency side i j = 0 := by
  rw [skewAdjacency_apply]
  refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun k _ => ?_
  simp [hi f k, hi f (k + 1)]

/-- Every column sums to zero: the edge `j` is the second side of as many corners as it is the
first side of. -/
theorem sum_skewAdjacency [Fintype E] (side : F → Fin 3 → E) (j : E) :
    ∑ i, skewAdjacency side i j = 0 := by
  simp only [skewAdjacency_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, ite_and,
    eq_comm (b := j)]
  have h : ∀ g : Fin 3 → ℤ, ∑ k, g (k + 1) = ∑ k, g k := fun g =>
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun k => rfl
  rw [h fun k => if j = side f k then 1 else 0]
  simp

/-- If the edge `j` is a side at most twice, as for the edges of an ideal triangulation, the
entries of its column are at most `2`. -/
theorem skewAdjacency_le_two (side : F → Fin 3 → E) (i j : E)
    (hj : Fintype.card {p : F × Fin 3 // side p.1 p.2 = j} ≤ 2) :
    skewAdjacency side i j ≤ 2 := by
  classical
  rw [skewAdjacency_eq_card_sub_card]
  have h : Fintype.card {p : F × Fin 3 // side p.1 p.2 = i ∧ side p.1 (p.2 + 1) = j} ≤
      Fintype.card {p : F × Fin 3 // side p.1 p.2 = j} :=
    Fintype.card_le_of_injective
      (fun p => ⟨(p.1.1, p.1.2 + 1), p.2.2⟩) fun p q h => by
        have h1 := congrArg (fun x : {p : F × Fin 3 // side p.1 p.2 = j} => x.1.1) h
        have h2 := congrArg (fun x : {p : F × Fin 3 // side p.1 p.2 = j} => x.1.2) h
        exact Subtype.ext (Prod.ext h1 (add_right_cancel h2))
  omega

/-- Renumbering the sides of every face by a rotation does not change the matrix. -/
theorem skewAdjacency_rotate (side : F → Fin 3 → E) (c : F → Fin 3) :
    skewAdjacency (fun f k => side f (k + c f)) = skewAdjacency side := by
  ext i j
  simp only [skewAdjacency_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h : ∀ k : Fin 3, k + 1 + c f = k + c f + 1 := fun k => add_right_comm k 1 (c f)
  simp only [h]
  exact Fintype.sum_equiv (Equiv.addRight (c f)) _
    (fun k => ((if side f k = i ∧ side f (k + 1) = j then 1 else 0) -
      (if side f k = j ∧ side f (k + 1) = i then 1 else 0) : ℤ))
    (fun k => rfl)

/-- Reading the sides of every face in the opposite sense changes the sign of the matrix. -/
theorem skewAdjacency_reverse (side : F → Fin 3 → E) :
    skewAdjacency (fun f k => side f (-k)) = -skewAdjacency side := by
  ext i j
  simp only [skewAdjacency_apply, Matrix.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Fin.sum_univ_three]
  have h0 : (-(0 : Fin 3)) = 0 := by decide
  have h1 : (-(1 : Fin 3)) = 2 := by decide
  have h2 : (-(2 : Fin 3)) = 1 := by decide
  have h3 : ((0 : Fin 3) + 1) = 1 := by decide
  have h4 : ((1 : Fin 3) + 1) = 2 := by decide
  have h5 : ((2 : Fin 3) + 1) = 0 := by decide
  simp only [h0, h1, h2, h3, h4, h5]
  simp only [and_comm (a := side f 0 = i) (b := side f 2 = j),
    and_comm (a := side f 0 = j) (b := side f 2 = i),
    and_comm (a := side f 2 = i) (b := side f 1 = j),
    and_comm (a := side f 2 = j) (b := side f 1 = i),
    and_comm (a := side f 1 = i) (b := side f 0 = j),
    and_comm (a := side f 1 = j) (b := side f 0 = i)]
  ring

/-- Relabelling the edges by an injective map relabels the matrix. -/
theorem skewAdjacency_comp {E' : Type*} [DecidableEq E'] (side : F → Fin 3 → E) (ψ : E → E')
    (hψ : Function.Injective ψ) (i j : E) :
    skewAdjacency (fun f k => ψ (side f k)) (ψ i) (ψ j) = skewAdjacency side i j := by
  simp only [skewAdjacency_apply, hψ.eq_iff]

/-- The matrix of a disjoint union of two families of triangles is the sum of their matrices. -/
theorem skewAdjacency_sum {F₁ F₂ : Type*} [Fintype F₁] [Fintype F₂]
    (side : F₁ ⊕ F₂ → Fin 3 → E) :
    skewAdjacency side =
      skewAdjacency (fun f => side (Sum.inl f)) + skewAdjacency (fun f => side (Sum.inr f)) := by
  ext i j
  simp only [skewAdjacency_apply, Matrix.add_apply, Fintype.sum_sum_type]

/-- Comparison with the exponent form of the Chekhov–Fock algebra: the entry at `i`, `j` is the
negative of the value of the edge form on the basis weights of `i` and `j`. -/
theorem skewAdjacency_eq_neg_edgeForm (side : F → Fin 3 → E) (i j : E) :
    skewAdjacency side i j = -edgeForm side (Pi.single i 1) (Pi.single j 1) := by
  change _ = -∑ f, ∑ k : Fin 3,
    ((Pi.single i 1 : E → ℤ) (side f (k + 1)) * (Pi.single j 1 : E → ℤ) (side f k) -
      (Pi.single i 1 : E → ℤ) (side f k) * (Pi.single j 1 : E → ℤ) (side f (k + 1)))
  rw [skewAdjacency_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.single_apply, ite_and]
  split_ifs <;> simp

end

/-- Each triangle of the square sits in it with its own matrix: the part of the matrix of the
square at the three edges of either triangle is the matrix of a single triangle. -/
theorem skewAdjacency_quadSide_submatrix :
    (skewAdjacency quadSide).submatrix ![1, 2, 0] ![1, 2, 0] = skewAdjacency triSide ∧
      (skewAdjacency quadSide).submatrix ![0, 3, 4] ![0, 3, 4] = skewAdjacency triSide := by
  decide

/-! ### Folded edges -/

/-- In the self-folded triangle the edge `1` is folded at the corner between the sides `1` and
`2`, and the loop `0` is folded nowhere. -/
theorem foldedCorners_monogonSide :
    foldedCorners monogonSide 1 = {((), 1)} ∧ foldedCorners monogonSide 0 = ∅ := by
  decide

/-- In the self-folded triangle the folded edge `1` stands for the loop `0` around it, and the
loop stands for itself. -/
theorem enclosingEdges_monogonSide :
    enclosingEdges monogonSide 1 = {0} ∧ enclosingEdges monogonSide 0 = {0} := by
  decide

/-- In the punctured digon the folded edge `3` stands for the loop `2`; the two sides of the
digon and the loop stand for themselves. -/
theorem enclosingEdges_digonSide :
    enclosingEdges digonSide 3 = {2} ∧ enclosingEdges digonSide 2 = {2} ∧
      enclosingEdges digonSide 0 = {0} ∧ enclosingEdges digonSide 1 = {1} := by
  decide

/-- In the square cut by a diagonal no edge is folded: every edge stands for itself. -/
theorem enclosingEdges_quadSide (i : Fin 5) : enclosingEdges quadSide i = {i} := by
  revert i
  decide

section

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [DecidableEq E]
  (T : IdealTriangulation S F E)

/-- The edges that stand for `i` in a labelling: the third sides of the faces two consecutive
sides of which lie on `i`, and `i` itself when there is no such face. -/
theorem mem_enclosingEdges_iff (side : F → Fin 3 → E) (i e : E) :
    e ∈ enclosingEdges side i ↔
      (∃ f k, side f k = i ∧ side f (k + 1) = i ∧ side f (k + 2) = e) ∨
        ((∀ f k, side f k = i → side f (k + 1) ≠ i) ∧ e = i) :=
  mem_enclosingEdges

/-- In an ideal triangulation exactly one edge stands for a given edge: an edge is folded in at
most one triangle, so that the loop around it is well defined. -/
theorem card_enclosingEdges_eq_one (i : E) : (enclosingEdges T.side i).card = 1 :=
  T.card_enclosingEdges i

/-- An edge that is the sides `k` and `k + 1` of a face stands for the third side of that face,
and this third side, the loop around it, stands for itself. -/
theorem enclosingEdges_folded {f : F} {k : Fin 3} (h : T.side f k = T.side f (k + 1)) :
    enclosingEdges T.side (T.side f k) = {T.side f (k + 2)} ∧
      enclosingEdges T.side (T.side f (k + 2)) = {T.side f (k + 2)} :=
  ⟨T.enclosingEdges_of_side_eq h, T.enclosingEdges_side_add_two h⟩

omit [Fintype F] [DecidableEq E] in
/-- The loop around a folded edge is another edge. -/
theorem side_add_two_ne_of_folded {f : F} {k : Fin 3} (h : T.side f k = T.side f (k + 1)) :
    T.side f (k + 2) ≠ T.side f k :=
  T.side_add_two_ne_of_side_eq h

omit [Fintype F] [DecidableEq E] in
/-- A self-folded triangle has a puncture inside: the vertex at which its two glued sides meet
does not lie on the boundary. -/
theorem not_isBoundaryVertex_of_folded {f : F} {k : Fin 3} (h : T.side f k = T.side f (k + 1)) :
    ¬ T.IsBoundaryVertex (T.vertex f (k + 1)) :=
  T.not_isBoundaryVertex_of_side_eq h

/-- When all the ideal vertices lie on the boundary, as on the marked surfaces of the source, no
edge is folded: every edge stands for itself. -/
theorem enclosingEdges_of_isBoundaryVertex (hT : ∀ v : T.Vertex, T.IsBoundaryVertex v) (i : E) :
    enclosingEdges T.side i = {i} :=
  enclosingEdges_eq_singleton_of_injective (T.side_injective_of_isBoundaryVertex hT) i

end

/-! ### The matrix of an ideal triangulation -/

section

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [DecidableEq E]
  (T : IdealTriangulation S F E)

/-- The matrix of an ideal triangulation is the signed count of corners of the labelling of the
sides of its faces: the general form beneath the notion gives the notion back. -/
theorem skewAdjacency_idealTriangulation : T.skewAdjacency = skewAdjacency T.side :=
  T.skewAdjacency_eq

/-- The entry at the edges `i`, `j`: the number of corners of faces at which `i` is followed
counterclockwise around the face by `j`, minus the number at which `j` is followed by `i`. -/
theorem skewAdjacency_idealTriangulation_eq_card_sub_card (i j : E) :
    T.skewAdjacency i j =
      (Fintype.card {p : F × Fin 3 // T.side p.1 p.2 = i ∧ T.side p.1 (p.2 + 1) = j} : ℤ) -
        Fintype.card {p : F × Fin 3 // T.side p.1 p.2 = j ∧ T.side p.1 (p.2 + 1) = i} :=
  skewAdjacency_eq_card_sub_card T.side i j

open scoped Manifold ContDiff in
/-- The matrix belongs to the orientation of the surface.  When the sides of the faces are listed
counterclockwise for the orientation `o`, the lists in the opposite order belong to the reversed
orientation; the edges are the same, and the matrix is the negative one. -/
theorem skewAdjacency_mirrored {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [ChartedSpace H S] [IsManifold I ∞ S]
    {o : Manifold.Orientation I S} (h : T.IsSmooth I o) :
    T.mirrored.skewAdjacency = -T.skewAdjacency ∧ T.mirrored.edgeSet = T.edgeSet ∧
      T.mirrored.IsSmooth I (-o) :=
  h.mirrored_skewAdjacency

/-- The end `b` and the end `a` bound a corner, `b` on the clockwise side: `a` is the ending
half of a side of a face and `b` the starting half of the next side of the same face. -/
def BoundCorner (b a : T.HalfEdge) : Prop :=
  ∃ f k, T.halfEdge f k true = a ∧ T.halfEdge f (k + 1) false = b

omit [Fintype F] [DecidableEq E] in
/-- Two ends that bound a corner lie at one vertex. -/
theorem vertex_eq_of_boundCorner {a b : T.HalfEdge} (h : BoundCorner T b a) :
    b.vertex = a.vertex := by
  obtain ⟨f, k, rfl, rfl⟩ := h
  rfl

omit [Fintype F] [DecidableEq E] in
/-- A pair of ends bounds at most one corner: the corners with given edges on their two sides
are as many as the pairs of ends of these edges that bound a corner. -/
theorem card_boundCorner (i j : E) :
    Nat.card {p : T.HalfEdge × T.HalfEdge // p.1.edge = i ∧ p.2.edge = j ∧
        BoundCorner T p.2 p.1} =
      Nat.card {p : F × Fin 3 // T.side p.1 p.2 = i ∧ T.side p.1 (p.2 + 1) = j} := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun p => ⟨(T.halfEdge p.1.1 p.1.2 true, T.halfEdge p.1.1 (p.1.2 + 1) false),
      p.2.1, p.2.2, p.1.1, p.1.2, rfl, rfl⟩) ⟨fun p q h => ?_, ?_⟩)).symm
  · have h1 := congrArg (fun x : T.HalfEdge × T.HalfEdge => x.2) (congrArg Subtype.val h)
    have h2 := T.eq_of_halfEdge_false_eq (c := (p.1.1, p.1.2 + 1)) (d := (q.1.1, q.1.2 + 1)) h1
    exact Subtype.ext (Prod.ext (Prod.mk.inj h2).1 (add_right_cancel (Prod.mk.inj h2).2))
  · rintro ⟨⟨a, b⟩, ha, hb, f, k, h1, h2⟩
    exact ⟨⟨(f, k), (congrArg IdealTriangulation.HalfEdge.edge h1).trans ha, (congrArg IdealTriangulation.HalfEdge.edge h2).trans hb⟩,
      Subtype.ext (Prod.ext h1 h2)⟩

/-- **The sum over pairs of ends of the source, for every triangulation**: the entry at `i`, `j`
is the number of pairs of an end of `i` and an end of `j` that bound a corner with the end of `j`
on the clockwise side, minus the number of pairs with the end of `i` on that side.  A pair that
does both, as at a vertex with two ends, counts zero. -/
theorem skewAdjacency_eq_card_boundCorner (i j : E) :
    T.skewAdjacency i j =
      (Nat.card {p : T.HalfEdge × T.HalfEdge // p.1.edge = i ∧ p.2.edge = j ∧
          BoundCorner T p.2 p.1} : ℤ) -
        Nat.card {p : T.HalfEdge × T.HalfEdge // p.1.edge = j ∧ p.2.edge = i ∧
          BoundCorner T p.2 p.1} := by
  rw [skewAdjacency_idealTriangulation_eq_card_sub_card, card_boundCorner, card_boundCorner,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

/-- The end `b` is *immediately clockwise* to the end `a`: it is clockwise to `a`, another end,
and no third end is clockwise to `a` and counterclockwise to `b`. -/
def ImmediatelyClockwise (b a : T.HalfEdge) : Prop :=
  b ≠ a ∧ T.IsClockwiseTo b a ∧
    ∀ c, T.IsClockwiseTo b c → T.IsClockwiseTo c a → c = a ∨ c = b

omit [Fintype F] [DecidableEq E] in
/-- When the vertices lie on the boundary, an end is immediately clockwise to another exactly
when the two bound a corner, the first on the clockwise side. -/
theorem immediatelyClockwise_iff (hT : ∀ v : T.Vertex, T.IsBoundaryVertex v)
    {a b : T.HalfEdge} : ImmediatelyClockwise T b a ↔ BoundCorner T b a := by
  have e : ∀ k : Fin 3, k + 1 + 2 = k ∧ k + 2 + 1 = k := by decide
  have hcyc : ∀ c : F × Fin 3,
      ¬ Relation.TransGen (fun p q => CornerGlued T.side q p) c c := fun c =>
    T.not_transGen_cornerGlued_self (p := c) (hT _)
  constructor
  · rintro ⟨-, ⟨c, c', hcc, rfl, rfl⟩, hbetween⟩
    rcases Relation.ReflTransGen.cases_head hcc with rfl | ⟨x, hx, hxc⟩
    · exact ⟨c.1, c.2 + 2, rfl, by rw [(e c.2).2]⟩
    · have hh := T.halfEdge_false_eq_halfEdge_true_iff.2 hx
      rcases hbetween (T.halfEdge x.1 x.2 false)
          ⟨c, c, Relation.ReflTransGen.refl, rfl, hh.symm⟩ ⟨x, c', hxc, rfl, rfl⟩ with h | h
      · exact absurd (T.eq_of_halfEdge_true_eq (hh.symm.trans h)) fun h' =>
          hcyc c (Relation.TransGen.head' hx (h' ▸ hxc))
      · exact absurd (T.eq_of_halfEdge_false_eq h) fun h' =>
          hcyc c (Relation.TransGen.single (h' ▸ hx))
  · rintro ⟨f, k, rfl, rfl⟩
    refine ⟨fun h => ?_, ⟨(f, k + 1), (f, k + 1), Relation.ReflTransGen.refl, rfl,
      by rw [(e k).1]⟩, ?_⟩
    · refine hcyc (f, k + 1) (Relation.TransGen.single
        (T.halfEdge_false_eq_halfEdge_true_iff.1 ?_))
      rw [(e k).1]
      exact h
    · rintro x ⟨c, d, hcd, hc, rfl⟩ ⟨c₂, d₂, hcd₂, hc₂, hd₂⟩
      obtain rfl := T.eq_of_halfEdge_false_eq (d := (f, k + 1)) hc
      obtain rfl := T.eq_of_halfEdge_true_eq (d := (f, k + 1)) (by rw [hd₂, (e k).1])
      exact (hcyc _ (Relation.TransGen.trans_right hcd (Relation.TransGen.head'
        (T.halfEdge_false_eq_halfEdge_true_iff.1 hc₂) hcd₂))).elim

/-- **The definition of the source, on its marked surfaces**, where every vertex lies on the
boundary: the entry at `i`, `j` is the number of pairs of an end of `i` and an end of `j` with
the end of `j` immediately clockwise to the end of `i`, minus the number of pairs with the end of
`i` immediately clockwise to the end of `j`. -/
theorem skewAdjacency_eq_card_immediatelyClockwise (hT : ∀ v : T.Vertex, T.IsBoundaryVertex v)
    (i j : E) :
    T.skewAdjacency i j =
      (Nat.card {p : T.HalfEdge × T.HalfEdge // p.1.edge = i ∧ p.2.edge = j ∧
          ImmediatelyClockwise T p.2 p.1} : ℤ) -
        Nat.card {p : T.HalfEdge × T.HalfEdge // p.1.edge = j ∧ p.2.edge = i ∧
          ImmediatelyClockwise T p.2 p.1} := by
  simp only [immediatelyClockwise_iff T hT]
  exact skewAdjacency_eq_card_boundCorner T i j

/-- **A folded edge has a zero row**: if the sides `k` and `k + 1` of a face lie on one edge, the
ends of this edge are between the two ends of the loop around it at one vertex and alone at the
other, and all its pairs of ends cancel. -/
theorem skewAdjacency_folded_row_eq_zero {f : F} {k : Fin 3} (h : T.side f k = T.side f (k + 1))
    (j : E) : T.skewAdjacency (T.side f k) j = 0 :=
  T.skewAdjacency_side_eq_zero h j

/-- The matrix of an ideal triangulation is skew-symmetric, self-folded triangles or not. -/
theorem skewAdjacency_idealTriangulation_skew (i j : E) :
    T.skewAdjacency i j = -T.skewAdjacency j i :=
  T.skewAdjacency_apply_eq_neg i j

/-- The transpose of the matrix of an ideal triangulation is its negative. -/
theorem skewAdjacency_idealTriangulation_transpose :
    T.skewAdjacency.transpose = -T.skewAdjacency := by
  ext i j
  exact skewAdjacency_idealTriangulation_skew T j i

/-- The diagonal of the matrix of an ideal triangulation vanishes. -/
theorem skewAdjacency_idealTriangulation_self (i : E) : T.skewAdjacency i i = 0 :=
  skewAdjacency_self T.side i

/-- The entries of the matrix of an ideal triangulation are `0`, `±1` or `±2`: an edge is a
side at most twice. -/
theorem abs_skewAdjacency_idealTriangulation_le_two (i j : E) : |T.skewAdjacency i j| ≤ 2 := by
  classical
  have key : ∀ e e' : E, skewAdjacency T.side e e' ≤ 2 := by
    intro e e'
    refine skewAdjacency_le_two T.side e e' ?_
    by_contra h
    obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 (not_le.1 h)
    rcases T.side_le_two a.1 b.1 c.1 (a.2.trans b.2.symm) (b.2.trans c.2.symm) with h1 | h1 | h1
    · exact hab (Subtype.ext h1)
    · exact hbc (Subtype.ext h1)
    · exact hac (Subtype.ext h1)
  rw [skewAdjacency_idealTriangulation, abs_le]
  refine ⟨?_, key i j⟩
  rw [skewAdjacency_skew T.side i j]
  have := key j i
  omega

/-- The entries of the matrix of an ideal triangulation are at most `2`. -/
theorem skewAdjacency_idealTriangulation_le_two (i j : E) : T.skewAdjacency i j ≤ 2 :=
  (abs_le.1 (abs_skewAdjacency_idealTriangulation_le_two T i j)).2

/-- Every column of the matrix of an ideal triangulation sums to zero. -/
theorem sum_skewAdjacency_idealTriangulation [Fintype E] (j : E) :
    ∑ i, T.skewAdjacency i j = 0 :=
  sum_skewAdjacency T.side j

/-- **A diagonal exchange is a matrix mutation** on a surface without punctures: if `T'` is
obtained from `T` by the diagonal exchange at an edge and all the ideal vertices of `T` lie on
the boundary, the skew-adjacency matrix of `T'` is the mutation of that of `T` at the edge. -/
theorem skewAdjacency_eq_matrixMutation_of_isDiagonalExchange [DecidableEq F]
    {T T' : IdealTriangulation S F E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}
    (hex : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (hT : ∀ p : T.Vertex, T.IsBoundaryVertex p) :
    T'.skewAdjacency = Cluster.matrixMutation id T.skewAdjacency (T.side f₁ k₁) :=
  hex.skewAdjacency_eq hT

end

/-! ### Clockwise on an oriented surface -/

section

open Module Set
open scoped Manifold ContDiff

variable {F E : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {T : IdealTriangulation S F E}

/-- **For the orientation of the surface, the side `k + 1` of a face is clockwise of the side `k`**
at their common vertex.  Let `P (s, t)` be the point of the face with the barycentric coordinates
`s t`, `1 - s`, `s (1 - t)` at the vertices `k`, `k + 1`, `k + 2`; so `s` is the distance from the
vertex `k + 1`, and `t` the turn about it, from the side `k + 1` at `t = 0` to the side `k` at
`t = 1`.  If the triangulation is compatible with the orientation `o`, the directions in which `s`
and `t` grow form a positively oriented basis, as for polar coordinates in the oriented plane: the
turn from the side `k + 1` to the side `k` is counterclockwise. -/
theorem clockwise_corner (h : T.IsSmooth I o) (f : F) (k : Fin 3) {P : ℝ × ℝ → S}
    (hP : ∀ (r : ℝ × ℝ) (x : idealTriangle), (x : Fin 3 → ℝ) k = r.1 * r.2 →
      (x : Fin 3 → ℝ) (k + 1) = 1 - r.1 → (x : Fin 3 → ℝ) (k + 2) = r.1 * (1 - r.2) →
      P r = T.faceMap f x)
    {r : ℝ × ℝ} (hr : r ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    ∃ b : Basis (Fin 2) ℝ (TangentSpace I (P r)),
      b 0 = mfderiv 𝓘(ℝ, ℝ × ℝ) I P r (1, 0) ∧ b 1 = mfderiv 𝓘(ℝ, ℝ × ℝ) I P r (0, 1) ∧
      (b.reindex (finCongr h.1.symm)).orientation = o.toFun (P r) :=
  RefinedNotions.exists_basis_corner h f k hP hr

/-- The list of the sides cannot be turned round for one orientation.  The triangles of a
triangulation with the sides of each listed in the opposite order have the same arcs and the
opposite matrix, and they are compatible with the opposite orientation, not with the same one. -/
theorem skewAdjacency_mirrored_of_isSmooth [Fintype F] [Nonempty F] [DecidableEq E]
    (h : T.IsSmooth I o) :
    (∀ e, T.mirrored.edgeSet e = T.edgeSet e) ∧ T.mirrored.skewAdjacency = -T.skewAdjacency ∧
      T.mirrored.IsSmooth I (-o) ∧ ¬ T.mirrored.IsSmooth I o :=
  ⟨T.mirrored_edgeSet, skewAdjacency_reverse T.side, h.mirrored, fun h' =>
    IdealTriangulationSmoothSanity.not_isSmooth_neg h' h.mirrored⟩

end

section

open scoped Manifold ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {U : TopologicalSpace.Opens S}
  {F F' E : Type*} [Fintype F] [Fintype F'] [DecidableEq E] {T : IdealTriangulation U F E}
  {T' : IdealTriangulation U F' E}

/-- **`Q^Δ` belongs to the oriented marked surface and the arcs of `Δ`**, as on p. 23 of Muller:
two triangulations of one oriented marked surface by the same arcs have the same matrix, however
their triangles and the sides of these are listed. -/
theorem skewAdjacency_eq_of_arcs (h : Skein.MullerSkein.IsTriangulation o T)
    (h' : Skein.MullerSkein.IsTriangulation o T') (he : ∀ e, T.edgeSet e = T'.edgeSet e) :
    T.skewAdjacency = T'.skewAdjacency :=
  RefinedNotions.skewAdjacency_eq_of_isTriangulation h h' he

/-- Clockwise for the opposite orientation is counterclockwise: with it the same arcs have the
opposite matrix. -/
theorem skewAdjacency_eq_neg_of_arcs (h : Skein.MullerSkein.IsTriangulation o T)
    (h' : Skein.MullerSkein.IsTriangulation (-o) T') (he : ∀ e, T.edgeSet e = T'.edgeSet e) :
    T'.skewAdjacency = -T.skewAdjacency :=
  RefinedNotions.skewAdjacency_eq_neg_of_isTriangulation_neg h h' he

open Classical in
/-- **The sum of the source, over the ends of the arcs on the oriented marked surface** (Muller,
p. 23).  Let the curves `γ e` run along the arcs of the triangulation, between the marked points.
The entry at the arcs `i`, `j` is the sum, over the ends `b` of `i` and `b'` of `j`, of `1` when
the end of `j` is immediately clockwise to that of `i`, for the orientation of the surface at their
marked point, and of `-1` when the end of `i` is immediately clockwise to that of `j`. -/
theorem skewAdjacency_eq_sum_ends (h : Skein.MullerSkein.IsTriangulation o T)
    (hfin : (U : Set S)ᶜ.Finite) {γ : E → ℝ → S} (hγ : ∀ e, RefinedNotions.IsEdgeArc T e (γ e))
    (i j : E) :
    T.skewAdjacency i j = ∑ b : Bool, ∑ b' : Bool,
      ((if RefinedNotions.IsImmediatelyClockwise o γ (j, b') (i, b) then 1 else 0) -
        (if RefinedNotions.IsImmediatelyClockwise o γ (i, b) (j, b') then 1 else 0)) :=
  RefinedNotions.skewAdjacency_eq_sum_isImmediatelyClockwise h hfin hγ i j

end

/-! ### Values on triangulated surfaces -/

/-- The ideal triangle, triangulated by itself. -/
def tri : IdealTriangulation (IdealRealization triSide) Unit (Fin 3) :=
  IdealTriangulation.ofSide triSide (by decide) (by unfold SideLeTwo; decide)

/-- The square, triangulated by its diagonal `0`. -/
def quad : IdealTriangulation (IdealRealization quadSide) (Fin 2) (Fin 5) :=
  IdealTriangulation.ofSide quadSide (by decide) (by unfold SideLeTwo; decide)

/-- The annulus with one marked point on each boundary circle, triangulated by two arcs. -/
def ann : IdealTriangulation (IdealRealization annSide) (Fin 2) (Fin 4) :=
  IdealTriangulation.ofSide annSide (by decide) (by unfold SideLeTwo; decide)

/-- The once-punctured torus, triangulated by three arcs. -/
def torus : IdealTriangulation (IdealRealization torusSide) (Fin 2) (Fin 3) :=
  IdealTriangulation.ofSide torusSide (by decide) (by unfold SideLeTwo; decide)

/-- The pentagon, triangulated by the two diagonals `5` and `6` from one vertex. -/
def pent : IdealTriangulation (IdealRealization pentSide) (Fin 3) (Fin 7) :=
  IdealTriangulation.ofSide pentSide (by decide) (by unfold SideLeTwo; decide)

/-- The once-punctured monogon, triangulated by one self-folded triangle. -/
def monogon : IdealTriangulation (IdealRealization monogonSide) Unit (Fin 2) :=
  IdealTriangulation.ofSide monogonSide (by decide) (by unfold SideLeTwo; decide)

/-- The once-punctured digon, triangulated by a loop around the puncture and the edge from its
base point to the puncture: the second puzzle piece of Fomin, Shapiro and Thurston. -/
def digon : IdealTriangulation (IdealRealization digonSide) (Fin 2) (Fin 4) :=
  IdealTriangulation.ofSide digonSide (by decide) (by unfold SideLeTwo; decide)

/-- The skew-adjacency matrix of the triangle: going counterclockwise around the triangle, each
side is followed by the next one, whose end is immediately clockwise of its own end at their
common vertex; the entry at the sides `0`, `1` is `1` and the entry at `1`, `0` is `-1`. -/
theorem skewAdjacency_tri : tri.skewAdjacency = !![0, 1, -1; -1, 0, 1; 1, -1, 0] := by
  decide

/-- The skew-adjacency matrix of the square: the diagonal `0` has the four sides of the square
as neighbours, with alternating signs, and each triangle gives one more pair of adjacent
sides. -/
theorem skewAdjacency_quad :
    quad.skewAdjacency =
      !![0, 1, -1, 1, -1; -1, 0, 1, 0, 0; 1, -1, 0, 0, 0; -1, 0, 0, 0, 1; 1, 0, 0, -1, 0] := by
  decide

local instance : Fact (SideLeTwo quadSide) := ⟨by unfold SideLeTwo; decide⟩

open scoped Manifold in
/-- **The sign comes from the orientation of the surface, not from the list of the sides.**  In
every triangulation of the oriented square by the four sides and the diagonal `0`, the entry at the
diagonal and the side `1` is `1`; with the opposite orientation of the square it is `-1`. -/
theorem skewAdjacency_quad_of_arcs {F : Type*} [Fintype F]
    {T : IdealTriangulation (IdealRealization quadSide) F (Fin 5)}
    (he : ∀ e, quad.edgeSet e = T.edgeSet e) :
    (T.IsSmooth (𝓡∂ 2) IdealRealization.orientation → T.skewAdjacency 0 1 = 1) ∧
      (T.IsSmooth (𝓡∂ 2) (-IdealRealization.orientation) → T.skewAdjacency 0 1 = -1) := by
  have hq : quad.IsSmooth (𝓡∂ 2) IdealRealization.orientation :=
    IdealTriangulationSmoothSanity.ofSide_isSmooth _
  have h1 : quad.skewAdjacency 0 1 = 1 := by
    rw [skewAdjacency_quad]
    rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← RefinedNotions.skewAdjacency_eq_of_isSmooth hq h he, h1]
  · rw [RefinedNotions.skewAdjacency_eq_neg_of_isSmooth_neg hq h he, Matrix.neg_apply, h1]

/-- In the annulus the two arcs are adjacent at both marked points, in the same sense: their
entries are `2` and `-2`, those of the Kronecker quiver. -/
theorem skewAdjacency_ann : ann.skewAdjacency 0 1 = 2 ∧ ann.skewAdjacency 1 0 = -2 := by
  decide

/-- The skew-adjacency matrix of the once-punctured torus is twice that of the triangle: the
Markov quiver. -/
theorem skewAdjacency_torus : torus.skewAdjacency = !![0, 2, -2; -2, 0, 2; 2, -2, 0] := by
  decide

/-- The rows of the two boundary circles of the annulus: the end of the arc `0` is immediately
clockwise of an end of each circle, and an end of each circle immediately clockwise of the end
of the arc `1`. -/
theorem skewAdjacency_ann_boundary :
    ann.skewAdjacency 2 = ![1, -1, 0, 0] ∧ ann.skewAdjacency 3 = ![1, -1, 0, 0] := by
  decide

/-- The two diagonals of the pentagon meet at one vertex, where the end of `5` is immediately
clockwise of the end of `6`: the part of the matrix at the diagonals is the exchange matrix of
type `A₂`. -/
theorem skewAdjacency_pent_diagonals :
    pent.skewAdjacency 6 5 = 1 ∧ pent.skewAdjacency 5 6 = -1 ∧
      pent.skewAdjacency 5 5 = 0 ∧ pent.skewAdjacency 6 6 = 0 := by
  decide

/-- In the once-punctured monogon the end of the folded edge at the marked point lies between
the two ends of the loop, one pair counting `1` and the other `-1`: the matrix vanishes. -/
theorem skewAdjacency_monogon : monogon.skewAdjacency = 0 := by
  decide

/-- **The punctured digon.**  The two sides `0`, `1` of the digon and the loop `2` form a
triangle and give the only non-zero entries: the edge `3` folded inside the loop has a zero row
and column. -/
theorem skewAdjacency_digon :
    digon.skewAdjacency = !![0, -1, 1, 0; 1, 0, -1, 0; -1, 1, 0, 0; 0, 0, 0, 0] := by
  decide

/-- The matrix of the punctured digon of Fomin, Shapiro and Thurston (Figure 9, second puzzle
piece), in which the folded edge has the row and the column of the loop, is another one, also
after a change of sign. -/
theorem skewAdjacency_digon_ne :
    digon.skewAdjacency ≠ -!![0, 1, -1, -1; -1, 0, 1, 1; 1, -1, 0, 0; 1, -1, 0, 0] := by
  decide

/-- The labelling of the twice-punctured monogon with boundary `0`, cut into the triangle with
sides `0, 3, 1`, read counterclockwise, and two self-folded triangles: the loop `1` around the
folded edge `2` and the loop `3` around the folded edge `4`. -/
def pieceSide : Fin 3 → Fin 3 → Fin 5 := ![![0, 3, 1], ![1, 2, 2], ![3, 4, 4]]

/-- The twice-punctured monogon cut by two loops, each around one puncture and the edge to it:
the third puzzle piece of Fomin, Shapiro and Thurston. -/
def piece : IdealTriangulation (IdealRealization pieceSide) (Fin 3) (Fin 5) :=
  IdealTriangulation.ofSide pieceSide (by decide) (by unfold SideLeTwo; decide)

/-- **The twice-punctured monogon** cut by two loops: the boundary and the loops form a
triangle, and the two folded edges have zero rows. -/
theorem skewAdjacency_piece :
    piece.skewAdjacency =
      !![0, -1, 0, 1, 0; 1, 0, 0, -1, 0; 0, 0, 0, 0, 0; -1, 1, 0, 0, 0; 0, 0, 0, 0, 0] := by
  decide

/-- A second triangulation of the twice-punctured monogon, with boundary `4`: the loop `0` goes
around one puncture and the folded edge `1`, and the edges `2` and `3` join the marked point to
the other puncture (Fomin, Shapiro and Thurston, Example 4.3, with the boundary added as the
last edge). -/
def radiiSide : Fin 3 → Fin 3 → Fin 5 := ![![4, 2, 3], ![0, 3, 2], ![0, 1, 1]]

/-- The labelling after the diagonal exchange of the edge `2` of `radiiSide`: the new edge `2`
is a loop around the edge `3`, which becomes folded. -/
def loopsSide : Fin 3 → Fin 3 → Fin 5 := ![![0, 2, 4], ![3, 3, 2], ![0, 1, 1]]

/-- The twice-punctured monogon cut by a loop and two edges to the other puncture. -/
def radii : IdealTriangulation (IdealRealization radiiSide) (Fin 3) (Fin 5) :=
  IdealTriangulation.ofSide radiiSide (by decide) (by unfold SideLeTwo; decide)

/-- The twice-punctured monogon cut by two loops, after the diagonal exchange. -/
def loops : IdealTriangulation (IdealRealization loopsSide) (Fin 3) (Fin 5) :=
  IdealTriangulation.ofSide loopsSide (by decide) (by unfold SideLeTwo; decide)

/-- The second labelling is the diagonal exchange of the first at the edge `2`, the side `1` of
the face `0` and the side `2` of the face `1`. -/
theorem loopsSide_eq_flipSide : loopsSide = flipSide radiiSide 0 1 1 2 := by
  decide

/-- Two ends alone at a puncture are each immediately clockwise of the other and cancel: the
edges `2` and `3` of the first triangulation of the twice-punctured monogon, which have two
corners between them there, have the entry `0`, while both meet the boundary `4`. -/
theorem skewAdjacency_radii :
    radii.skewAdjacency 2 3 = 0 ∧ radii.skewAdjacency 4 2 = 1 ∧
      radii.skewAdjacency 3 4 = 1 ∧ radii.skewAdjacency 0 2 = -1 := by
  decide

/-- With punctures the matrix need not mutate: the exchange that folds the edge `3` makes its
row zero. -/
theorem skewAdjacency_loops_ne_matrixMutation :
    loops.skewAdjacency ≠ Cluster.matrixMutation id radii.skewAdjacency 2 := by
  decide

/-! ### The signed adjacency matrix of Fomin, Shapiro and Thurston -/

section

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [DecidableEq E]
  (T : IdealTriangulation S F E)

/-- The entry at the arcs `i`, `j` is the negative of the entry of the skew-adjacency matrix at
the edges that stand for them. -/
theorem signedAdjacency_apply {i j : {e : E // ¬ T.IsBoundaryEdge e}} {e e' : E}
    (hi : enclosingEdges T.side i = {e}) (hj : enclosingEdges T.side j = {e'}) :
    T.signedAdjacency i j = -T.skewAdjacency e e' :=
  T.signedAdjacency_apply_of_enclosingEdges hi hj

/-- **Formula (4.1) of Fomin, Shapiro and Thurston.**  Let `e` stand for the arc `i` and `e'`
for the arc `j`.  The entry at `i`, `j` is a sum over the faces that are not self-folded, those
with three different sides: a corner of such a face adds `1` if `e'` comes right after `e` going
clockwise around the face, that is if `e` is the side `k + 1` and `e'` the side `k`, and `-1` if
it does so going counterclockwise.  The self-folded faces are left out of the sum. -/
theorem signedAdjacency_eq_sum {i j : {e : E // ¬ T.IsBoundaryEdge e}} {e e' : E}
    (hi : enclosingEdges T.side i = {e}) (hj : enclosingEdges T.side j = {e'}) :
    T.signedAdjacency i j = ∑ f with Function.Injective (T.side f), ∑ k : Fin 3,
      ((if T.side f (k + 1) = e ∧ T.side f k = e' then 1 else 0) -
        (if T.side f k = e ∧ T.side f (k + 1) = e' then 1 else 0)) := by
  have key : ∀ a b c : E, a = b ∨ b = c ∨ c = a →
      ((if b = e ∧ a = e' then (1 : ℤ) else 0) - (if a = e ∧ b = e' then 1 else 0)) +
        ((if c = e ∧ b = e' then 1 else 0) - (if b = e ∧ c = e' then 1 else 0)) +
        ((if a = e ∧ c = e' then 1 else 0) - (if c = e ∧ a = e' then 1 else 0)) = 0 := by
    rintro a b c (rfl | rfl | rfl) <;> split_ifs <;> omega
  have h0 : ∀ f, ¬ Function.Injective (T.side f) → ∑ k : Fin 3,
      ((if T.side f (k + 1) = e ∧ T.side f k = e' then (1 : ℤ) else 0) -
        (if T.side f k = e ∧ T.side f (k + 1) = e' then 1 else 0)) = 0 := by
    intro f hf
    have h1 : T.side f 0 = T.side f 1 ∨ T.side f 1 = T.side f 2 ∨ T.side f 2 = T.side f 0 := by
      by_contra h
      rw [not_or, not_or] at h
      refine hf (injective_of_forall_ne_add_one fun k => ?_)
      fin_cases k
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    have h2 := key _ _ _ h1
    rw [Fin.sum_univ_three]
    exact h2
  rw [signedAdjacency_apply T hi hj, skewAdjacency_idealTriangulation, Finset.sum_filter]
  simp only [skewAdjacency, Matrix.of_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h3 : ∀ k : Fin 3, -((if T.side f k = e ∧ T.side f (k + 1) = e' then (1 : ℤ) else 0) -
      (if T.side f k = e' ∧ T.side f (k + 1) = e then 1 else 0)) =
      (if T.side f (k + 1) = e ∧ T.side f k = e' then 1 else 0) -
        (if T.side f k = e ∧ T.side f (k + 1) = e' then 1 else 0) := by
    intro k
    have h4 : (T.side f k = e' ∧ T.side f (k + 1) = e) ↔
        (T.side f (k + 1) = e ∧ T.side f k = e') := and_comm
    simp only [neg_sub, h4]
  rw [Finset.sum_congr rfl fun k _ => h3 k]
  split_ifs with hf
  · rfl
  · exact h0 f hf

/-- The signed adjacency matrix is skew-symmetric. -/
theorem signedAdjacency_skew (i j : {e : E // ¬ T.IsBoundaryEdge e}) :
    T.signedAdjacency j i = -T.signedAdjacency i j := by
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 (T.card_enclosingEdges (i : E))
  obtain ⟨e', he'⟩ := Finset.card_eq_one.1 (T.card_enclosingEdges (j : E))
  rw [signedAdjacency_apply T he he', signedAdjacency_apply T he' he]
  exact congrArg Neg.neg (skewAdjacency_idealTriangulation_skew T e' e)

/-- The entries of the signed adjacency matrix are `0`, `±1` or `±2`. -/
theorem abs_signedAdjacency_le_two (i j : {e : E // ¬ T.IsBoundaryEdge e}) :
    |T.signedAdjacency i j| ≤ 2 := by
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 (T.card_enclosingEdges (i : E))
  obtain ⟨e', he'⟩ := Finset.card_eq_one.1 (T.card_enclosingEdges (j : E))
  rw [signedAdjacency_apply T he he', abs_neg]
  exact abs_skewAdjacency_idealTriangulation_le_two T e e'

/-- Without self-folded faces the signed adjacency matrix is the negative of the skew-adjacency
matrix at the arcs. -/
theorem signedAdjacency_eq_neg (h : ∀ f, Function.Injective (T.side f)) :
    T.signedAdjacency = -T.skewAdjacency.submatrix Subtype.val Subtype.val := by
  ext i j
  exact signedAdjacency_apply T (enclosingEdges_eq_singleton_of_injective h _)
    (enclosingEdges_eq_singleton_of_injective h _)

/-- **Without self-folded faces** every arc stands for itself, and the entry at the arcs `i`,
`j` is the number of corners of faces at which `j` comes right after `i` going clockwise, minus
the number of corners at which it does so going counterclockwise. -/
theorem signedAdjacency_eq_sum_of_injective (h : ∀ f, Function.Injective (T.side f))
    (i j : {e : E // ¬ T.IsBoundaryEdge e}) :
    T.signedAdjacency i j = ∑ f, ∑ k : Fin 3,
      ((if T.side f (k + 1) = i ∧ T.side f k = j then 1 else 0) -
        (if T.side f k = i ∧ T.side f (k + 1) = j then 1 else 0)) := by
  rw [signedAdjacency_apply T (enclosingEdges_eq_singleton_of_injective h _)
    (enclosingEdges_eq_singleton_of_injective h _), skewAdjacency_idealTriangulation]
  simp only [skewAdjacency, Matrix.of_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => ?_
  have h4 : (T.side f k = (j : E) ∧ T.side f (k + 1) = (i : E)) ↔
      (T.side f (k + 1) = (i : E) ∧ T.side f k = (j : E)) := and_comm
  simp only [neg_sub, h4]

/-- **The row of a folded arc is the row of the loop around it**: if the sides `k` and `k + 1`
of a face lie on one arc and the third side of the face is an arc too, the two arcs have the
same row. -/
theorem signedAdjacency_folded_row {f : F} {k : Fin 3} (h : T.side f k = T.side f (k + 1))
    (hi : ¬ T.IsBoundaryEdge (T.side f k)) (hl : ¬ T.IsBoundaryEdge (T.side f (k + 2)))
    (j : {e : E // ¬ T.IsBoundaryEdge e}) :
    T.signedAdjacency ⟨T.side f k, hi⟩ j = T.signedAdjacency ⟨T.side f (k + 2), hl⟩ j := by
  obtain ⟨e', he'⟩ := Finset.card_eq_one.1 (T.card_enclosingEdges (j : E))
  rw [signedAdjacency_apply T (e := T.side f (k + 2)) (T.enclosingEdges_of_side_eq h) he',
    signedAdjacency_apply T (e := T.side f (k + 2)) (T.enclosingEdges_side_add_two h) he']

end

/-- **The corners in the universal cover.**  Let `L`, a triangulation on the Farey set of the
cusps, be a lift of the triangulation `T` of a surface.  The entry at the arcs `i`, `j` is the
entry of the adjacency matrix of `L` at the edges that stand for them. -/
theorem signedAdjacency_eq_adjacency {S E G C ι : Type*} [TopologicalSpace S] [TopologicalSpace E]
    [Group G] [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
    {p : E → S} {cusp : C → Filter E} [DecidableEq ι] (L : FareySet.IdealTriangulation G p cusp ι)
    {n : ℕ} (T : IdealTriangulation S (Fin n) ι)
    (h : FareySet.IdealTriangulation.LiesOver G L.label T.side)
    {i j : {e : ι // ¬ T.IsBoundaryEdge e}} {e e' : ι}
    (hi : enclosingEdges T.side i = {e}) (hj : enclosingEdges T.side j = {e'}) :
    T.signedAdjacency i j = L.adjacency e e' := by
  rw [T.signedAdjacency_apply_of_enclosingEdges hi hj, T.skewAdjacency_eq, h.skewAdjacency_eq,
    neg_neg]

/-- The two diagonals of the pentagon are not boundary edges. -/
theorem pent_not_isBoundaryEdge : ¬ pent.IsBoundaryEdge 5 ∧ ¬ pent.IsBoundaryEdge 6 := by
  have key : (¬ ∃! p : Fin 3 × Fin 3, pentSide p.1 p.2 = 5) ∧
      ¬ ∃! p : Fin 3 × Fin 3, pentSide p.1 p.2 = 6 := by
    unfold ExistsUnique
    decide
  exact key

/-- In the pentagon the two diagonals are sides of the middle triangle, and going clockwise
around it the diagonal `6` comes right after the diagonal `5`: the entry at `5`, `6` is `1`,
where the skew-adjacency matrix has `-1`. -/
theorem signedAdjacency_pent :
    pent.signedAdjacency ⟨5, pent_not_isBoundaryEdge.1⟩ ⟨6, pent_not_isBoundaryEdge.2⟩ = 1 ∧
      pent.signedAdjacency ⟨6, pent_not_isBoundaryEdge.2⟩ ⟨5, pent_not_isBoundaryEdge.1⟩ = -1 ∧
      pent.skewAdjacency 5 6 = -1 := by
  have key : (-∑ e ∈ enclosingEdges pentSide 5, ∑ e' ∈ enclosingEdges pentSide 6,
        pent.skewAdjacency e e') = 1 ∧
      (-∑ e ∈ enclosingEdges pentSide 6, ∑ e' ∈ enclosingEdges pentSide 5,
        pent.skewAdjacency e e') = -1 ∧ pent.skewAdjacency 5 6 = -1 := by decide
  exact key

/-- No edge of the once-punctured torus is a boundary edge: its three edges are arcs. -/
theorem torus_not_isBoundaryEdge (e : Fin 3) : ¬ torus.IsBoundaryEdge e := by
  have key : ∀ e : Fin 3, ¬ ∃! p : Fin 2 × Fin 3, torusSide p.1 p.2 = e := by
    unfold ExistsUnique
    decide
  exact key e

/-- The signed adjacency matrix of the once-punctured torus: the Markov quiver, with the sign
opposite to that of the skew-adjacency matrix. -/
theorem signedAdjacency_torus :
    (Matrix.of fun i j : Fin 3 =>
        torus.signedAdjacency ⟨i, torus_not_isBoundaryEdge i⟩ ⟨j, torus_not_isBoundaryEdge j⟩) =
      !![0, -2, 2; 2, 0, -2; -2, 2, 0] := by
  have key : (Matrix.of fun i j : Fin 3 => -∑ e ∈ enclosingEdges torusSide i,
      ∑ e' ∈ enclosingEdges torusSide j, torus.skewAdjacency e e') =
      !![0, -2, 2; 2, 0, -2; -2, 2, 0] := by decide
  exact key

/-- The four edges `0, 1, 2, 3` of the first triangulation of the twice-punctured monogon are
its arcs: the fifth edge is the boundary. -/
theorem radii_not_isBoundaryEdge (i : Fin 4) : ¬ radii.IsBoundaryEdge i.castSucc := by
  have key : ∀ i : Fin 4, ¬ ∃! p : Fin 3 × Fin 3, radiiSide p.1 p.2 = i.castSucc := by
    unfold ExistsUnique
    decide
  exact key i

/-- The four edges `0, 1, 2, 3` of the second triangulation of the twice-punctured monogon are
its arcs. -/
theorem loops_not_isBoundaryEdge (i : Fin 4) : ¬ loops.IsBoundaryEdge i.castSucc := by
  have key : ∀ i : Fin 4, ¬ ∃! p : Fin 3 × Fin 3, loopsSide p.1 p.2 = i.castSucc := by
    unfold ExistsUnique
    decide
  exact key i

/-- **Example 4.3 of Fomin, Shapiro and Thurston**: the signed adjacency matrices of the two
triangulations of the twice-punctured monogon are the two matrices of their Figure 10, the arcs
`0, 1, 2, 3` being their arcs `1, 2, 3, 4`. -/
theorem signedAdjacency_radii_loops :
    (Matrix.of fun i j : Fin 4 => radii.signedAdjacency ⟨i.castSucc, radii_not_isBoundaryEdge i⟩
        ⟨j.castSucc, radii_not_isBoundaryEdge j⟩) =
        !![0, 0, 1, -1; 0, 0, 1, -1; -1, -1, 0, 0; 1, 1, 0, 0] ∧
      (Matrix.of fun i j : Fin 4 => loops.signedAdjacency ⟨i.castSucc, loops_not_isBoundaryEdge i⟩
        ⟨j.castSucc, loops_not_isBoundaryEdge j⟩) =
        !![0, 0, -1, -1; 0, 0, -1, -1; 1, 1, 0, 0; 1, 1, 0, 0] := by
  have key : (Matrix.of fun i j : Fin 4 => -∑ e ∈ enclosingEdges radiiSide i.castSucc,
        ∑ e' ∈ enclosingEdges radiiSide j.castSucc, radii.skewAdjacency e e') =
        !![0, 0, 1, -1; 0, 0, 1, -1; -1, -1, 0, 0; 1, 1, 0, 0] ∧
      (Matrix.of fun i j : Fin 4 => -∑ e ∈ enclosingEdges loopsSide i.castSucc,
        ∑ e' ∈ enclosingEdges loopsSide j.castSucc, loops.skewAdjacency e e') =
        !![0, 0, -1, -1; 0, 0, -1, -1; 1, 1, 0, 0; 1, 1, 0, 0] := by decide
  exact key

/-- **A flip is a mutation** for the signed adjacency matrix too: the second matrix of
Example 4.3 is the mutation of the first at the arc `2`, the arc that is exchanged. -/
theorem signedAdjacency_loops_eq_matrixMutation :
    (Matrix.of fun i j : Fin 4 => loops.signedAdjacency ⟨i.castSucc, loops_not_isBoundaryEdge i⟩
        ⟨j.castSucc, loops_not_isBoundaryEdge j⟩) =
      Cluster.matrixMutation id (Matrix.of fun i j : Fin 4 =>
        radii.signedAdjacency ⟨i.castSucc, radii_not_isBoundaryEdge i⟩
          ⟨j.castSucc, radii_not_isBoundaryEdge j⟩) 2 := by
  have key : (Matrix.of fun i j : Fin 4 => -∑ e ∈ enclosingEdges loopsSide i.castSucc,
        ∑ e' ∈ enclosingEdges loopsSide j.castSucc, loops.skewAdjacency e e') =
      Cluster.matrixMutation id
        (Matrix.of fun i j : Fin 4 => -∑ e ∈ enclosingEdges radiiSide i.castSucc,
          ∑ e' ∈ enclosingEdges radiiSide j.castSucc, radii.skewAdjacency e e') 2 := by decide
  exact key

end SkewAdjacencySanity

end Surface
