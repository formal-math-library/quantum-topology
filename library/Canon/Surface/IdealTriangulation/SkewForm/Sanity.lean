/-
Tests for `Surface.IdealTriangulation.skewAdjacencyForm`.
-/
import Canon.Surface.IdealTriangulation.SkewForm
import Canon.Surface.IdealTriangulation.SkewAdjacency.Sanity

/-!
# Tests for the skew-adjacency form

The form is the sum of the products of the entries of the skew-adjacency matrix with the
coordinates of its two arguments; its values on the basis vectors are the entries; it is
skew-symmetric and vanishes on the diagonal.  Values: the triangle, where the form is the
oriented area form of three cyclically ordered sides; the once-punctured torus; the annulus;
the self-folded triangle, where it vanishes.  The form of the triangle is neither symmetric nor
zero, and the form is degenerate: the vector with all coordinates
`1` pairs to zero with everything.  At a self-folded triangle the basis
vector of the folded side pairs to zero with every basis vector.
-/

namespace Surface

namespace SkewAdjacencyFormSanity

section

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
  (T : IdealTriangulation S F E)

/-- The formula of the source: the form is the double sum of the entries of the skew-adjacency
matrix times the coordinates of the two vectors. -/
theorem skewAdjacencyForm_apply (α β : E → ℤ) :
    T.skewAdjacencyForm α β = ∑ i, ∑ j, T.skewAdjacency i j * α i * β j := by
  rw [IdealTriangulation.skewAdjacencyForm, Matrix.toBilin'_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- On the basis vectors of two edges the form is the entry of the skew-adjacency matrix: the
form gives the matrix back. -/
theorem skewAdjacencyForm_single (i j : E) :
    T.skewAdjacencyForm (Pi.single i 1) (Pi.single j 1) = T.skewAdjacency i j := by
  rw [IdealTriangulation.skewAdjacencyForm, Matrix.toBilin'_single]

/-- The form is skew-symmetric. -/
theorem skewAdjacencyForm_skew (α β : E → ℤ) :
    T.skewAdjacencyForm α β = -T.skewAdjacencyForm β α := by
  rw [skewAdjacencyForm_apply, skewAdjacencyForm_apply, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : T.skewAdjacency i j = -T.skewAdjacency j i :=
    SkewAdjacencySanity.skewAdjacency_idealTriangulation_skew T i j
  rw [h]
  ring

/-- The form vanishes on the diagonal. -/
theorem skewAdjacencyForm_self (α : E → ℤ) : T.skewAdjacencyForm α α = 0 := by
  have h := skewAdjacencyForm_skew T α α
  omega

/-- The vector with all coordinates `1` lies in the kernel of the
form: every column of the skew-adjacency matrix sums to zero. -/
theorem skewAdjacencyForm_one_left (β : E → ℤ) :
    T.skewAdjacencyForm 1 β = 0 := by
  rw [skewAdjacencyForm_apply, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h := SkewAdjacencySanity.sum_skewAdjacency_idealTriangulation T j
  calc ∑ i, T.skewAdjacency i j * (1 : E → ℤ) i * β j
      = (∑ i, T.skewAdjacency i j) * β j := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by simp
    _ = 0 := by rw [h, zero_mul]

/-- At a self-folded triangle, which has a puncture inside, the basis vector of the folded side
pairs to zero with every basis vector. -/
theorem skewAdjacencyForm_single_folded {f : F} {k : Fin 3} (h : T.side f k = T.side f (k + 1))
    (j : E) : T.skewAdjacencyForm (Pi.single (T.side f k) 1) (Pi.single j 1) = 0 := by
  rw [skewAdjacencyForm_single]
  exact SkewAdjacencySanity.skewAdjacency_folded_row_eq_zero T h j

end

/-- The ideal triangle, triangulated by itself: the side `k` lies on the edge `k`. -/
def tri : IdealTriangulation (IdealRealization fun (_ : Unit) (k : Fin 3) => k) Unit (Fin 3) :=
  IdealTriangulation.ofSide _ (by decide) (by unfold SideLeTwo; decide)

/-- The annulus with one marked point on each boundary circle, triangulated by the two arcs `0`
and `1`; the edges `2` and `3` are the boundary circles. -/
def ann :
    IdealTriangulation (IdealRealization (![![2, 0, 1], ![1, 3, 0]] : Fin 2 → Fin 3 → Fin 4))
      (Fin 2) (Fin 4) :=
  IdealTriangulation.ofSide _ (by decide) (by unfold SideLeTwo; decide)

/-- The once-punctured torus, triangulated by three arcs: two triangles with the same three
sides. -/
def torus :
    IdealTriangulation (IdealRealization fun (_ : Fin 2) (k : Fin 3) => k) (Fin 2) (Fin 3) :=
  IdealTriangulation.ofSide _ (by decide) (by unfold SideLeTwo; decide)

/-- The once-punctured monogon, triangulated by one self-folded triangle: the sides `1` and `2`
of the triangle are glued along the edge `1`. -/
def monogon :
    IdealTriangulation (IdealRealization fun _ : Unit => (![0, 1, 1] : Fin 3 → Fin 2)) Unit
      (Fin 2) :=
  IdealTriangulation.ofSide _ (by decide) (by unfold SideLeTwo; decide)

/-- The form of the triangle: for the sides `0, 1, 2` read counterclockwise it is the sum of the
three `2 × 2` minors of the two vectors taken in cyclic order. -/
theorem skewAdjacencyForm_tri (α β : Fin 3 → ℤ) :
    tri.skewAdjacencyForm α β =
      (α 0 * β 1 - α 1 * β 0) + (α 1 * β 2 - α 2 * β 1) + (α 2 * β 0 - α 0 * β 2) := by
  have h : tri.skewAdjacency = !![0, 1, -1; -1, 0, 1; 1, -1, 0] := by decide
  rw [skewAdjacencyForm_apply, h]
  simp [Fin.sum_univ_three]
  ring

/-- In the triangle the side `1` follows the side `0` counterclockwise, so its end is the next
one clockwise at their common vertex: the form is `1` on this pair of sides, and `-1` on the
pair in the other order. -/
theorem skewAdjacencyForm_tri_zero_one :
    tri.skewAdjacencyForm (Pi.single 0 1) (Pi.single 1 1) = 1 ∧
      tri.skewAdjacencyForm (Pi.single 1 1) (Pi.single 0 1) = -1 := by
  rw [skewAdjacencyForm_single, skewAdjacencyForm_single]
  decide

/-- A value on vectors that are not basis vectors: twice the side `0` paired with the side `1`
plus three times the side `2` gives `2 * 1 + 2 * 3 * (-1) = -4`. -/
theorem skewAdjacencyForm_tri_value :
    tri.skewAdjacencyForm ![2, 0, 0] ![0, 1, 3] = -4 := by
  rw [skewAdjacencyForm_tri]
  simp

/-- The form of the triangle is not symmetric. -/
theorem skewAdjacencyForm_tri_not_symmetric :
    ¬ ∀ α β : Fin 3 → ℤ, tri.skewAdjacencyForm α β = tri.skewAdjacencyForm β α := by
  intro h
  have h1 := h (Pi.single 0 1) (Pi.single 1 1)
  rw [skewAdjacencyForm_tri_zero_one.1, skewAdjacencyForm_tri_zero_one.2] at h1
  omega

/-- The form of the triangle is not zero. -/
theorem skewAdjacencyForm_tri_ne_zero : tri.skewAdjacencyForm ≠ 0 := by
  intro h
  have h1 := skewAdjacencyForm_tri_zero_one.1
  rw [h] at h1
  simp at h1

/-- In the once-punctured torus each pair of edges is adjacent at two corners, in the same
sense: the form is twice that of the triangle. -/
theorem skewAdjacencyForm_torus (α β : Fin 3 → ℤ) :
    torus.skewAdjacencyForm α β =
      2 * ((α 0 * β 1 - α 1 * β 0) + (α 1 * β 2 - α 2 * β 1) + (α 2 * β 0 - α 0 * β 2)) := by
  have h : torus.skewAdjacency = !![0, 2, -2; -2, 0, 2; 2, -2, 0] := by decide
  rw [skewAdjacencyForm_apply, h]
  simp [Fin.sum_univ_three]
  ring

/-- In the annulus the two arcs are adjacent at both marked points, in the same sense: they
pair to `2`. -/
theorem skewAdjacencyForm_ann :
    ann.skewAdjacencyForm (Pi.single 0 1) (Pi.single 1 1) = 2 := by
  rw [skewAdjacencyForm_single]
  decide

/-- In the self-folded triangle of the once-punctured monogon the two corners at the ends of
the loop cancel: the form vanishes. -/
theorem skewAdjacencyForm_monogon : monogon.skewAdjacencyForm = 0 := by
  have h : monogon.skewAdjacency = 0 := by decide
  rw [IdealTriangulation.skewAdjacencyForm, h, map_zero]

end SkewAdjacencyFormSanity

end Surface
