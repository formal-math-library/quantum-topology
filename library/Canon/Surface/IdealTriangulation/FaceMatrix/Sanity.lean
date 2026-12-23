/-
Tests for `Surface.IdealTriangulation.faceMatrix`.
-/
import Canon.Surface.IdealTriangulation.FaceMatrix
import Canon.Surface.IdealTriangulation.SkewAdjacency.Sanity

/-!
# Tests for the face matrix

The matrix of one face: it is zero for a self-folded face; for a face with three different
sides its entries on the sides are those of the matrix with rows `(0, 1, -1)`, `(-1, 0, 1)`,
`(1, -1, 0)`, and the entries outside the sides vanish.  The face matrix: its entry is the sum
of the entries of the faces, it is antisymmetric with zero diagonal, it is the signed count of
corners of all the faces and so the skew-adjacency matrix of
the triangulation.  Values: the triangle, the once-punctured torus, where two faces add
up, the annulus, the self-folded triangle of the once-punctured monogon, and the punctured
digon, where the folded edge has a zero row.  The face matrix of the triangle is neither zero nor symmetric.
-/

namespace Surface

namespace FaceMatrixSanity

section

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [DecidableEq E]
  (T : IdealTriangulation S F E)

/-- The signed count of corners of one triangle whose sides are not three different edges
vanishes: the two corners at the ends of the repeated edge cancel. -/
theorem skewAdjacency_unit_of_not_injective {g : Fin 3 → E} (hg : ¬ Function.Injective g) :
    Surface.skewAdjacency (fun _ : Unit => g) = 0 := by
  have hadj : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ a = b + 1 := by decide
  have hex : ∃ k, g k = g (k + 1) := by
    by_contra hne
    refine hg fun a b hab => ?_
    by_contra hab'
    rcases hadj a b hab' with rfl | rfl
    · exact hne ⟨a, hab⟩
    · exact hne ⟨b, hab.symm⟩
  obtain ⟨k, hk⟩ := hex
  ext i j
  simp only [Surface.skewAdjacency, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton,
    Matrix.zero_apply]
  have hsum : ∀ (k : Fin 3) (φ : Fin 3 → ℤ), ∑ m, φ m = φ k + φ (k + 1) + φ (k + 2) := by
    intro k φ
    rw [Fin.sum_univ_three]
    fin_cases k <;> simp <;> ring
  have h3 : ∀ k : Fin 3, k + 2 + 1 = k := by decide
  have h2 : ∀ k : Fin 3, k + 1 + 1 = k + 2 := by decide
  have hswap : ∀ (p q : Prop) [Decidable p] [Decidable q],
      (if p ∧ q then (1 : ℤ) else 0) = if q ∧ p then 1 else 0 := by
    intro p q _ _
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  rw [hsum k]
  simp only [h3, h2, ← hk]
  rw [hswap (g k = j) (g k = i), hswap (g (k + 2) = i) (g k = j),
    hswap (g (k + 2) = j) (g k = i)]
  ring

/-- A self-folded face, one with two sides on the same edge, has the zero matrix. -/
theorem faceMatrixAt_of_not_injective (f : F) (hf : ¬ Function.Injective (T.side f)) :
    T.faceMatrixAt f = 0 := by
  rw [IdealTriangulation.faceMatrixAt, if_neg hf]

/-- The entries of the matrix of a face with three different sides, as a signed count over
its three corners. -/
theorem faceMatrixAt_apply (f : F) (hf : Function.Injective (T.side f)) (i j : E) :
    T.faceMatrixAt f i j = ∑ k : Fin 3,
      ((if T.side f k = i ∧ T.side f (k + 1) = j then 1 else 0) -
        (if T.side f k = j ∧ T.side f (k + 1) = i then 1 else 0)) := by
  rw [IdealTriangulation.faceMatrixAt, if_pos hf]
  simp only [Surface.skewAdjacency, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton]

/-- In a face with three different sides the entry at a side and the side that follows it
counterclockwise is `1`: `Q_τ(a, b) = Q_τ(b, c) = Q_τ(c, a) = 1`. -/
theorem faceMatrixAt_side_succ (f : F) (hf : Function.Injective (T.side f)) (k : Fin 3) :
    T.faceMatrixAt f (T.side f k) (T.side f (k + 1)) = 1 := by
  rw [faceMatrixAt_apply T f hf]
  simp only [hf.eq_iff]
  revert k
  decide

/-- In a face with three different sides the entry at a side and the side that precedes it
counterclockwise is `-1`: `Q_τ(b, a) = Q_τ(c, b) = Q_τ(a, c) = -1`. -/
theorem faceMatrixAt_succ_side (f : F) (hf : Function.Injective (T.side f)) (k : Fin 3) :
    T.faceMatrixAt f (T.side f (k + 1)) (T.side f k) = -1 := by
  rw [faceMatrixAt_apply T f hf]
  simp only [hf.eq_iff]
  revert k
  decide

/-- The diagonal entries of the matrix of a face vanish. -/
theorem faceMatrixAt_self (f : F) (i : E) : T.faceMatrixAt f i i = 0 := by
  by_cases hf : Function.Injective (T.side f)
  · rw [faceMatrixAt_apply T f hf]
    simp
  · rw [faceMatrixAt_of_not_injective T f hf, Matrix.zero_apply]

/-- The entry of the matrix of a face vanishes when the row is not a side of the face. -/
theorem faceMatrixAt_eq_zero_left (f : F) (i j : E) (hi : ∀ k, T.side f k ≠ i) :
    T.faceMatrixAt f i j = 0 := by
  by_cases hf : Function.Injective (T.side f)
  · rw [faceMatrixAt_apply T f hf]
    simp [hi]
  · rw [faceMatrixAt_of_not_injective T f hf, Matrix.zero_apply]

/-- The entry of the matrix of a face vanishes when the column is not a side of the face. -/
theorem faceMatrixAt_eq_zero_right (f : F) (i j : E) (hj : ∀ k, T.side f k ≠ j) :
    T.faceMatrixAt f i j = 0 := by
  by_cases hf : Function.Injective (T.side f)
  · rw [faceMatrixAt_apply T f hf]
    simp [hj]
  · rw [faceMatrixAt_of_not_injective T f hf, Matrix.zero_apply]

/-- The matrix of a face is antisymmetric. -/
theorem faceMatrixAt_skew (f : F) (i j : E) : T.faceMatrixAt f i j = -T.faceMatrixAt f j i := by
  by_cases hf : Function.Injective (T.side f)
  · rw [faceMatrixAt_apply T f hf, faceMatrixAt_apply T f hf, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  · rw [faceMatrixAt_of_not_injective T f hf, Matrix.zero_apply, Matrix.zero_apply, neg_zero]

/-- The matrix of any face, self-folded or not, is the signed count of corners of this one
triangle. -/
theorem faceMatrixAt_eq_skewAdjacency (f : F) :
    T.faceMatrixAt f = Surface.skewAdjacency fun _ : Unit => T.side f := by
  by_cases hf : Function.Injective (T.side f)
  · rw [IdealTriangulation.faceMatrixAt, if_pos hf]
  · rw [faceMatrixAt_of_not_injective T f hf, skewAdjacency_unit_of_not_injective hf]

variable [Fintype F]

/-- An entry of the face matrix is the sum of the entries of the matrices of the faces. -/
theorem faceMatrix_apply (i j : E) : T.faceMatrix i j = ∑ f, T.faceMatrixAt f i j := by
  rw [IdealTriangulation.faceMatrix, Matrix.sum_apply]

/-- The face matrix is antisymmetric. -/
theorem faceMatrix_skew (i j : E) : T.faceMatrix i j = -T.faceMatrix j i := by
  rw [faceMatrix_apply, faceMatrix_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun f _ => faceMatrixAt_skew T f i j

/-- The diagonal of the face matrix vanishes. -/
theorem faceMatrix_self (i : E) : T.faceMatrix i i = 0 := by
  rw [faceMatrix_apply]
  exact Finset.sum_eq_zero fun f _ => faceMatrixAt_self T f i

/-- The face matrix is the signed count of the corners of all the faces: the corners of a
self-folded face cancel in the count, and such a face has the zero matrix. -/
theorem faceMatrix_eq_cornerCount : T.faceMatrix = Surface.skewAdjacency T.side := by
  ext i j
  rw [faceMatrix_apply]
  simp only [Surface.skewAdjacency, Matrix.of_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [faceMatrixAt_eq_skewAdjacency]
  simp only [Surface.skewAdjacency, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton]

/-- **The face matrix is the skew-adjacency matrix**: the count by faces and the count by ends
agree, as the corners of a self-folded face cancel. -/
theorem faceMatrix_eq_skewAdjacency : T.faceMatrix = T.skewAdjacency :=
  faceMatrix_eq_cornerCount T

/-- An entry of the face matrix vanishes when the two edges are not sides of a common face. -/
theorem faceMatrix_eq_zero (i j : E)
    (h : ∀ f, (∀ k, T.side f k ≠ i) ∨ ∀ k, T.side f k ≠ j) : T.faceMatrix i j = 0 := by
  rw [faceMatrix_apply]
  refine Finset.sum_eq_zero fun f _ => ?_
  rcases h f with hi | hj
  · exact faceMatrixAt_eq_zero_left T f i j hi
  · exact faceMatrixAt_eq_zero_right T f i j hj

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

/-- The face matrix of the triangle with sides `0, 1, 2` in counterclockwise order is the matrix
of the source with rows `(0, 1, -1)`, `(-1, 0, 1)`, `(1, -1, 0)`. -/
theorem faceMatrix_tri : tri.faceMatrix = !![0, 1, -1; -1, 0, 1; 1, -1, 0] := by
  decide

/-- In the triangle the entry at the sides `0`, `1` is `1` and the entry at `1`, `0` is `-1`:
the side `1` follows the side `0` counterclockwise. -/
theorem faceMatrix_tri_zero_one : tri.faceMatrix 0 1 = 1 ∧ tri.faceMatrix 1 0 = -1 := by
  decide

/-- The once-punctured torus has two faces with the same three sides in the same cyclic order:
their matrices add up, and the entries are `±2`. -/
theorem faceMatrix_torus : torus.faceMatrix = !![0, 2, -2; -2, 0, 2; 2, -2, 0] := by
  decide

/-- In the annulus the two arcs are consecutive sides of both faces, in the same sense, and
the two boundary circles are sides of different faces. -/
theorem faceMatrix_ann : ann.faceMatrix 0 1 = 2 ∧ ann.faceMatrix 1 0 = -2 ∧
    ann.faceMatrix 2 3 = 0 := by
  decide

/-- The only face of the once-punctured monogon is self-folded, so the face matrix is zero. -/
theorem faceMatrix_monogon : monogon.faceMatrix = 0 := by
  decide

/-- The once-punctured digon with sides `0` and `1`, cut by the loop `2` around the puncture and
the edge `3` from its base point to the puncture; the triangle with sides `0, 2, 1` is read
counterclockwise and the second triangle is folded along `3`. -/
def digon :
    IdealTriangulation (IdealRealization (![![0, 2, 1], ![2, 3, 3]] : Fin 2 → Fin 3 → Fin 4))
      (Fin 2) (Fin 4) :=
  IdealTriangulation.ofSide _ (by decide) (by unfold SideLeTwo; decide)

/-- In the punctured digon the self-folded face adds nothing: the face matrix is that of the
triangle with sides `0, 2, 1`, and the folded edge `3` has a zero row. -/
theorem faceMatrix_digon :
    digon.faceMatrix = !![0, -1, 1, 0; 1, 0, -1, 0; -1, 1, 0, 0; 0, 0, 0, 0] := by
  decide

/-- The face of the once-punctured monogon is self-folded and the face of the triangle is
not. -/
theorem injective_side_tri_monogon :
    Function.Injective (tri.side ()) ∧ ¬ Function.Injective (monogon.side ()) := by
  decide

/-- The face matrix of the triangle is not zero. -/
theorem faceMatrix_tri_ne_zero : tri.faceMatrix ≠ 0 := by
  decide

/-- The face matrix of the triangle is not symmetric. -/
theorem faceMatrix_tri_not_symmetric : tri.faceMatrix.transpose ≠ tri.faceMatrix := by
  decide

end FaceMatrixSanity

end Surface
