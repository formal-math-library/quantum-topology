/-
Tests for `Surface.IdealTriangulation.spikeForm`.
-/
import Canon.Surface.IdealTriangulation.SpikeForm
import Canon.Surface.IdealTriangulation.EdgeForm
import Canon.Surface.IdealTriangulation.SkewForm
import Canon.Surface.PuncturedTriangulation.Witnesses.Tetrahedron
import Canon.Skein.ChekhovFock
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Lemmas.Surface.EdgeForm
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.IdealTriangulation.SkewAdjacency
import Canon.Lemmas.Surface.PuncturedTorusTriangulation
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the spike-counting form

* The count: `a i j` is the number of corners `(f, k)` of the faces with the side `k + 1` on `i`
  and the side `k` on `j`; it is at most `2`, every face has three spikes, and on a surface
  without boundary there are `2 n` spikes for `n` edges.
* The matrix: `σ i j = a i j - a j i`; it is antisymmetric, its entries lie between `-2` and
  `2`, and its columns sum to zero.
* The form: its matrix is `Σ`, so that `σ x y` is the sum of `x i * σ i j * y j` and its values
  on the basis vectors are `a i j - a j i`, between `-2` and `2`; it is antisymmetric and the
  vector with all coordinates `1` lies in its kernel.
* The orientation: the mirror image of a triangulation, which has the same edges and the
  opposite orientation, has the opposite form.
* Other forms of the same datum: the form is the edge form `Surface.edgeForm` of the side
  labelling, the exponent form of the Chekhov–Fock algebra, whose generators satisfy
  `X i * X j = q ^ (2 * σ i j) • (X j * X i)`; the matrix is the negative of the signed count of
  corners `Surface.skewAdjacency`, and the form is the negative
  of the skew-adjacency form of the triangulation.
* Values on surfaces of the kind of the source: the torus `Circle × Circle` without a point,
  cut by the meridian, the longitude and the diagonal, where every `σ i j` with `i ≠ j` is `2`
  or `-2` and the form has one block `(0, -2; 2, 0)` and one block `0`; the boundary of the
  tetrahedron without its four vertices, where the entries are `0`, `1`, `-1` and the form has
  one block `(0, -1; 1, 0)` and four blocks `0`.  Then two glued patterns: the sphere with three
  punctures, where the form vanishes, and the triangle, which has a boundary.
* What fails: the form of the torus is neither zero nor symmetric, and two triangulations with
  the same numbers of faces and edges have different forms.
-/

namespace Surface

namespace SpikeFormSanity

open Function

section General

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [DecidableEq E]
  (T : IdealTriangulation S F E)

/-! ### The count of spikes -/

/-- The count of spikes as a sum over the corners of the faces: the corner `(f, k)` counts for
`a i j` exactly when the side `k + 1` of `f` lies on `i` and the side `k` of `f` on `j`. -/
theorem spikeCount_eq_sum (i j : E) :
    T.spikeCount i j =
      ∑ f, ∑ k : Fin 3, if T.side f (k + 1) = i ∧ T.side f k = j then 1 else 0 := by
  rw [IdealTriangulation.spikeCount, Fintype.card_subtype, Finset.card_filter,
    Fintype.sum_prod_type]

/-- An edge is a side at most twice. -/
theorem card_side_le_two (e : E) : Fintype.card {q : F × Fin 3 // T.side q.1 q.2 = e} ≤ 2 := by
  by_contra h
  have h3 : Fintype.card (Fin 3) ≤ Fintype.card {q : F × Fin 3 // T.side q.1 q.2 = e} := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le h3
  have hne : ∀ a b : Fin 3, a ≠ b → (g a).1 ≠ (g b).1 := fun a b hab h =>
    hab (g.injective (Subtype.ext h))
  rcases T.side_le_two (g 0).1 (g 1).1 (g 2).1 ((g 0).2.trans (g 1).2.symm)
    ((g 1).2.trans (g 2).2.symm) with h | h | h
  · exact hne 0 1 (by decide) h
  · exact hne 1 2 (by decide) h
  · exact hne 0 2 (by decide) h

/-- At most two spikes have the edge `i` on the left and the edge `j` on the right: the edge
`j` is a side at most twice. -/
theorem spikeCount_le_two (i j : E) : T.spikeCount i j ≤ 2 := by
  refine le_trans ?_ (card_side_le_two T j)
  exact Fintype.card_le_of_injective
    (fun p : {p : F × Fin 3 // T.side p.1 (p.2 + 1) = i ∧ T.side p.1 p.2 = j} =>
      (⟨p.1, p.2.2⟩ : {q : F × Fin 3 // T.side q.1 q.2 = j}))
    fun p p' h => Subtype.ext (congrArg (fun q => q.1) h)

/-- The spikes with the edge `j` on the right, whatever the edge on the left, are as many as
the sides on `j`: every side of a face is the right side of one spike. -/
theorem sum_spikeCount_left [Fintype E] (j : E) :
    ∑ i, T.spikeCount i j = Fintype.card {q : F × Fin 3 // T.side q.1 q.2 = j} := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [spikeCount_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : T.side f k = j <;> simp [h]

/-- The spikes with the edge `i` on the left, whatever the edge on the right, are as many as
the sides on `i`: every side of a face is the left side of one spike. -/
theorem sum_spikeCount_right [Fintype E] (i : E) :
    ∑ j, T.spikeCount i j = Fintype.card {q : F × Fin 3 // T.side q.1 q.2 = i} := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [spikeCount_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]
  rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 3))
    (fun k => if T.side f k = i then 1 else 0)]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : T.side f (k + 1) = i <;> simp [h]

/-- Every face has three spikes: the total number of spikes is three times the number of
faces. -/
theorem sum_sum_spikeCount [Fintype E] :
    ∑ i, ∑ j, T.spikeCount i j = 3 * Fintype.card F := by
  simp_rw [sum_spikeCount_right, Fintype.card_subtype, Finset.card_filter,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have h : ∀ f : F, ∑ i : E, ∑ k : Fin 3, (if T.side f k = i then 1 else 0) = 3 := by
    intro f
    rw [Finset.sum_comm]
    simp
  rw [Finset.sum_congr rfl fun f _ => h f]
  simp [mul_comm]

/-- **The setting of the source.**  On a surface without boundary, where no edge is a boundary
edge, every edge is a side exactly twice and the complement of the `n` edges has `2 n`
spikes. -/
theorem sum_sum_spikeCount_of_not_isBoundaryEdge [Fintype E]
    (h : ∀ e, ¬ T.IsBoundaryEdge e) :
    ∑ i, ∑ j, T.spikeCount i j = 2 * Fintype.card E := by
  have h2 : ∀ e : E, Fintype.card {q : F × Fin 3 // T.side q.1 q.2 = e} = 2 := by
    intro e
    have hle := card_side_le_two T e
    obtain ⟨f, k, hfk⟩ := T.side_surjective e
    have hpos : 0 < Fintype.card {q : F × Fin 3 // T.side q.1 q.2 = e} :=
      Fintype.card_pos_iff.2 ⟨⟨(f, k), hfk⟩⟩
    have hne : Fintype.card {q : F × Fin 3 // T.side q.1 q.2 = e} ≠ 1 := by
      intro h1
      obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 h1
      exact h e ⟨x.1, x.2, fun y hy => congrArg Subtype.val (hx ⟨y, hy⟩)⟩
    omega
  simp_rw [sum_spikeCount_right, h2]
  simp [mul_comm]

/-! ### The matrix -/

/-- The entries of the matrix: `σ i j = a i j - a j i`. -/
theorem spikeMatrix_apply (i j : E) :
    T.spikeMatrix i j = (T.spikeCount i j : ℤ) - T.spikeCount j i :=
  rfl

/-- The matrix is antisymmetric: `σ j i = -σ i j`. -/
theorem spikeMatrix_antisymm (i j : E) : T.spikeMatrix j i = -T.spikeMatrix i j := by
  rw [spikeMatrix_apply, spikeMatrix_apply]
  ring

/-- The diagonal entries vanish. -/
theorem spikeMatrix_self (i : E) : T.spikeMatrix i i = 0 := by
  rw [spikeMatrix_apply]
  ring

/-- The transpose of the matrix is its negative. -/
theorem spikeMatrix_transpose : T.spikeMatrix.transpose = -T.spikeMatrix := by
  ext i j
  exact spikeMatrix_antisymm T i j

/-- Every entry `σ i j` lies in `{-2, -1, 0, 1, 2}`. -/
theorem abs_spikeMatrix_le_two (i j : E) : |T.spikeMatrix i j| ≤ 2 := by
  have h1 : (T.spikeCount i j : ℤ) ≤ 2 := by exact_mod_cast spikeCount_le_two T i j
  have h2 : (T.spikeCount j i : ℤ) ≤ 2 := by exact_mod_cast spikeCount_le_two T j i
  have h3 : (0 : ℤ) ≤ T.spikeCount i j := Int.natCast_nonneg _
  have h4 : (0 : ℤ) ≤ T.spikeCount j i := Int.natCast_nonneg _
  rw [spikeMatrix_apply, abs_le]
  constructor <;> omega

/-- Every column of the matrix sums to zero: an edge is as often on the right of a spike as on
the left. -/
theorem sum_spikeMatrix [Fintype E] (j : E) : ∑ i, T.spikeMatrix i j = 0 := by
  simp_rw [spikeMatrix_apply]
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, sum_spikeCount_left,
    sum_spikeCount_right, sub_self]

/-! ### The form -/

/-- The matrix of the form is the spike-counting matrix `Σ`. -/
theorem toMatrix'_spikeForm [Fintype E] :
    LinearMap.BilinForm.toMatrix' T.spikeForm = T.spikeMatrix :=
  LinearMap.BilinForm.toMatrix'_toBilin' _

/-- The formula of the source: `σ x y` is the sum of `x i * σ i j * y j` over the pairs of
edges. -/
theorem spikeForm_apply [Fintype E] (x y : E → ℤ) :
    T.spikeForm x y = ∑ i, ∑ j, x i * T.spikeMatrix i j * y j := by
  rw [IdealTriangulation.spikeForm, Matrix.toBilin'_apply]

/-- On the basis vectors of two edges the form is the entry of the matrix. -/
theorem spikeForm_single [Fintype E] (i j : E) :
    T.spikeForm (Pi.single i 1) (Pi.single j 1) = T.spikeMatrix i j := by
  rw [IdealTriangulation.spikeForm, Matrix.toBilin'_single]

/-- **The entries `σ i j = a i j - a j i`.**  On the basis vectors of the edges `i` and `j` the
form is the number of corners `(f, k)` with the side `k + 1` of `f` on `i` and the side `k` on
`j`, minus the number of corners with the side `k + 1` on `j` and the side `k` on `i`. -/
theorem spikeForm_single_eq_sub [Fintype E] (i j : E) :
    T.spikeForm (Pi.single i 1) (Pi.single j 1) =
      (Fintype.card {p : F × Fin 3 // T.side p.1 (p.2 + 1) = i ∧ T.side p.1 p.2 = j} : ℤ) -
        Fintype.card {p : F × Fin 3 // T.side p.1 (p.2 + 1) = j ∧ T.side p.1 p.2 = i} :=
  spikeForm_single T i j

/-- Every `σ i j` lies in `{-2, -1, 0, 1, 2}`. -/
theorem abs_spikeForm_single_le_two [Fintype E] (i j : E) :
    |T.spikeForm (Pi.single i 1) (Pi.single j 1)| ≤ 2 := by
  rw [spikeForm_single]
  exact abs_spikeMatrix_le_two T i j

/-- The form is antisymmetric. -/
theorem spikeForm_antisymm [Fintype E] (x y : E → ℤ) : T.spikeForm x y = -T.spikeForm y x := by
  rw [spikeForm_apply, spikeForm_apply, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [spikeMatrix_antisymm T j i]
  ring

/-- The form vanishes on the diagonal. -/
theorem spikeForm_self [Fintype E] (x : E → ℤ) : T.spikeForm x x = 0 := by
  have h := spikeForm_antisymm T x x
  omega

/-- The vector with all coordinates `1` lies in the kernel of the form. -/
theorem spikeForm_one_left [Fintype E] (y : E → ℤ) : T.spikeForm 1 y = 0 := by
  rw [spikeForm_apply, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  calc ∑ i, (1 : E → ℤ) i * T.spikeMatrix i j * y j
      = (∑ i, T.spikeMatrix i j) * y j := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by simp
    _ = 0 := by rw [sum_spikeMatrix, zero_mul]

/-! ### The orientation -/

/-- In the mirror image of a triangulation left and right are exchanged: the spikes with `i` on
the left and `j` on the right are the spikes of `T` with `j` on the left and `i` on the
right. -/
theorem spikeCount_mirrored (i j : E) : T.mirrored.spikeCount i j = T.spikeCount j i := by
  rw [spikeCount_eq_sum, spikeCount_eq_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Equiv.sum_comp ((Equiv.addRight (1 : Fin 3)).trans (Equiv.neg (Fin 3)))
    (fun k => if T.side f (k + 1) = j ∧ T.side f k = i then 1 else 0)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ∀ k : Fin 3, -(k + 1) + 1 = -k := by decide
  simp only [IdealTriangulation.mirrored_side, Equiv.trans_apply, Equiv.coe_addRight,
    Equiv.neg_apply, h1, and_comm]

/-- The mirror image of a triangulation has the opposite matrix. -/
theorem spikeMatrix_mirrored : T.mirrored.spikeMatrix = -T.spikeMatrix := by
  ext i j
  rw [Matrix.neg_apply, spikeMatrix_apply, spikeMatrix_apply, spikeCount_mirrored,
    spikeCount_mirrored]
  ring

/-- **The form changes sign with the orientation.**  The mirror image of a triangulation, with
the same edges and every face read in the opposite order, has the opposite form. -/
theorem spikeForm_mirrored [Fintype E] (x y : E → ℤ) :
    T.mirrored.spikeForm x y = -T.spikeForm x y := by
  rw [spikeForm_apply, spikeForm_apply, spikeMatrix_mirrored, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.neg_apply]
  ring

/-! ### Other forms of the same datum -/

/-- The entries of the matrix are the values of the edge form of the side labelling on the basis
vectors. -/
theorem spikeMatrix_eq_edgeForm_single (i j : E) :
    T.spikeMatrix i j = edgeForm T.side (Pi.single i 1) (Pi.single j 1) :=
  (Skein.ChekhovFock.edgeForm_single_one_eq_card T.side i j).symm

/-- **The form is the edge form.**  The spike-counting form of a triangulation is the edge form
`Surface.edgeForm` of its side labelling, the exponent form of the Chekhov–Fock algebra. -/
theorem spikeForm_eq_edgeForm [Fintype E] (x y : E → ℤ) :
    T.spikeForm x y = edgeForm T.side x y := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : E → ℤ) := by
    ext e
    simp [Finset.sum_apply, Pi.single_apply]
  have hy : y = ∑ j, y j • (Pi.single j 1 : E → ℤ) := by
    ext e
    simp [Finset.sum_apply, Pi.single_apply]
  have key : edgeForm T.side x y =
      ∑ i, ∑ j, x i * edgeForm T.side (Pi.single i 1) (Pi.single j 1) * y j := by
    conv_lhs => rw [hx, hy]
    rw [map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, AddMonoidHom.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  rw [spikeForm_apply, key]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [spikeMatrix_eq_edgeForm_single]

/-- **The Chekhov–Fock relations.**  The generators of the Chekhov–Fock algebra of the side
labelling of `T` satisfy `X i * X j = q ^ (2 * σ i j) • (X j * X i)`, with `σ i j` the value of
the spike-counting form on the basis vectors of the edges `i` and `j`. -/
theorem gen_mul_gen_spikeForm [Fintype E] {R : Type*} [CommRing R] (q : Rˣ) (i j : E) :
    (Skein.ChekhovFock.gen q T.side i : Skein.ChekhovFock R q T.side) *
        Skein.ChekhovFock.gen q T.side j =
      ((q ^ (2 * T.spikeForm (Pi.single i 1) (Pi.single j 1)) : Rˣ) : R) •
        ((Skein.ChekhovFock.gen q T.side j : Skein.ChekhovFock R q T.side) *
          Skein.ChekhovFock.gen q T.side i) := by
  rw [spikeForm_single]
  exact Skein.ChekhovFock.gen_mul_gen_card q T.side i j

/-- The matrix is the negative of the signed count of corners `Surface.skewAdjacency`, which
counts `+1` when the second edge comes immediately clockwise of the first. -/
theorem spikeMatrix_eq_neg_skewAdjacency_side :
    T.spikeMatrix = -Surface.skewAdjacency T.side := by
  ext i j
  rw [spikeMatrix_apply, spikeCount_eq_sum, spikeCount_eq_sum, Matrix.neg_apply,
    Surface.skewAdjacency, Matrix.of_apply]
  push_cast
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [and_comm, neg_sub]

/-- The matrix is the negative of the skew-adjacency matrix of the triangulation. -/
theorem spikeMatrix_eq_neg_skewAdjacency : T.spikeMatrix = -T.skewAdjacency := by
  rw [T.skewAdjacency_eq]
  exact spikeMatrix_eq_neg_skewAdjacency_side T

/-- The form is the negative of the skew-adjacency form. -/
theorem spikeForm_eq_neg_skewAdjacencyForm [Fintype E]
    (x y : E → ℤ) : T.spikeForm x y = -T.skewAdjacencyForm x y := by
  rw [IdealTriangulation.spikeForm, IdealTriangulation.skewAdjacencyForm,
    spikeMatrix_eq_neg_skewAdjacency T, Matrix.toBilin'_apply, Matrix.toBilin'_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.neg_apply]
  ring

end General

/-! ### Values -/

/-- The ideal triangle, triangulated by itself: the side `k` lies on the edge `k`. -/
def tri : IdealTriangulation (IdealRealization fun (_ : Unit) (k : Fin 3) => k) Unit (Fin 3) :=
  IdealTriangulation.ofSide _ (by decide) (by unfold SideLeTwo; decide)

/-- The sphere with three punctures, triangulated by three arcs: two triangles with the same
three sides, met in opposite orders. -/
def sphere :
    IdealTriangulation (IdealRealization (![![0, 1, 2], ![0, 2, 1]] : Fin 2 → Fin 3 → Fin 3))
      (Fin 2) (Fin 3) :=
  IdealTriangulation.ofSide _ (by decide) (by unfold SideLeTwo; decide)

/-- The sphere with three punctures, triangulated by two self-folded triangles: the edge `1`
is a loop, and the edges `0` and `2` are the arcs inside and outside it, each of them two sides
of one triangle. -/
def foldedSphere :
    IdealTriangulation (IdealRealization (![![0, 0, 1], ![2, 2, 1]] : Fin 2 → Fin 3 → Fin 3))
      (Fin 2) (Fin 3) :=
  IdealTriangulation.ofSide _ (by decide) (by unfold SideLeTwo; decide)

/-- In the once-punctured torus two spikes have the longitude on the left and the meridian on
the right, and none has them the other way round. -/
theorem spikeCount_puncturedTorus :
    IdealTriangulation.puncturedTorus.spikeCount 1 0 = 2 ∧
      IdealTriangulation.puncturedTorus.spikeCount 0 1 = 0 := by
  decide

/-- The once-punctured torus has three edges and six spikes. -/
theorem sum_sum_spikeCount_puncturedTorus :
    ∑ i, ∑ j, IdealTriangulation.puncturedTorus.spikeCount i j = 6 := by
  decide

/-- A spike may have the same edge on both sides: in a self-folded triangle the spike at the
puncture inside the loop has the folded edge on its left and on its right. -/
theorem spikeCount_foldedSphere : foldedSphere.spikeCount 0 0 = 1 := by
  decide

/-- The matrix of the once-punctured torus. -/
theorem spikeMatrix_puncturedTorus :
    IdealTriangulation.puncturedTorus.spikeMatrix = !![0, -2, 2; 2, 0, -2; -2, 2, 0] := by
  decide

/-- **The form of the once-punctured torus**, cut by the meridian, the longitude and the
diagonal: every entry of its matrix off the diagonal is `2` or `-2`. -/
theorem toMatrix'_spikeForm_puncturedTorus :
    LinearMap.BilinForm.toMatrix' IdealTriangulation.puncturedTorus.spikeForm =
      !![0, -2, 2; 2, 0, -2; -2, 2, 0] := by
  rw [toMatrix'_spikeForm, spikeMatrix_puncturedTorus]

/-- The form of the once-punctured torus on the basis vectors of the meridian and of the
longitude, in both orders. -/
theorem spikeForm_puncturedTorus_single :
    IdealTriangulation.puncturedTorus.spikeForm (Pi.single 1 1) (Pi.single 0 1) = 2 ∧
      IdealTriangulation.puncturedTorus.spikeForm (Pi.single 0 1) (Pi.single 1 1) = -2 := by
  rw [spikeForm_single, spikeForm_single]
  decide

/-- A value of the form of the once-punctured torus on vectors that are not basis vectors. -/
theorem spikeForm_puncturedTorus_value :
    IdealTriangulation.puncturedTorus.spikeForm ![1, 2, 0] ![0, 1, 3] = -8 := by
  rw [spikeForm_apply, spikeMatrix_puncturedTorus]
  simp [Fin.sum_univ_three]

/-- **The block form of the source for the once-punctured torus** (genus `1`, one puncture): in
the basis `e₀, e₁, e₀ + e₁ + e₂` of the integer vectors the matrix of the form is one block
`(0, -2; 2, 0)` followed by one block `0`. -/
theorem spikeForm_puncturedTorus_block :
    (!![1, 0, 0; 0, 1, 0; 1, 1, 1] : Matrix (Fin 3) (Fin 3) ℤ) *
        !![1, 0, 0; 0, 1, 0; -1, -1, 1] = 1 ∧
      !![1, 0, 0; 0, 1, 0; 1, 1, 1] *
          LinearMap.BilinForm.toMatrix' IdealTriangulation.puncturedTorus.spikeForm *
        (!![1, 0, 0; 0, 1, 0; 1, 1, 1] : Matrix (Fin 3) (Fin 3) ℤ).transpose =
        !![0, -2, 0; 2, 0, 0; 0, 0, 0] := by
  rw [toMatrix'_spikeForm_puncturedTorus]
  decide

/-- The matrix of the boundary of the tetrahedron without its vertices. -/
theorem spikeMatrix_tetrahedron :
    PuncturedIdealTriangulation.tetrahedron.toIdealTriangulation.spikeMatrix =
      !![0, -1, 1, 1, -1, 0;
        1, 0, -1, -1, 0, 1;
        -1, 1, 0, 0, 1, -1;
        -1, 1, 0, 0, 1, -1;
        1, 0, -1, -1, 0, 1;
        0, -1, 1, 1, -1, 0] := by
  decide

/-- **The form of the sphere with four punctures**, the boundary of the tetrahedron without
its vertices, triangulated by the four faces: the edges `0, …, 5` join the vertices `01`, `02`,
`03`, `12`, `13`, `23`; the entries of the matrix are `0`, `1` and `-1`, and opposite edges
give `0`. -/
theorem toMatrix'_spikeForm_tetrahedron :
    LinearMap.BilinForm.toMatrix'
        PuncturedIdealTriangulation.tetrahedron.toIdealTriangulation.spikeForm =
      !![0, -1, 1, 1, -1, 0;
        1, 0, -1, -1, 0, 1;
        -1, 1, 0, 0, 1, -1;
        -1, 1, 0, 0, 1, -1;
        1, 0, -1, -1, 0, 1;
        0, -1, 1, 1, -1, 0] := by
  rw [toMatrix'_spikeForm, spikeMatrix_tetrahedron]

/-- **The block form of the source for the sphere with four punctures** (genus `0`, four
punctures): in a basis of the integer vectors the matrix of the form is one block
`(0, -1; 1, 0)` followed by four blocks `0`. -/
theorem spikeForm_tetrahedron_block :
    (!![1, 0, 0, 0, 0, 0;
        0, 1, 0, 0, 0, 0;
        1, 1, 1, 0, 0, 0;
        1, 1, 0, 1, 0, 0;
        0, -1, 0, 0, 1, 0;
        -1, 0, 0, 0, 0, 1] : Matrix (Fin 6) (Fin 6) ℤ) *
        !![1, 0, 0, 0, 0, 0;
          0, 1, 0, 0, 0, 0;
          -1, -1, 1, 0, 0, 0;
          -1, -1, 0, 1, 0, 0;
          0, 1, 0, 0, 1, 0;
          1, 0, 0, 0, 0, 1] = 1 ∧
      !![1, 0, 0, 0, 0, 0;
        0, 1, 0, 0, 0, 0;
        1, 1, 1, 0, 0, 0;
        1, 1, 0, 1, 0, 0;
        0, -1, 0, 0, 1, 0;
        -1, 0, 0, 0, 0, 1] *
          LinearMap.BilinForm.toMatrix'
            PuncturedIdealTriangulation.tetrahedron.toIdealTriangulation.spikeForm *
        (!![1, 0, 0, 0, 0, 0;
          0, 1, 0, 0, 0, 0;
          1, 1, 1, 0, 0, 0;
          1, 1, 0, 1, 0, 0;
          0, -1, 0, 0, 1, 0;
          -1, 0, 0, 0, 0, 1] : Matrix (Fin 6) (Fin 6) ℤ).transpose =
        !![0, -1, 0, 0, 0, 0;
          1, 0, 0, 0, 0, 0;
          0, 0, 0, 0, 0, 0;
          0, 0, 0, 0, 0, 0;
          0, 0, 0, 0, 0, 0;
          0, 0, 0, 0, 0, 0] := by
  rw [toMatrix'_spikeForm_tetrahedron]
  decide

/-- The matrix of the sphere with three punctures vanishes. -/
theorem spikeMatrix_sphere : sphere.spikeMatrix = 0 := by
  decide

/-- **The form of the sphere with three punctures vanishes** (genus `0`, three punctures: three
blocks `0`), so the generators of its Chekhov–Fock algebra commute. -/
theorem spikeForm_sphere : sphere.spikeForm = 0 := by
  rw [IdealTriangulation.spikeForm, spikeMatrix_sphere, map_zero]

/-- The form of the sphere with three punctures vanishes for the triangulation by two
self-folded triangles too. -/
theorem spikeForm_foldedSphere : foldedSphere.spikeForm = 0 := by
  have h : foldedSphere.spikeMatrix = 0 := by decide
  rw [IdealTriangulation.spikeForm, h, map_zero]

/-- The form of the triangle, a surface with boundary: the side `k + 1` is on the left of the
spike at the corner `k + 1` and the side `k` on its right. -/
theorem toMatrix'_spikeForm_tri :
    LinearMap.BilinForm.toMatrix' tri.spikeForm = !![0, -1, 1; 1, 0, -1; -1, 1, 0] := by
  rw [toMatrix'_spikeForm]
  decide

/-! ### What fails -/

/-- The form of the once-punctured torus is not zero. -/
theorem spikeForm_puncturedTorus_ne_zero : IdealTriangulation.puncturedTorus.spikeForm ≠ 0 := by
  intro h
  have h1 := spikeForm_puncturedTorus_single.1
  rw [h] at h1
  simp at h1

/-- The form of the once-punctured torus is not symmetric. -/
theorem spikeForm_puncturedTorus_not_symmetric :
    ¬ ∀ x y : Fin 3 → ℤ, IdealTriangulation.puncturedTorus.spikeForm x y =
      IdealTriangulation.puncturedTorus.spikeForm y x := by
  intro h
  have h1 := h (Pi.single 1 1) (Pi.single 0 1)
  rw [spikeForm_puncturedTorus_single.1, spikeForm_puncturedTorus_single.2] at h1
  omega

/-- The form is not determined by the numbers of faces and of edges: the once-punctured torus
and the sphere with three punctures both have two faces and three edges, and different
forms. -/
theorem spikeForm_puncturedTorus_ne_sphere :
    IdealTriangulation.puncturedTorus.spikeForm ≠ sphere.spikeForm := by
  rw [spikeForm_sphere]
  exact spikeForm_puncturedTorus_ne_zero

end SpikeFormSanity

end Surface
