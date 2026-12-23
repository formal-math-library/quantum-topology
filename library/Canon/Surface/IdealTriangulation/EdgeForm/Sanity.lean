/-
Tests for `Surface.edgeForm`.
-/
import Canon.Surface.IdealTriangulation.EdgeForm
import Canon.Lemmas.Surface.IdealTriangulation
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-!
# Tests for the edge form

Values: the single triangle (in counterclockwise and in clockwise labelling), the square cut by
a diagonal, the once-punctured torus, also as a triangulated surface, with its block form and its
radical.  Properties: the value on two edges is the signed count of corners, antisymmetry, the
coefficients lie in `{-2, …, 2}` for every ideal triangulation, constant weights are in the
radical, invariance under renumbering, additivity over the faces.
-/

namespace Surface

namespace EdgeFormSanity

/-- The edge form written out: a sum over the three corners of every triangle. -/
theorem edgeForm_apply {F E : Type*} [Fintype F] (side : F → Fin 3 → E) (a b : E → ℤ) :
    edgeForm side a b = ∑ f, ∑ k : Fin 3,
      (a (side f (k + 1)) * b (side f k) - a (side f k) * b (side f (k + 1))) :=
  rfl

/-! ### Values -/

/-- The labelling of the single triangle: the side `k` lies on the edge `k`. -/
def triangle : Unit → Fin 3 → Fin 3 := fun _ k => k

/-- The value on general weights of the triangle: the `2 × 2` minors of the two weights. -/
theorem edgeForm_triangle (a b : Fin 3 → ℤ) :
    edgeForm triangle a b =
      (a 1 * b 0 - a 0 * b 1) + (a 2 * b 1 - a 1 * b 2) + (a 0 * b 2 - a 2 * b 0) := by
  simp [edgeForm_apply, triangle, Fin.sum_univ_three]
  ring

/-- In the triangle the edge `1` comes first counterclockwise at the corner it shares with the
edge `0`: `σ 1 0 = 1`. -/
theorem edgeForm_triangle_one_zero :
    edgeForm triangle (Pi.single 1 1) (Pi.single 0 1) = 1 := by
  rw [edgeForm_triangle]
  simp

/-- In the triangle `σ 2 1 = 1`. -/
theorem edgeForm_triangle_two_one :
    edgeForm triangle (Pi.single 2 1) (Pi.single 1 1) = 1 := by
  rw [edgeForm_triangle]
  simp

/-- In the triangle `σ 0 2 = 1`. -/
theorem edgeForm_triangle_zero_two :
    edgeForm triangle (Pi.single 0 1) (Pi.single 2 1) = 1 := by
  rw [edgeForm_triangle]
  simp

/-- In the triangle `σ 0 1 = -1`: the sign matters. -/
theorem edgeForm_triangle_zero_one :
    edgeForm triangle (Pi.single 0 1) (Pi.single 1 1) = -1 := by
  rw [edgeForm_triangle]
  simp

/-- The triangle with its sides `0, 1, 2` listed clockwise, as in Bonahon–Wong: the side `k`
(counterclockwise) lies on the edge `-k`. -/
def clockwiseTriangle : Unit → Fin 3 → Fin 3 := fun _ k => -k

/-- With sides listed clockwise, `σ 0 1 = σ 1 2 = σ 2 0 = 1`: these are the exponents in the
relations `X₁ X₂ = q² X₂ X₁`, `X₂ X₃ = q² X₃ X₂`, `X₃ X₁ = q² X₁ X₃` of the triangle algebra. -/
theorem edgeForm_clockwiseTriangle :
    edgeForm clockwiseTriangle (Pi.single 0 1) (Pi.single 1 1) = 1 ∧
      edgeForm clockwiseTriangle (Pi.single 1 1) (Pi.single 2 1) = 1 ∧
      edgeForm clockwiseTriangle (Pi.single 2 1) (Pi.single 0 1) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [edgeForm_apply, clockwiseTriangle, Fin.sum_univ_three, Pi.single_apply] <;> decide

/-- The once-punctured torus: two triangles whose sides lie on the same three edges, in the same
cyclic order (a square with opposite sides identified, cut by a diagonal). -/
def puncturedTorus : Fin 2 → Fin 3 → Fin 3 := fun _ k => k

/-- On the once-punctured torus every two edges share two corners with the same sense:
`σ 1 0 = σ 2 1 = σ 0 2 = 2`. -/
theorem edgeForm_puncturedTorus :
    edgeForm puncturedTorus (Pi.single 1 1) (Pi.single 0 1) = 2 ∧
      edgeForm puncturedTorus (Pi.single 2 1) (Pi.single 1 1) = 2 ∧
      edgeForm puncturedTorus (Pi.single 0 1) (Pi.single 2 1) = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [edgeForm_apply, puncturedTorus, Fin.sum_univ_three, Pi.single_apply]

/-- The square with vertices `A, B, C, D` counterclockwise, cut by the diagonal `AC`: the edges
are `AB = 0`, `BC = 1`, `CD = 2`, `DA = 3`, `AC = 4`, and the faces are `ABC` with sides
`0, 1, 4` and `ACD` with sides `4, 2, 3`. -/
def square : Fin 2 → Fin 3 → Fin 5 :=
  ![![0, 1, 4], ![4, 2, 3]]

/-- In the square the diagonal comes first counterclockwise at its corners with `BC` and `DA`,
and second at its corners with `AB` and `CD`; opposite sides of the square share no corner. -/
theorem edgeForm_square :
    edgeForm square (Pi.single 4 1) (Pi.single 1 1) = 1 ∧
      edgeForm square (Pi.single 4 1) (Pi.single 3 1) = 1 ∧
      edgeForm square (Pi.single 4 1) (Pi.single 0 1) = -1 ∧
      edgeForm square (Pi.single 4 1) (Pi.single 2 1) = -1 ∧
      edgeForm square (Pi.single 0 1) (Pi.single 2 1) = 0 ∧
      edgeForm square (Pi.single 1 1) (Pi.single 3 1) = 0 ∧
      edgeForm square (Pi.single 1 1) (Pi.single 0 1) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [edgeForm_apply, square, Fin.sum_univ_three, Fin.sum_univ_two, Pi.single_apply]

/-! ### Properties -/

section

variable {F E : Type*} [Fintype F]

/-- The value of the edge form on the basis weights of two edges `i`, `j` is `a i j - a j i`,
where `a i j` is the number of corners `(f, k)` with `side f (k + 1) = i` and `side f k = j`,
that is, in which `i` comes first counterclockwise and `j` second. -/
theorem edgeForm_single_single [DecidableEq E] (side : F → Fin 3 → E) (i j : E) :
    edgeForm side (Pi.single i 1) (Pi.single j 1) =
      (Fintype.card {p : F × Fin 3 // side p.1 (p.2 + 1) = i ∧ side p.1 p.2 = j} : ℤ) -
        Fintype.card {p : F × Fin 3 // side p.1 (p.2 + 1) = j ∧ side p.1 p.2 = i} := by
  classical
  rw [edgeForm_apply, Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter,
    Finset.card_filter, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.single_apply]
  split_ifs <;> simp_all

/-- The edge form is antisymmetric. -/
theorem edgeForm_antisymm (side : F → Fin 3 → E) (a b : E → ℤ) :
    edgeForm side a b = -edgeForm side b a := by
  simp only [edgeForm_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The edge form vanishes on equal weights. -/
theorem edgeForm_self (side : F → Fin 3 → E) (a : E → ℤ) : edgeForm side a a = 0 := by
  have h := edgeForm_antisymm side a a
  omega

/-- If the edge `j` is a side at most twice (as for the edges of an ideal triangulation), then
`σ i j ≤ 2` for every edge `i`. -/
theorem edgeForm_single_single_le_two [DecidableEq E] (side : F → Fin 3 → E) (i j : E)
    (hj : Fintype.card {p : F × Fin 3 // side p.1 p.2 = j} ≤ 2) :
    edgeForm side (Pi.single i 1) (Pi.single j 1) ≤ 2 := by
  classical
  rw [edgeForm_single_single]
  have h : Fintype.card {p : F × Fin 3 // side p.1 (p.2 + 1) = i ∧ side p.1 p.2 = j} ≤
      Fintype.card {p : F × Fin 3 // side p.1 p.2 = j} :=
    Fintype.card_subtype_mono _ _ fun p hp => hp.2
  omega

/-- A constant weight pairs to zero with every weight: around each triangle the three corners
cancel.  So the product of all the generators of the Chekhov–Fock algebra is central. -/
theorem edgeForm_const (side : F → Fin 3 → E) (a : E → ℤ) (c : ℤ) :
    edgeForm side a (fun _ => c) = 0 := by
  simp only [edgeForm_apply]
  refine Finset.sum_eq_zero fun f _ => ?_
  simp only [Fin.sum_univ_three]
  have h3 : ((0 : Fin 3) + 1) = 1 := by decide
  have h4 : ((1 : Fin 3) + 1) = 2 := by decide
  have h5 : ((2 : Fin 3) + 1) = 0 := by decide
  simp only [h3, h4, h5]
  ring

/-- For an ideal triangulation of a surface, where every edge is a side at most twice, the
coefficients of the edge form lie in `{-2, -1, 0, 1, 2}`. -/
theorem abs_edgeForm_side_le_two [DecidableEq E] {S : Type*} [TopologicalSpace S]
    (T : IdealTriangulation S F E) (i j : E) :
    |edgeForm T.side (Pi.single i 1) (Pi.single j 1)| ≤ 2 := by
  have hcard : ∀ e : E, Fintype.card {p : F × Fin 3 // T.side p.1 p.2 = e} ≤ 2 := by
    intro e
    by_contra hlt
    obtain ⟨p, q, r, hpq, hpr, hqr⟩ := Fintype.two_lt_card_iff.1 (not_le.1 hlt)
    rcases T.side_le_two p.1 q.1 r.1 (p.2.trans q.2.symm) (q.2.trans r.2.symm) with h | h | h
    · exact hpq (Subtype.ext h)
    · exact hqr (Subtype.ext h)
    · exact hpr (Subtype.ext h)
  have h₁ := edgeForm_single_single_le_two T.side i j (hcard j)
  have h₂ := edgeForm_single_single_le_two T.side j i (hcard i)
  rw [edgeForm_antisymm T.side (Pi.single j 1) (Pi.single i 1)] at h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

/-- Renumbering the sides of every face by a rotation does not change the edge form. -/
theorem edgeForm_rotate (side : F → Fin 3 → E) (c : F → Fin 3) (a b : E → ℤ) :
    edgeForm (fun f k => side f (k + c f)) a b = edgeForm side a b := by
  simp only [edgeForm_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h : ∀ k : Fin 3, k + 1 + c f = k + c f + 1 := fun k => add_right_comm k 1 (c f)
  simp only [h]
  exact Fintype.sum_equiv (Equiv.addRight (c f)) _
    (fun k => a (side f (k + 1)) * b (side f k) - a (side f k) * b (side f (k + 1)))
    (fun k => rfl)

/-- Reading the sides of every face in the opposite sense changes the sign of the edge form. -/
theorem edgeForm_reverse (side : F → Fin 3 → E) (a b : E → ℤ) :
    edgeForm (fun f k => side f (-k)) a b = -edgeForm side a b := by
  simp only [edgeForm_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Fin.sum_univ_three]
  have h0 : (-(0 : Fin 3)) = 0 := by decide
  have h1 : (-(1 : Fin 3)) = 2 := by decide
  have h2 : (-(2 : Fin 3)) = 1 := by decide
  have h3 : ((0 : Fin 3) + 1) = 1 := by decide
  have h4 : ((1 : Fin 3) + 1) = 2 := by decide
  have h5 : ((2 : Fin 3) + 1) = 0 := by decide
  simp only [h0, h1, h2, h3, h4, h5]
  ring

end

/-- The once-punctured torus as a triangulated surface: two ideal triangles glued along the
labelling `puncturedTorus`. -/
def torus : IdealTriangulation (IdealRealization puncturedTorus) (Fin 2) (Fin 3) :=
  IdealTriangulation.ofSide puncturedTorus (by decide) (by unfold SideLeTwo; decide)

/-- The edge form of the triangulated once-punctured torus: `σ 1 0 = σ 2 1 = σ 0 2 = 2`, the
extreme value allowed for an ideal triangulation. -/
theorem edgeForm_torus_side :
    edgeForm torus.side (Pi.single 1 1) (Pi.single 0 1) = 2 ∧
      edgeForm torus.side (Pi.single 2 1) (Pi.single 1 1) = 2 ∧
      edgeForm torus.side (Pi.single 0 1) (Pi.single 2 1) = 2 :=
  edgeForm_puncturedTorus

/-- On the once-punctured torus, of genus `1` with one puncture, the edge form is the block form
with one block `!![0, -2; 2, 0]` and one block `0`: in the coordinates `x`, `y` of two weights
with respect to the basis `(1, 0, 0)`, `(0, 1, 0)`, `(1, 1, 1)` of `ℤ³` it is
`-2 * (x 0 * y 1 - x 1 * y 0)`. -/
theorem edgeForm_puncturedTorus_block (x y : Fin 3 → ℤ) :
    edgeForm puncturedTorus ![x 0 + x 2, x 1 + x 2, x 2] ![y 0 + y 2, y 1 + y 2, y 2] =
      -2 * (x 0 * y 1 - x 1 * y 0) := by
  simp [edgeForm_apply, puncturedTorus, Fin.sum_univ_three]
  ring

/-- On the once-punctured torus the weights that pair to zero with every weight are the constant
ones: the multiples of the weight of the puncture. -/
theorem edgeForm_puncturedTorus_eq_zero_iff (a : Fin 3 → ℤ) :
    (∀ b, edgeForm puncturedTorus a b = 0) ↔ a 0 = a 1 ∧ a 1 = a 2 := by
  constructor
  · intro h
    have h0 := h (Pi.single 0 1)
    have h1 := h (Pi.single 1 1)
    simp [edgeForm_apply, puncturedTorus, Fin.sum_univ_three, Pi.single_apply] at h0 h1
    constructor <;> omega
  · rintro ⟨h01, h12⟩ b
    have ha : a = fun _ => a 0 := by
      funext k
      fin_cases k
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
    rw [edgeForm_antisymm, ha, edgeForm_const, neg_zero]

/-- The edge form of the square is the sum of the edge forms of its two triangles, each read
through the inclusion of its three edges among the five edges of the square. -/
theorem edgeForm_square_eq_add (a b : Fin 5 → ℤ) :
    edgeForm square a b =
      edgeForm triangle (a ∘ ![0, 1, 4]) (b ∘ ![0, 1, 4]) +
        edgeForm triangle (a ∘ ![4, 2, 3]) (b ∘ ![4, 2, 3]) := by
  simp [edgeForm_apply, triangle, square, Fin.sum_univ_three, Fin.sum_univ_two]
  ring

end EdgeFormSanity

end Surface
