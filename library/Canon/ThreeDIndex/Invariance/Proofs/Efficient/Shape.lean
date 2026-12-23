/-
Cross-ratios of four ideal points: orientation, triality and null functionals.
-/
import Canon.Hyperbolic.CanonicalDecomposition
import Canon.Lemmas.Hyperbolic.ShapeParameter
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Shapes of ideal tetrahedra, oriented as in the Klein model

`edgeShape p` is the label at the edge from `p 0` to `p 1` of the tetrahedron with vertices
`p 0, …, p 3`, normalised so that the tetrahedron is positive in the Klein model exactly when the
label has positive imaginary part.  A linear functional on Hermitian matrices that vanishes at two
ideal points is, at the others, a positive multiple of the real part of a multiple of the cross
ratio with those two points.

## Main results

* `SpineCalculus.isPositiveTetrahedron_iff_im_pos`: the orientation is the sign of the label.
* `SpineCalculus.arg_add_arg_add_arg`: the three angles of a tetrahedron, flat or not, sum to `π`.
* `SpineCalculus.exists_re_mul_eq_form`: null functionals in the cross-ratio coordinate.
-/

noncomputable section

open Complex Hyperbolic Function
open scoped OnePoint ComplexConjugate Matrix

namespace SpineCalculus

/-- The label of the edge from `p 0` to `p 1`, with positive imaginary part for tetrahedra that
are positive in the Klein model. -/
def edgeShape (p : Fin 4 → OnePoint ℂ) : ℂ :=
  shapeParameter ![p 0, p 1, p 3, p 2]

/-- The label as a quotient of brackets. -/
theorem edgeShape_eq (p : Fin 4 → OnePoint ℂ) :
    edgeShape p = idealBracket (p 0) (p 3) * idealBracket (p 1) (p 2) /
      (idealBracket (p 0) (p 2) * idealBracket (p 1) (p 3)) := by
  simp [edgeShape, shapeParameter]

/-- The label of four distinct points is not zero. -/
theorem edgeShape_ne_zero {p : Fin 4 → OnePoint ℂ} (hp : Injective p) : edgeShape p ≠ 0 := by
  rw [edgeShape_eq]
  have h : ∀ i j : Fin 4, i ≠ j → idealBracket (p i) (p j) ≠ 0 := fun i j hij e =>
    hij (hp (idealBracket_eq_zero_iff.1 e))
  exact div_ne_zero (mul_ne_zero (h 0 3 (by decide)) (h 1 2 (by decide)))
    (mul_ne_zero (h 0 2 (by decide)) (h 1 3 (by decide)))

/-- The label is unchanged by a double transposition of the vertices. -/
theorem edgeShape_comp_double (p : Fin 4 → OnePoint ℂ) :
    edgeShape (p ∘ ![1, 0, 3, 2]) = edgeShape p ∧ edgeShape (p ∘ ![2, 3, 0, 1]) = edgeShape p ∧
      edgeShape (p ∘ ![3, 2, 1, 0]) = edgeShape p := by
  have key : ∀ i j : Fin 4, idealBracket (p i) (p j) = -idealBracket (p j) (p i) :=
    fun i j => idealBracket_comm _ _
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [edgeShape_eq, comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, key 2 0, key 3 1, key 2 1, key 3 0] <;>
    ring

/-- The three labels at a vertex multiply to `-1`. -/
theorem edgeShape_mul_mul {p : Fin 4 → OnePoint ℂ} (hp : Injective p) :
    edgeShape p * edgeShape (p ∘ ![0, 2, 3, 1]) * edgeShape (p ∘ ![0, 3, 1, 2]) = -1 := by
  have h : ∀ i j : Fin 4, i ≠ j → idealBracket (p i) (p j) ≠ 0 := fun i j hij e =>
    hij (hp (idealBracket_eq_zero_iff.1 e))
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h03 := h 0 3 (by decide)
  have h12 := h 1 2 (by decide)
  have h13 := h 1 3 (by decide)
  have h23 := h 2 3 (by decide)
  simp only [edgeShape_eq, comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [idealBracket_comm (p 1) (p 2), idealBracket_comm (p 1) (p 3), idealBracket_comm (p 2) (p 3)]
  field_simp

/-- Two consecutive labels at a vertex satisfy `1 - z + z w = 0` in one of the two orders. -/
theorem edgeShape_relation {p : Fin 4 → OnePoint ℂ} (hp : Injective p) :
    1 - edgeShape p + edgeShape p * edgeShape (p ∘ ![0, 2, 3, 1]) = 0 := by
  have h : ∀ i j : Fin 4, i ≠ j → idealBracket (p i) (p j) ≠ 0 := fun i j hij e =>
    hij (hp (idealBracket_eq_zero_iff.1 e))
  have h02 := h 0 2 (by decide)
  have h03 := h 0 3 (by decide)
  have h12 := h 1 2 (by decide)
  have h13 := h 1 3 (by decide)
  have h23 := h 2 3 (by decide)
  simp only [edgeShape_eq, comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [idealBracket_comm (p 1) (p 2)]
  have hp' := idealBracket_plucker (p 0) (p 1) (p 2) (p 3)
  field_simp
  linear_combination -hp'

/-- The homogeneous row `(|u|² + |w|², 2 re u w̄, 2 im u w̄, |u|² - |w|²)` of a spinor. -/
def nullRow (u w : ℂ) : Fin 4 → ℝ :=
  ![normSq u + normSq w, 2 * (u * conj w).re, 2 * (u * conj w).im, normSq u - normSq w]

/-- The determinant of four null rows is eight times an imaginary part of brackets. -/
theorem det_nullRow (u w : Fin 4 → ℂ) :
    (Matrix.of fun i => nullRow (u i) (w i)).det =
      8 * ((u 0 * w 3 - w 0 * u 3) * (u 1 * w 2 - w 1 * u 2) *
        conj ((u 0 * w 2 - w 0 * u 2) * (u 1 * w 3 - w 1 * u 3))).im := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, nullRow, Matrix.submatrix,
    normSq_apply, mul_re, mul_im, sub_re, sub_im]
  ring

/-- The determinant of the null rows of four ideal points. -/
def pointsDet (p : Fin 4 → OnePoint ℂ) : ℝ :=
  (Matrix.of fun i => nullRow (homogeneousCoord (p i)).1 (homogeneousCoord (p i)).2).det

/-- Permuting the points multiplies the determinant by the sign. -/
theorem pointsDet_comp (p : Fin 4 → OnePoint ℂ) (π : Equiv.Perm (Fin 4)) :
    pointsDet (p ∘ π) = (Equiv.Perm.sign π : ℤ) * pointsDet p := by
  rw [pointsDet, pointsDet, ← Matrix.det_permute]
  congr 1

/-- The homogeneous coordinates of a point are not both zero. -/
theorem normSq_homogeneousCoord_pos (x : OnePoint ℂ) :
    0 < normSq (homogeneousCoord x).1 + normSq (homogeneousCoord x).2 := by
  induction x using OnePoint.rec with
  | infty => simp [homogeneousCoord]
  | coe x =>
    simp only [homogeneousCoord, map_one]
    linarith [normSq_nonneg x]

/-- The Klein point in homogeneous coordinates. -/
theorem kleinPoint_eq_nullRow (x : OnePoint ℂ) (i : Fin 3) :
    kleinPoint x i = nullRow (homogeneousCoord x).1 (homogeneousCoord x).2 i.succ /
      nullRow (homogeneousCoord x).1 (homogeneousCoord x).2 0 := by
  induction x using OnePoint.rec with
  | infty => fin_cases i <;> simp [kleinPoint, idealPointMatrix, homogeneousCoord, nullRow]
  | coe x =>
    fin_cases i <;>
      simp [kleinPoint, idealPointMatrix, homogeneousCoord, nullRow, div_eq_inv_mul]

/-- The sign of the label's imaginary part is that of the determinant. -/
theorem exists_im_edgeShape_eq {p : Fin 4 → OnePoint ℂ} (hp : Injective p) :
    ∃ c : ℝ, 0 < c ∧ (edgeShape p).im = c * pointsDet p := by
  have hb : ∀ i j : Fin 4, i ≠ j → idealBracket (p i) (p j) ≠ 0 := fun i j hij e =>
    hij (hp (idealBracket_eq_zero_iff.1 e))
  set D := idealBracket (p 0) (p 2) * idealBracket (p 1) (p 3) with hD
  have hpos : 0 < normSq D :=
    normSq_pos.2 (mul_ne_zero (hb 0 2 (by decide)) (hb 1 3 (by decide)))
  have hdet : pointsDet p =
      8 * (idealBracket (p 0) (p 3) * idealBracket (p 1) (p 2) * conj D).im :=
    det_nullRow _ _
  refine ⟨(8 * normSq D)⁻¹, by positivity, ?_⟩
  rw [edgeShape_eq, hdet, ← hD, div_im, mul_im _ (conj D), conj_re, conj_im]
  field_simp
  ring

/-- The imaginary part has the sign of the determinant for every ordering. -/
theorem im_edgeShape_comp_pos_iff {p : Fin 4 → OnePoint ℂ} (hp : Injective p)
    (π : Equiv.Perm (Fin 4)) (hπ : Equiv.Perm.sign π = 1) :
    0 < (edgeShape (p ∘ π)).im ↔ 0 < (edgeShape p).im := by
  obtain ⟨c, hc, h⟩ := exists_im_edgeShape_eq (hp.comp π.injective)
  obtain ⟨c', hc', h'⟩ := exists_im_edgeShape_eq hp
  rw [h, h', pointsDet_comp, hπ, mul_pos_iff_of_pos_left hc, mul_pos_iff_of_pos_left hc']
  simp

/-- An odd ordering reverses the sign of the imaginary part. -/
theorem im_edgeShape_comp_neg_iff {p : Fin 4 → OnePoint ℂ} (hp : Injective p)
    (π : Equiv.Perm (Fin 4)) (hπ : Equiv.Perm.sign π = -1) :
    (edgeShape (p ∘ π)).im < 0 ↔ 0 < (edgeShape p).im := by
  obtain ⟨c, hc, h⟩ := exists_im_edgeShape_eq (hp.comp π.injective)
  obtain ⟨c', hc', h'⟩ := exists_im_edgeShape_eq hp
  rw [h, h', pointsDet_comp, hπ]
  push_cast
  constructor <;> intro hh <;> nlinarith

/-- A label is real if another ordering has a real label. -/
theorem im_edgeShape_comp_eq_zero_iff {p : Fin 4 → OnePoint ℂ} (hp : Injective p)
    (π : Equiv.Perm (Fin 4)) : (edgeShape (p ∘ π)).im = 0 ↔ (edgeShape p).im = 0 := by
  obtain ⟨c, hc, h⟩ := exists_im_edgeShape_eq (hp.comp π.injective)
  obtain ⟨c', hc', h'⟩ := exists_im_edgeShape_eq hp
  rw [h, h', pointsDet_comp]
  simp [hc.ne', hc'.ne']

/-- The determinant of the null rows is that of the Klein points, times positive factors. -/
theorem pointsDet_eq_prod_mul_det (v : Fin 4 → OnePoint ℂ) :
    pointsDet v = (∏ i, nullRow (homogeneousCoord (v i)).1 (homogeneousCoord (v i)).2 0) *
      (Matrix.of fun (i j : Fin 3) => kleinPoint (v i.succ) j - kleinPoint (v 0) j).det := by
  have h0 : ∀ i, nullRow (homogeneousCoord (v i)).1 (homogeneousCoord (v i)).2 0 ≠ 0 := fun i =>
    (normSq_homogeneousCoord_pos (v i)).ne'
  simp only [pointsDet, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Fin.prod_univ_succ, Matrix.submatrix_apply, Matrix.of_apply, kleinPoint_eq_nullRow,
    Finset.univ_unique, Finset.sum_singleton, Finset.prod_singleton, Fin.default_eq_zero]
  have := h0 0
  have := h0 1
  have := h0 2
  have := h0 3
  simp [Fin.succAbove]
  field_simp
  ring

/-- A positive tetrahedron has distinct vertices. -/
theorem injective_of_isPositiveTetrahedron {v : Fin 4 → OnePoint ℂ}
    (h : IsPositiveTetrahedron v) : Injective v := by
  intro i j e
  by_contra hne
  have hz : pointsDet v = 0 :=
    Matrix.det_zero_of_row_eq hne (funext fun k => by simp only [Matrix.of_apply, e])
  rw [pointsDet_eq_prod_mul_det] at hz
  exact h.ne' ((mul_eq_zero.1 hz).resolve_left
    (Finset.prod_pos fun i _ => normSq_homogeneousCoord_pos (v i)).ne')

/-- A tetrahedron is positive in the Klein model exactly when its vertices are distinct and its
label has positive imaginary part. -/
theorem isPositiveTetrahedron_iff_im_pos {v : Fin 4 → OnePoint ℂ} :
    IsPositiveTetrahedron v ↔ Injective v ∧ 0 < (edgeShape v).im := by
  have hN : ∀ i, 0 < nullRow (homogeneousCoord (v i)).1 (homogeneousCoord (v i)).2 0 := fun i =>
    normSq_homogeneousCoord_pos _
  have hdet := pointsDet_eq_prod_mul_det v
  constructor
  · intro h
    have hi := injective_of_isPositiveTetrahedron h
    obtain ⟨c, hc, hh⟩ := exists_im_edgeShape_eq hi
    exact ⟨hi, by rw [hh, hdet]; exact mul_pos hc (mul_pos (Finset.prod_pos fun i _ => hN i) h)⟩
  · rintro ⟨hi, h⟩
    obtain ⟨c, hc, hh⟩ := exists_im_edgeShape_eq hi
    rw [hh, hdet, mul_pos_iff_of_pos_left hc,
      mul_pos_iff_of_pos_left (Finset.prod_pos fun i _ => hN i)] at h
    exact h

/-- Three angles in `[0, π]` of numbers with product `-1`, not all negative reals, sum to `π`. -/
theorem arg_add_arg_add_arg {z w u : ℂ} (hmul : z * w * u = -1) (hz : 0 ≤ z.im) (hw : 0 ≤ w.im)
    (hu : 0 ≤ u.im) (hrel : 1 - z + z * w = 0) : arg z + arg w + arg u = Real.pi := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hmul
  have hw0 : w ≠ 0 := fun h => by simp [h] at hmul
  have hu0 : u ≠ 0 := fun h => by simp [h] at hmul
  have hang : ((arg z + arg w + arg u : ℝ) : Real.Angle) = (Real.pi : ℝ) := by
    rw [Real.Angle.coe_add, Real.Angle.coe_add, ← arg_mul_coe_angle hz0 hw0,
      ← arg_mul_coe_angle (mul_ne_zero hz0 hw0) hu0, hmul, arg_neg_one]
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  have hπ := Real.pi_pos
  have h1 := arg_nonneg_iff.2 hz
  have h2 := arg_nonneg_iff.2 hw
  have h3 := arg_nonneg_iff.2 hu
  have h1' := arg_le_pi z
  have h2' := arg_le_pi w
  have h3' := arg_le_pi u
  have hnot : ¬(arg z = Real.pi ∧ arg w = Real.pi) := by
    rintro ⟨e1, e2⟩
    obtain ⟨r1, i1⟩ := arg_eq_pi_iff.1 e1
    obtain ⟨r2, i2⟩ := arg_eq_pi_iff.1 e2
    have := congrArg re hrel
    simp [i1, i2] at this
    nlinarith
  have hlt : arg z + arg w + arg u < 3 * Real.pi := by
    by_contra hge
    exact hnot ⟨by linarith, by linarith⟩
  have hn0 : -1 < (n : ℝ) := by nlinarith
  have hn1 : (n : ℝ) < 1 := by nlinarith
  have : n = 0 := by
    have : -1 < n := by exact_mod_cast hn0
    have : n < 1 := by exact_mod_cast hn1
    omega
  rw [this] at hn
  simp at hn
  linarith

/-- The null matrix of a point as a product of its homogeneous coordinates. -/
theorem idealPointMatrix_eq_spinor (x : OnePoint ℂ) :
    idealPointMatrix x = !![(homogeneousCoord x).1 * conj (homogeneousCoord x).1,
      (homogeneousCoord x).1 * conj (homogeneousCoord x).2;
      (homogeneousCoord x).2 * conj (homogeneousCoord x).1,
      (homogeneousCoord x).2 * conj (homogeneousCoord x).2] := by
  induction x using OnePoint.rec with
  | infty => simp [idealPointMatrix, homogeneousCoord]
  | coe x => simp [idealPointMatrix, homogeneousCoord, Complex.mul_conj]

/-- A linear functional that vanishes at the null matrices of two ideal points `a` and `b` is, at
every other point `x`, a positive multiple of `re (β r)` for the cross-ratio coordinate `r` of `x`
with respect to `a`, `b` and a third point. -/
theorem exists_re_mul_eq_form (L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ) {a b x₀ : OnePoint ℂ}
    (hab : a ≠ b) (ha₀ : a ≠ x₀) (hb₀ : b ≠ x₀) (ha : L (idealPointMatrix a) = 0)
    (hb : L (idealPointMatrix b) = 0) :
    ∃ β : ℂ, ∀ x, a ≠ x → b ≠ x →
      ∃ s : ℝ, 0 < s ∧ L (idealPointMatrix x) = s * (β * edgeShape ![a, b, x₀, x]).re := by
  have hne : ∀ {p q : OnePoint ℂ}, p ≠ q → idealBracket p q ≠ 0 := fun h e =>
    h (idealBracket_eq_zero_iff.1 e)
  set ua := (homogeneousCoord a).1
  set wa := (homogeneousCoord a).2
  set ub := (homogeneousCoord b).1
  set wb := (homogeneousCoord b).2
  set U : Matrix (Fin 2) (Fin 2) ℂ := !![ua * conj ub, ua * conj wb; wa * conj ub, wa * conj wb]
  set β₀ : ℂ := ⟨L (U + Uᴴ), -L (Complex.I • U + (Complex.I • U)ᴴ)⟩
  set k := idealBracket b x₀ / idealBracket a x₀
  refine ⟨-conj β₀ / k, fun x hax hbx => ?_⟩
  set l := -idealBracket b x / idealBracket a b with hl
  set m := idealBracket a x / idealBracket a b with hm
  set c := l * conj m with hc
  have hu : (homogeneousCoord x).1 = l * ua + m * ub ∧
      (homogeneousCoord x).2 = l * wa + m * wb := by
    have := hne hab
    constructor <;>
    · rw [hl, hm]
      field_simp
      simp only [idealBracket, ua, wa, ub, wb]
      ring
  have hdec : idealPointMatrix x = normSq l • idealPointMatrix a + normSq m • idealPointMatrix b +
      c.re • (U + Uᴴ) + c.im • (Complex.I • U + (Complex.I • U)ᴴ) := by
    have e1 : (normSq l : ℂ) = l * conj l := (Complex.mul_conj l).symm
    have e2 : (normSq m : ℂ) = m * conj m := (Complex.mul_conj m).symm
    have e3 : (c.re : ℂ) = (c + conj c) / 2 := Complex.re_eq_add_conj c
    have e4 : (c.im : ℂ) = (c - conj c) / (2 * Complex.I) := Complex.im_eq_sub_conj c
    rw [idealPointMatrix_eq_spinor x, idealPointMatrix_eq_spinor a, idealPointMatrix_eq_spinor b,
      hu.1, hu.2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Complex.real_smul, e1, e2, e3, e4] <;>
      rw [hc] <;> simp [map_mul] <;> field_simp <;> ring_nf <;>
      simp [ua, wa, ub, wb] <;> ring
  have hval : L (idealPointMatrix x) = (β₀ * c).re := by
    rw [hdec]
    simp only [map_add, map_smul, ha, hb, smul_eq_mul, mul_zero, zero_add, Complex.mul_re, β₀]
    ring
  refine ⟨normSq (idealBracket b x) / normSq (idealBracket a b),
    div_pos (normSq_pos.2 (hne hbx)) (normSq_pos.2 (hne hab)), ?_⟩
  have hk : k ≠ 0 := div_ne_zero (hne hb₀) (hne ha₀)
  have hr : -conj β₀ / k * edgeShape ![a, b, x₀, x] *
      (normSq (idealBracket b x) / normSq (idealBracket a b) : ℝ) = conj (β₀ * c) := by
    have h1 := hne hab
    have h2 := hne hbx
    have h3 := hne ha₀
    have h4 := hne hb₀
    have h5 : conj (idealBracket a b) ≠ 0 := (map_ne_zero _).2 h1
    simp only [edgeShape_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, k, hc,
      hl, hm, map_mul, map_div₀, map_neg, Complex.conj_conj]
    push_cast
    rw [← Complex.mul_conj, ← Complex.mul_conj]
    field_simp
  have := congrArg Complex.re hr
  rw [Complex.re_mul_ofReal, Complex.conj_re] at this
  rw [hval, ← this]
  ring

/-- Exchange of the point at the entered side: the label becomes a quotient. -/
theorem edgeShape_update_two_mul_update_three {p : Fin 4 → OnePoint ℂ} (hp : Injective p)
    {o : OnePoint ℂ} (ho : ∀ i, o ≠ p i) :
    edgeShape (update p 2 o) * edgeShape (update p 3 o) = edgeShape p := by
  have hne : ∀ {x y : OnePoint ℂ}, x ≠ y → idealBracket x y ≠ 0 := fun h e =>
    h (idealBracket_eq_zero_iff.1 e)
  have h02 := hne (hp.ne (show (0 : Fin 4) ≠ 2 by decide))
  have h13 := hne (hp.ne (show (1 : Fin 4) ≠ 3 by decide))
  have hao := hne (ho 0).symm
  have hbo := hne (ho 1).symm
  simp [edgeShape_eq]
  field_simp

/-- A flat tetrahedron seen from `o`: if `o` is behind the two sides at an edge, the label there is
negative, and `o` is in front of the two other sides. -/
theorem update_im_pos_of_behind {p : Fin 4 → OnePoint ℂ} (hp : Injective p) {o : OnePoint ℂ}
    (ho : ∀ i, o ≠ p i) (hflat : (edgeShape p).im = 0) (h2 : (edgeShape (update p 2 o)).im < 0)
    (h3 : (edgeShape (update p 3 o)).im < 0) :
    (edgeShape p).re < 0 ∧ 0 < (edgeShape (update (p ∘ ![2, 3, 0, 1]) 3 o)).im ∧
      0 < (edgeShape (update (p ∘ ![2, 3, 0, 1]) 2 o)).im := by
  have hne : ∀ {x y : OnePoint ℂ}, x ≠ y → idealBracket x y ≠ 0 := fun h e =>
    h (idealBracket_eq_zero_iff.1 e)
  set z := edgeShape p with hz
  set r := edgeShape (update p 3 o) with hr
  have hr0 : 0 < normSq r := normSq_pos.2 fun e => by simp [e] at h3
  have hmul := edgeShape_update_two_mul_update_three hp ho
  have h2' : edgeShape (update p 2 o) = z / r := by
    rw [eq_div_iff fun e => by simp [e] at h3, hmul]
  rw [h2', div_im, hflat] at h2
  simp only [zero_mul, zero_div, zero_sub, neg_lt_zero] at h2
  have hneg : z.re < 0 := by
    by_contra hge
    have : z.re * r.im / normSq r ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hge) h3.le)
        hr0.le
    linarith
  set q := p ∘ ![2, 3, 0, 1]
  set R := edgeShape (update q 3 o) with hR
  have hrel : R * (r - z) = z * (r - 1) := by
    have h : ∀ i j : Fin 4, i ≠ j → idealBracket (p i) (p j) ≠ 0 := fun i j hij =>
      hne (hp.ne hij)
    have a1 := h 0 2 (by decide)
    have a2 := h 1 3 (by decide)
    have a3 := h 2 0 (by decide)
    have a4 := h 0 3 (by decide)
    have b1 := hne (ho 1).symm
    have b3 := hne (ho 3).symm
    simp only [hR, hr, hz, edgeShape_eq, q, Function.update_apply, comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp +decide only [if_true, if_false]
    field_simp
    simp only [idealBracket]
    ring
  have hrz : 0 < normSq (r - z) := normSq_pos.2 fun e => by
    have := congrArg im e
    simp [hflat] at this
    linarith
  have hRval : R.im = z.re * (r.im * (1 - z.re)) / normSq (r - z) := by
    have : R = z * (r - 1) / (r - z) := by
      rw [eq_div_iff fun e => by simp [e] at hrz, hrel]
    rw [this, div_im]
    simp [hflat]
    ring
  have hRpos : 0 < R.im := by
    rw [hRval]
    exact div_pos (mul_pos_of_neg_of_neg hneg
      (mul_neg_of_neg_of_pos h3 (by linarith))) hrz
  refine ⟨hneg, hRpos, ?_⟩
  have hq : Injective q := hp.comp (by decide)
  have hR0 : 0 < normSq R := normSq_pos.2 fun e => by simp [e] at hRpos
  have hq2 : edgeShape (update q 2 o) = z / R := by
    rw [eq_div_iff fun e => by simp [e] at hRpos,
      edgeShape_update_two_mul_update_three hq (fun i => ho _)]
    exact (edgeShape_comp_double p).2.1
  rw [hq2, div_im, hflat]
  simp only [zero_mul, zero_div, zero_sub, neg_pos]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hRpos) hR0

end SpineCalculus

end
