/-
Signed integrals over the affine pieces of a simplex.
-/
import Canon.Geometry.Manifold.DifferentialCharacter
import Canon.Lemmas.Analysis.AffineSimplex
import Canon.Lemmas.SingularHomology.Subdivision
import Mathlib.Data.Real.Sign
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Signed integrals over affine pieces

A tuple of `n + 1` points of the standard `n`-simplex spans an affine piece of the simplex.  In
the coordinates `(t₁, …, tₙ)` the piece is the image of the simplex under an affine map, and the
integral of a function over it is counted with the sign of the determinant of this map.  These
integrals form a cocycle: their alternating sum over the faces of a tuple of `n + 2` points
vanishes.

Route: no degree theory and no Stokes theorem.  A point off a null set lies in the pieces at the
two ends of the segment of its nonnegative barycentric representations, and their signs differ.

## Main definitions

* `VolumeConjecture.Expansion.pieceMap`: the affine map onto a piece in coordinates.
* `VolumeConjecture.Expansion.pieceIntegral`: the signed integral over a piece.

## Main results

* `VolumeConjecture.Expansion.hasFDerivAt_pieceMap`, with `det_pieceLinear`.
* `VolumeConjecture.Expansion.pieceIntegral_eq_sign_smul`
* `VolumeConjecture.Expansion.sum_pieceIntegral_eq_zero`: the cocycle identity.
-/

noncomputable section

open MeasureTheory Set Matrix SingularSubdivision
open Manifold (affineSimplex)

namespace VolumeConjecture.Expansion

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The barycentric coordinates of a point of `ℝⁿ`. -/
def baryCoords (x : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cons (1 - ∑ j, x j) x

/-- Barycentric coordinates add up to one. -/
theorem sum_baryCoords (x : Fin n → ℝ) : ∑ k, baryCoords x k = 1 := by
  simp [baryCoords, Fin.sum_univ_succ]

/-- The barycentric coordinates of a point of the simplex are nonnegative. -/
theorem baryCoords_nonneg {x : Fin n → ℝ} (hx : x ∈ affineSimplex n) (k : Fin (n + 1)) :
    0 ≤ baryCoords x k :=
  (affineSimplex.toStdSimplex ⟨x, hx⟩).2.1 k

/-- A tuple of sum one consists of the barycentric coordinates of its tail. -/
theorem baryCoords_tail {b : Fin (n + 1) → ℝ} (hb : ∑ k, b k = 1) :
    baryCoords (Fin.tail b) = b := by
  rw [Fin.sum_univ_succ] at hb
  have h : 1 - ∑ j, Fin.tail b j = b 0 := by simp only [Fin.tail]; linarith
  rw [baryCoords, h, Fin.cons_self_tail]

/-- The tail of a nonnegative tuple of sum one is in the simplex. -/
theorem tail_mem_affineSimplex {b : Fin (n + 1) → ℝ} (h₀ : ∀ k, 0 ≤ b k) (hb : ∑ k, b k = 1) :
    Fin.tail b ∈ affineSimplex n := by
  rw [Fin.sum_univ_succ] at hb
  exact ⟨fun j => h₀ j.succ, by simp only [Fin.tail]; linarith [h₀ 0]⟩

/-- The affine map from the simplex onto the piece with vertices `w`, in coordinates. -/
def pieceMap (w : Fin (n + 1) → Splx n) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun l => ∑ k, baryCoords x k * w k l.succ

/-- The matrix of the barycentric coordinates of a tuple of points. -/
def weightMatrix (w : Fin (n + 1) → Splx n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun k l => w k l

/-- The matrix of the edges from the first point of a tuple. -/
def edgeMatrix (w : Fin (n + 1) → Splx n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun l j => w j.succ l.succ - w 0 l.succ

/-- The linear part of the affine map onto a piece. -/
def pieceLinear (w : Fin (n + 1) → Splx n) : (Fin n → ℝ) →L[ℝ] Fin n → ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (edgeMatrix w))

/-- The map onto a piece is the first point plus the linear part. -/
theorem pieceMap_eq (w : Fin (n + 1) → Splx n) :
    pieceMap w = fun x => (fun l : Fin n => w 0 l.succ) + pieceLinear w x := by
  funext x l
  simp only [pieceMap, Fin.sum_univ_succ, baryCoords, Fin.cons_zero, Fin.cons_succ, sub_mul,
    one_mul, Finset.sum_mul, Pi.add_apply, pieceLinear, edgeMatrix,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Finset.sum_sub_distrib]
  rw [sub_add]
  simp only [mul_comm]
  abel

/-- The derivative of the map onto a piece. -/
theorem hasFDerivAt_pieceMap (w : Fin (n + 1) → Splx n) (x : Fin n → ℝ) :
    HasFDerivAt (pieceMap w) (pieceLinear w) x := by
  rw [pieceMap_eq]
  exact (pieceLinear w).hasFDerivAt.const_add _

/-- The determinant of the derivative is that of the barycentric coordinates. -/
theorem det_pieceLinear (w : Fin (n + 1) → Splx n) :
    (pieceLinear w).det = (weightMatrix w).det := by
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    (weightMatrix w).updateCol 0 fun _ => 1
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun k l => B k l + Fin.cases 0 (fun _ => -1) k * B 0 l
  have hB : B.det = (weightMatrix w).det := by
    have h := det_updateCol_sum (weightMatrix w) 0 fun _ => 1
    simp only [one_smul] at h
    rw [show (fun k => ∑ l, weightMatrix w k l) = fun _ => 1 from
      funext fun k => stdSimplex.sum_eq_one (w k)] at h
    exact h
  have hC : C.det = B.det :=
    det_eq_of_forall_row_eq_smul_add_const _ 0 rfl fun _ _ => rfl
  have h0 : ∀ j : Fin n, C j.succ 0 = 0 := fun j => by simp [C, B]
  have h1 : C.submatrix Fin.succ Fin.succ = (edgeMatrix w)ᵀ := by
    ext j l
    simp [C, B, edgeMatrix, weightMatrix, sub_eq_add_neg]
  rw [pieceLinear, ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap,
    LinearMap.det_toLin', ← hB, ← hC, det_succ_column_zero, Fin.sum_univ_succ]
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero, h1,
    det_transpose]
  simp [C, B]

/-- The map onto a piece is continuous. -/
theorem continuous_pieceMap (w : Fin (n + 1) → Splx n) : Continuous (pieceMap w) :=
  continuous_iff_continuousAt.2 fun x => (hasFDerivAt_pieceMap w x).continuousAt

/-- In barycentric coordinates the map onto a piece is the affine simplex of the tuple. -/
theorem baryCoords_pieceMap (w : Fin (n + 1) → Splx n) {x : Fin n → ℝ}
    (hx : x ∈ affineSimplex n) :
    baryCoords (pieceMap w x) = affine w (affineSimplex.toStdSimplex ⟨x, hx⟩) := by
  exact baryCoords_tail (stdSimplex.sum_eq_one (affine w (affineSimplex.toStdSimplex ⟨x, hx⟩)))

/-- A piece lies in the simplex. -/
theorem pieceMap_mem (w : Fin (n + 1) → Splx n) {x : Fin n → ℝ} (hx : x ∈ affineSimplex n) :
    pieceMap w x ∈ affineSimplex n :=
  tail_mem_affineSimplex (b := (affine w (affineSimplex.toStdSimplex ⟨x, hx⟩) : _ → ℝ))
    (fun k => stdSimplex.zero_le _ k) (stdSimplex.sum_eq_one _)

/-- The affine simplex of a tuple in the coordinates of the simplex. -/
theorem affine_toStdSimplex (w : Fin (n + 1) → Splx n) {x : Fin n → ℝ}
    (hx : x ∈ affineSimplex n) :
    affine w (affineSimplex.toStdSimplex ⟨x, hx⟩)
      = affineSimplex.toStdSimplex ⟨pieceMap w x, pieceMap_mem w hx⟩ :=
  Subtype.ext (baryCoords_pieceMap w hx).symm

/-- The map onto the piece of the vertices is the identity. -/
theorem pieceMap_vertices (x : Fin n → ℝ) : pieceMap (vertices n) x = x := by
  funext l
  simp [pieceMap, vertices, Pi.single_apply, baryCoords]

/-- The affine simplex is measurable. -/
theorem measurableSet_affineSimplex : MeasurableSet (affineSimplex n) :=
  (AffineSimplex.isClosed n).measurableSet

/-- A piece is measurable. -/
theorem measurableSet_image_pieceMap (w : Fin (n + 1) → Splx n) :
    MeasurableSet (pieceMap w '' affineSimplex n) :=
  ((AffineSimplex.isCompact n).image (continuous_pieceMap w)).isClosed.measurableSet

/-- A piece with affinely dependent vertices is a null set. -/
theorem volume_image_pieceMap_eq_zero {w : Fin (n + 1) → Splx n}
    (h : (weightMatrix w).det = 0) : volume (pieceMap w '' affineSimplex n) = 0 := by
  rw [pieceMap_eq, ← image_image (fun y => (fun l : Fin n => w 0 l.succ) + y) (pieceLinear w)]
  rw [← det_pieceLinear, ContinuousLinearMap.det] at h
  simp [image_add_left, measure_preimage_add, Measure.addHaar_image_continuousLinearMap, h]

/-- The integral of `f` over the piece with vertices `w`, counted with its orientation. -/
def pieceIntegral (f : (Fin n → ℝ) → E) (w : Fin (n + 1) → Splx n) : E :=
  (weightMatrix w).det • ∫ x in affineSimplex n, f (pieceMap w x)

/-- The integral over a piece in a facet of the simplex is zero. -/
theorem pieceIntegral_eq_zero_of_apply_eq_zero (f : (Fin n → ℝ) → E)
    {w : Fin (n + 1) → Splx n} (l : Fin (n + 1)) (h : ∀ k, w k l = 0) :
    pieceIntegral f w = 0 := by
  rw [pieceIntegral, det_eq_zero_of_column_eq_zero (A := weightMatrix w) l h, zero_smul]

/-- The integral over the piece of the vertices is the integral over the simplex. -/
theorem pieceIntegral_vertices (f : (Fin n → ℝ) → E) :
    pieceIntegral f (vertices n) = ∫ x in affineSimplex n, f x := by
  have h : weightMatrix (vertices n) = 1 := by
    ext k l
    simp [weightMatrix, vertices, Matrix.one_apply, Pi.single_apply, eq_comm]
  simp [pieceIntegral, h, pieceMap_vertices]

/-- The signed integral is the sign of the determinant times the integral over the piece. -/
theorem pieceIntegral_eq_sign_smul (f : (Fin n → ℝ) → E) (w : Fin (n + 1) → Splx n) :
    pieceIntegral f w
      = Real.sign (weightMatrix w).det • ∫ y in pieceMap w '' affineSimplex n, f y := by
  rcases eq_or_ne (weightMatrix w).det 0 with h | h
  · simp [pieceIntegral, h]
  have hinj : InjOn (pieceMap w) (affineSimplex n) := by
    intro x _ y _ hxy
    rw [pieceMap_eq] at hxy
    refine sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero (M := edgeMatrix w) ?_ ?_)
    · have h' := det_pieceLinear w
      rw [pieceLinear, ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap,
        LinearMap.det_toLin'] at h'
      rwa [h']
    · simpa [pieceLinear, mulVec_sub, sub_eq_zero] using hxy
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_affineSimplex
    (fun x _ => (hasFDerivAt_pieceMap w x).hasFDerivWithinAt) hinj, integral_smul, smul_smul,
    pieceIntegral, det_pieceLinear]
  congr 1
  rcases lt_or_gt_of_ne h with h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

/-- A tuple `b` represents the point `y` as a combination of the points `w` with sum one. -/
def IsRepresentation (w : Fin (n + 2) → Splx n) (y : Fin n → ℝ) (b : Fin (n + 2) → ℝ) : Prop :=
  ∑ i, b i = 1 ∧ ∀ l : Fin n, ∑ i, b i * w i l.succ = y l

/-- The signed minors of a tuple of `n + 2` points. -/
def relationCoeff (w : Fin (n + 2) → Splx n) (i : Fin (n + 2)) : ℝ :=
  (-1) ^ (i : ℕ) * (weightMatrix (w ∘ i.succAbove)).det

/-- The signed minors are the coefficients of a relation between the points. -/
theorem sum_relationCoeff_mul (w : Fin (n + 2) → Splx n) (l : Fin (n + 1)) :
    ∑ i, relationCoeff w i * w i l = 0 := by
  let A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
    Matrix.of fun i => Fin.cons (w i l) fun k => w i k
  have h : A.det = 0 := det_zero_of_column_eq (Fin.succ_ne_zero l).symm fun i => by simp [A]
  rw [det_succ_column_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : A.submatrix i.succAbove Fin.succ = weightMatrix (w ∘ i.succAbove) := by
    ext k m
    simp [A, weightMatrix]
  simp [relationCoeff, this, A]
  ring

/-- The coefficients of the relation add up to zero. -/
theorem sum_relationCoeff (w : Fin (n + 2) → Splx n) : ∑ i, relationCoeff w i = 0 :=
  calc ∑ i, relationCoeff w i = ∑ i, ∑ l, relationCoeff w i * w i l :=
        Finset.sum_congr rfl fun i _ => by
          rw [← Finset.mul_sum, stdSimplex.sum_eq_one (w i), mul_one]
    _ = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun l _ => sum_relationCoeff_mul w l

/-- A point is in the piece opposite the `i`-th point exactly when it has a nonnegative
representation with `i`-th coefficient zero. -/
theorem mem_image_pieceMap_iff {w : Fin (n + 2) → Splx n} {i : Fin (n + 2)} {y : Fin n → ℝ} :
    y ∈ pieceMap (w ∘ i.succAbove) '' affineSimplex n
      ↔ ∃ b, IsRepresentation w y b ∧ (∀ j, 0 ≤ b j) ∧ b i = 0 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨i.insertNth 0 (baryCoords x), ⟨?_, fun l => ?_⟩, fun j => ?_, by simp⟩
    · simp [Fin.sum_univ_succAbove _ i, sum_baryCoords]
    · simp [Fin.sum_univ_succAbove _ i, pieceMap]
    · induction j using Fin.succAboveCases i with
      | x => simp
      | p k => simpa using baryCoords_nonneg hx k
  · rintro ⟨b, ⟨hsum, hb⟩, h₀, hi⟩
    rw [Fin.sum_univ_succAbove _ i, hi, zero_add] at hsum
    refine ⟨Fin.tail (b ∘ i.succAbove), tail_mem_affineSimplex (fun k => h₀ _) hsum, ?_⟩
    funext l
    have hl := hb l
    rw [Fin.sum_univ_succAbove _ i, hi, zero_mul, zero_add] at hl
    simp [pieceMap, baryCoords_tail (b := b ∘ i.succAbove) hsum, hl]

/-- When some minor is nonzero, two representations differ by a multiple of the relation. -/
theorem IsRepresentation.exists_eq_add {w : Fin (n + 2) → Splx n} {y : Fin n → ℝ}
    {b b' : Fin (n + 2) → ℝ} (hb : IsRepresentation w y b) (hb' : IsRepresentation w y b')
    {k : Fin (n + 2)} (hk : relationCoeff w k ≠ 0) :
    ∃ t, ∀ j, b' j = b j + t * relationCoeff w j := by
  set c := relationCoeff w
  refine ⟨(b' k - b k) / c k, ?_⟩
  set t := (b' k - b k) / c k
  set d : Fin (n + 2) → ℝ := fun j => b' j - b j - t * c j
  have hd : ∀ g : Fin (n + 2) → ℝ,
      ∑ j, d j * g j = (∑ j, b' j * g j) - (∑ j, b j * g j) - t * ∑ j, c j * g j := fun g => by
    simp only [d, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  have hdl : ∀ l, ∑ j, d j * w j l = 0 := by
    intro l
    induction l using Fin.cases with
    | zero =>
      have h0 : ∀ j, w j 0 = 1 - ∑ m : Fin n, w j m.succ := fun j => by
        have := stdSimplex.sum_eq_one (w j)
        rw [Fin.sum_univ_succ] at this
        linarith
      simp only [h0, mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hsum : ∑ j, d j = 0 := by
        have := hd fun _ => 1
        simp only [mul_one] at this
        rw [this, hb.1, hb'.1, sum_relationCoeff]
        ring
      rw [hsum, Finset.sum_eq_zero fun m _ => ?_, sub_zero]
      rw [hd fun j => w j m.succ, hb.2, hb'.2, sum_relationCoeff_mul]
      ring
    | succ m =>
      rw [hd fun j => w j m.succ, hb.2, hb'.2, sum_relationCoeff_mul]
      ring
  have hdk : d k = 0 := by
    simp [d, t, div_mul_cancel₀ _ hk]
  have hv : (d ∘ k.succAbove) ᵥ* weightMatrix (w ∘ k.succAbove) = 0 := by
    funext l
    have := hdl l
    rw [Fin.sum_univ_succAbove _ k, hdk, zero_mul, zero_add] at this
    simpa [vecMul, dotProduct, weightMatrix] using this
  have hdet : (weightMatrix (w ∘ k.succAbove)).det ≠ 0 := right_ne_zero_of_mul hk
  have hzero := congrFun (eq_zero_of_vecMul_eq_zero hdet hv)
  intro j
  have hj : d j = 0 := by
    induction j using Fin.succAboveCases k with
    | x => exact hdk
    | p m => exact hzero m
  linarith

/-- On a segment of nonnegative tuples, no point of which has two zero entries, exactly one entry
of positive slope becomes zero. -/
theorem exists_forall_iff_eq_of_line {ι : Type*} [Fintype ι] (b c : ι → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hc : ∃ i, 0 < c i)
    (honly : ∀ t, (∀ j, 0 ≤ b j + t * c j) →
      ∀ i j, b i + t * c i = 0 → b j + t * c j = 0 → i = j) :
    ∃ a, ∀ i, (0 < c i ∧ ∃ t, (∀ j, 0 ≤ b j + t * c j) ∧ b i + t * c i = 0) ↔ i = a := by
  classical
  obtain ⟨a, ha, hmax⟩ := (Finset.univ.filter fun i => 0 < c i).exists_max_image
    (fun i => -b i / c i) (by simpa [Finset.filter_nonempty_iff] using hc)
  have hca : 0 < c a := (Finset.mem_filter.1 ha).2
  set t₀ := -b a / c a
  have ha₀ : b a + t₀ * c a = 0 := by simp [t₀, div_mul_cancel₀ _ hca.ne']
  have hnonneg : ∀ j, 0 ≤ b j + t₀ * c j := fun j => by
    rcases lt_or_ge 0 (c j) with hj | hj
    · linarith [(div_le_iff₀ hj).1 (hmax j (by simpa using hj))]
    · have : t₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hb a]) hca.le
      nlinarith [hb j]
  refine ⟨a, fun i => ⟨fun ⟨hci, t, ht, hti⟩ => ?_, ?_⟩⟩
  · have h1 : t ≤ t₀ := by
      refine le_trans (le_of_eq ?_) (hmax i (by simpa using hci))
      rw [eq_div_iff hci.ne']
      linarith
    have h2 : t₀ ≤ t := by
      rw [div_le_iff₀ hca]
      linarith [ht a]
    obtain rfl : t = t₀ := le_antisymm h1 h2
    exact honly _ ht i a hti ha₀
  · rintro rfl
    exact ⟨hca, t₀, hnonneg, ha₀⟩

/-- The union of the pieces with a repeated vertex. -/
def degenerateLocus (w : Fin (n + 2) → Splx n) : Set (Fin n → ℝ) :=
  ⋃ (u : Fin (n + 1) → Fin (n + 2)) (_ : ¬ Function.Injective u),
    pieceMap (w ∘ u) '' affineSimplex n

/-- The pieces with a repeated vertex form a null set. -/
theorem volume_degenerateLocus (w : Fin (n + 2) → Splx n) : volume (degenerateLocus w) = 0 := by
  refine measure_iUnion_null fun u => measure_iUnion_null fun hu => ?_
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.1 hu
  refine volume_image_pieceMap_eq_zero (det_zero_of_row_eq hne ?_)
  funext l
  simp [weightMatrix, hab]

/-- Off the degenerate locus a nonnegative representation has at most one zero coefficient. -/
theorem eq_of_notMem_degenerateLocus {w : Fin (n + 2) → Splx n} {y : Fin n → ℝ}
    (hy : y ∉ degenerateLocus w) {b : Fin (n + 2) → ℝ} (hb : IsRepresentation w y b)
    (h₀ : ∀ j, 0 ≤ b j) {p q : Fin (n + 2)} (hp : b p = 0) (hq : b q = 0) : p = q := by
  classical
  by_contra hne
  obtain ⟨r, hr⟩ : ∃ r, b r ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    simpa [h] using hb.1
  obtain ⟨m₁, hm₁⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
  obtain ⟨m₂, hm₂⟩ := Fin.exists_succAbove_eq (y := p) (x := r) fun h => hr (h ▸ hp)
  let u : Fin (n + 1) → Fin (n + 2) := fun m => if m = m₁ then r else p.succAbove m
  have hm : m₂ ≠ m₁ := fun h => hr (by rw [← hm₂, h, hm₁, hq])
  have hu : ¬ Function.Injective u := fun h => hm (h (by simp [u, hm, hm₂]))
  refine hy (mem_iUnion₂.2 ⟨u, hu, Fin.tail (b ∘ p.succAbove), ?_⟩)
  obtain ⟨hsum, hsum'⟩ := hb
  rw [Fin.sum_univ_succAbove _ p, hp, zero_add] at hsum
  refine ⟨tail_mem_affineSimplex (fun k => h₀ _) hsum, funext fun l => ?_⟩
  simp only [pieceMap, baryCoords_tail (b := b ∘ p.succAbove) hsum]
  rw [← hsum' l, Fin.sum_univ_succAbove _ p, hp, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : m = m₁
  · simp [h, hm₁, hq]
  · simp [u, h]

/-- Off the degenerate locus the signs of the pieces through a point add up to zero. -/
theorem sum_sign_indicator_eq_zero (w : Fin (n + 2) → Splx n) {y : Fin n → ℝ}
    (hy : y ∉ degenerateLocus w) :
    ∑ i, (pieceMap (w ∘ i.succAbove) '' affineSimplex n).indicator
      (fun _ => Real.sign (relationCoeff w i)) y = 0 := by
  classical
  set c := relationCoeff w
  by_cases hall : ∀ i, c i = 0
  · simp [hall]
  obtain ⟨k, hk⟩ := not_forall.1 hall
  by_cases hb : ∃ b, IsRepresentation w y b ∧ ∀ j, 0 ≤ b j
  swap
  · refine Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun hi => hb ?_) _
    obtain ⟨b, h, h₀, -⟩ := mem_image_pieceMap_iff.1 hi
    exact ⟨b, h, h₀⟩
  obtain ⟨b, hrep, h₀⟩ := hb
  have hline : ∀ t, IsRepresentation w y fun j => b j + t * c j := fun t => by
    refine ⟨?_, fun l => ?_⟩
    · rw [Finset.sum_add_distrib, hrep.1, ← Finset.mul_sum, sum_relationCoeff, mul_zero,
        add_zero]
    · simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hrep.2,
        sum_relationCoeff_mul, c, mul_zero, add_zero]
  have hmem : ∀ i, y ∈ pieceMap (w ∘ i.succAbove) '' affineSimplex n
      ↔ ∃ t, (∀ j, 0 ≤ b j + t * c j) ∧ b i + t * c i = 0 := fun i => by
    rw [mem_image_pieceMap_iff]
    refine ⟨fun ⟨b', h', h₀', hi⟩ => ?_, fun ⟨t, ht, hi⟩ => ⟨_, hline t, ht, hi⟩⟩
    obtain ⟨t, ht⟩ := hrep.exists_eq_add h' hk
    exact ⟨t, fun j => ht j ▸ h₀' j, ht i ▸ hi⟩
  obtain ⟨p, hp⟩ : ∃ i, 0 < c i := by
    obtain ⟨i, -, hi⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero c
      (sum_relationCoeff w) ⟨k, Finset.mem_univ k, hk⟩
    exact ⟨i, hi⟩
  obtain ⟨q, hq⟩ : ∃ i, 0 < -c i := by
    obtain ⟨i, -, hi⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero (fun i => -c i)
      (by simp [c, sum_relationCoeff]) ⟨k, Finset.mem_univ k, by simpa using hk⟩
    exact ⟨i, hi⟩
  obtain ⟨a, ha⟩ := exists_forall_iff_eq_of_line b c h₀ ⟨p, hp⟩ fun t ht i j =>
    eq_of_notMem_degenerateLocus hy (hline t) ht
  obtain ⟨z, hz⟩ := exists_forall_iff_eq_of_line b (-c) h₀ ⟨q, hq⟩ fun t ht i j hi hj =>
    eq_of_notMem_degenerateLocus hy (hline (-t))
      (fun j => by simpa [mul_neg] using ht j) (p := i) (q := j)
      (by simpa [mul_neg] using hi) (by simpa [mul_neg] using hj)
  obtain ⟨hca, hta⟩ := (ha a).2 rfl
  obtain ⟨hcz, t, ht, htz⟩ := (hz z).2 rfl
  simp only [Pi.neg_apply, mul_neg, Left.neg_pos_iff] at hcz ht htz
  have haz : a ≠ z := fun h => by subst h; linarith
  have hmz : y ∈ pieceMap (w ∘ z.succAbove) '' affineSimplex n :=
    (hmem z).2 ⟨-t, fun j => by linarith [ht j], by linarith⟩
  rw [Fintype.sum_eq_add a z haz, indicator_of_mem ((hmem a).2 hta), indicator_of_mem hmz,
    Real.sign_of_pos hca, Real.sign_of_neg hcz, add_neg_cancel]
  rintro i ⟨hia, hiz⟩
  refine indicator_apply_eq_zero.2 fun hi => Real.sign_eq_zero_iff.2 ?_
  obtain ⟨s, hs, hsi⟩ := (hmem i).1 hi
  rcases lt_trichotomy (c i) 0 with h | h | h
  · refine absurd ((hz i).1 ⟨by simpa using h, -s, fun j => ?_, ?_⟩) hiz
    · simpa using hs j
    · simpa using hsi
  · exact h
  · exact absurd ((ha i).1 ⟨h, s, hs, hsi⟩) hia

/-- **The cocycle identity**: the signed integrals over the faces of a tuple of `n + 2` points
add up to zero. -/
theorem sum_pieceIntegral_eq_zero {f : (Fin n → ℝ) → E} (hf : IntegrableOn f (affineSimplex n))
    (w : Fin (n + 2) → Splx n) :
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • pieceIntegral f (w ∘ i.succAbove) = 0 := by
  have hsign : ∀ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • pieceIntegral f (w ∘ i.succAbove)
      = ∫ y, Real.sign (relationCoeff w i) •
          (pieceMap (w ∘ i.succAbove) '' affineSimplex n).indicator f y := fun i => by
    rw [integral_smul, integral_indicator (measurableSet_image_pieceMap _),
      pieceIntegral_eq_sign_smul, relationCoeff]
    rcases neg_one_pow_eq_or ℝ (i : ℕ) with h | h
    · have h' : (-1 : ℤ) ^ (i : ℕ) = 1 := by exact_mod_cast h
      simp [h, h']
    · have h' : (-1 : ℤ) ^ (i : ℕ) = -1 := by exact_mod_cast h
      simp [h, h', Real.sign_neg]
  rw [Finset.sum_congr rfl fun i _ => hsign i, ← integral_finsetSum]
  · refine integral_eq_zero_of_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_degenerateLocus w)] with y hy
    calc ∑ i, Real.sign (relationCoeff w i) •
          (pieceMap (w ∘ i.succAbove) '' affineSimplex n).indicator f y
        = (∑ i, (pieceMap (w ∘ i.succAbove) '' affineSimplex n).indicator
            (fun _ => Real.sign (relationCoeff w i)) y) • f y := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : y ∈ pieceMap (w ∘ i.succAbove) '' affineSimplex n <;> simp [h]
      _ = 0 := by rw [sum_sign_indicator_eq_zero w hy, zero_smul]
  · intro i _
    refine Integrable.fun_smul _ ((hf.mono_set ?_).integrable_indicator
      (measurableSet_image_pieceMap _))
    exact image_subset_iff.2 fun x hx => pieceMap_mem _ hx

end VolumeConjecture.Expansion
