/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.Eval
import Canon.PlaneCurve.OblomkovShende.Proofs.Branches.RootDisc
import Canon.PlaneCurve.SingularityLink

/-!
# Unitary coordinates

A unit vector `w` of `ℂ²` completes to unitary coordinates in which it is `(0, 1)`.  For `w` off
the tangent cone of a germ, and when the derivative of the germ along `w` has no small zero on
the curve but the origin, the zeros lie in a cone over a small disc.

## Main declarations

* `SkeinStructure.PlaneCurve.toReal`, `rotate`, `unrotate`, `herm`.
* `SkeinStructure.PlaneCurve.exists_rootDisc_germFun`.
-/

open Metric MvPowerSeries
open scoped ContDiff ComplexConjugate

noncomputable section

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve

/-- The point of `ℝ⁴` with given complex coordinates. -/
def toRealLinear : (ℂ × ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun q := WithLp.toLp 2 ![q.1.re, q.1.im, q.2.re, q.2.im]
  map_add' q q' := by
    ext i
    fin_cases i <;> simp
  map_smul' c q := by
    ext i
    fin_cases i <;> simp

/-- The point of `ℝ⁴` with given complex coordinates, as a continuous linear map. -/
def toReal : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) := LinearMap.toContinuousLinearMap toRealLinear

/-- The complex coordinates of the real point of a pair are the pair. -/
theorem complexCoords_toReal (q : ℂ × ℂ) : complexCoords (toReal q) = ![q.1, q.2] := by
  funext j
  fin_cases j <;> simp [complexCoords, toReal, toRealLinear]

/-- The real point of the complex coordinates of a point is the point. -/
theorem toReal_complexCoords (p : EuclideanSpace ℝ (Fin 4)) :
    toReal (complexCoords p 0, complexCoords p 1) = p := by
  ext i
  fin_cases i <;> simp [complexCoords, toReal, toRealLinear]

/-- A pair is determined by its real point. -/
theorem toReal_injective : Function.Injective toReal := fun q q' h => by
  have e := congrArg complexCoords h
  rw [complexCoords_toReal, complexCoords_toReal] at e
  exact Prod.ext (congrFun e 0) (congrFun e 1)

/-- The Hermitian product of `ℂ²`, conjugate linear in the first argument. -/
def herm (q q' : ℂ × ℂ) : ℂ := conj q.1 * q'.1 + conj q.2 * q'.2

/-- The Hermitian product in the real coordinates. -/
theorem sum_conj_complexCoords_toReal (q q' : ℂ × ℂ) :
    ∑ j, conj (complexCoords (toReal q) j) * complexCoords (toReal q') j = herm q q' := by
  simp [complexCoords_toReal, herm, Fin.sum_univ_two]

/-- The squared norm of the real point is the Hermitian square. -/
theorem norm_toReal_sq (q : ℂ × ℂ) : ‖toReal q‖ ^ 2 = (herm q q).re := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [toReal, toRealLinear, herm, sq]
  ring

/-- The Hermitian square of the complex coordinates is the squared norm. -/
theorem norm_sq_complexCoords (p : EuclideanSpace ℝ (Fin 4)) :
    (herm (complexCoords p 0, complexCoords p 1) (complexCoords p 0, complexCoords p 1)).re =
      ‖p‖ ^ 2 := by
  rw [← norm_toReal_sq, toReal_complexCoords]

/-- A bound on the Hermitian square bounds the norm. -/
theorem norm_le_of_herm_le {q : ℂ × ℂ} {s : ℝ} (hs : 0 ≤ s) (h : (herm q q).re ≤ s ^ 2) :
    ‖q‖ ≤ s := by
  have h' : ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 ≤ s ^ 2 := by
    simpa [herm, Complex.sq_norm, Complex.normSq_apply] using h
  refine max_le ?_ ?_ <;> nlinarith [norm_nonneg q.1, norm_nonneg q.2]

/-- The complex linear map of `ℂ²` with given columns `(-conj w₁, conj w₀)` and `(w₀, w₁)`. -/
def rotate (w : ℂ × ℂ) : (ℂ × ℂ) →L[ℂ] ℂ × ℂ :=
  ((-conj w.2) • ContinuousLinearMap.fst ℂ ℂ ℂ + w.1 • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
    (conj w.1 • ContinuousLinearMap.fst ℂ ℂ ℂ + w.2 • ContinuousLinearMap.snd ℂ ℂ ℂ)

/-- The adjoint of `rotate w`, its inverse when `w` is a unit vector. -/
def unrotate (w q : ℂ × ℂ) : ℂ × ℂ :=
  (-w.2 * q.1 + w.1 * q.2, conj w.1 * q.1 + conj w.2 * q.2)

/-- The rotation in coordinates. -/
theorem rotate_apply (w q : ℂ × ℂ) :
    rotate w q = (-conj w.2 * q.1 + w.1 * q.2, conj w.1 * q.1 + w.2 * q.2) := by
  simp [rotate]

/-- The rotation takes the axis to the chosen unit vector. -/
theorem rotate_axis (w : ℂ × ℂ) : rotate w (0, 1) = w := by simp [rotate_apply]

variable {w : ℂ × ℂ}

/-- The Hermitian square of a unit vector is one. -/
theorem herm_self_of_unit (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1) :
    conj w.1 * w.1 + conj w.2 * w.2 = 1 := by
  rw [Complex.conj_mul', Complex.conj_mul']
  exact_mod_cast hw

/-- The inverse rotation is a right inverse. -/
theorem rotate_unrotate (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1) (q : ℂ × ℂ) :
    rotate w (unrotate w q) = q := by
  have h := herm_self_of_unit hw
  simp only [rotate_apply, unrotate]
  refine Prod.ext ?_ ?_
  · linear_combination q.1 * h
  · linear_combination q.2 * h

/-- The inverse rotation is a left inverse. -/
theorem unrotate_rotate (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1) (q : ℂ × ℂ) :
    unrotate w (rotate w q) = q := by
  have h := herm_self_of_unit hw
  simp only [rotate_apply, unrotate]
  refine Prod.ext ?_ ?_
  · linear_combination q.1 * h
  · linear_combination q.2 * h

/-- The rotation keeps the Hermitian product. -/
theorem herm_rotate (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1) (q q' : ℂ × ℂ) :
    herm (rotate w q) (rotate w q') = herm q q' := by
  have h := herm_self_of_unit hw
  simp only [rotate_apply, herm, map_add, map_mul, map_neg, Complex.conj_conj]
  linear_combination (conj q.1 * q'.1 + conj q.2 * q'.2) * h

/-- The rotation at most doubles the norm. -/
theorem norm_rotate_le (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1) (q : ℂ × ℂ) :
    ‖rotate w q‖ ≤ 2 * ‖q‖ := by
  refine norm_le_of_herm_le (by positivity) ?_
  rw [herm_rotate hw]
  have h1 := norm_fst_le q
  have h2 := norm_snd_le q
  have h : (herm q q).re = ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
    simp [herm, Complex.sq_norm, Complex.normSq_apply]
  rw [h]
  nlinarith [norm_nonneg q.1, norm_nonneg q.2]

/-- A unit vector off the tangent cone. -/
theorem exists_unit_form_ne_zero {f : convergentSeries} {n : ℕ} (hn : IsOrder f n) :
    ∃ w : ℂ × ℂ, ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1 ∧ form f n w ≠ 0 := by
  obtain ⟨t, ht⟩ := hn.exists_form_ne_zero
  set c : ℝ := (√(1 + ‖t‖ ^ 2))⁻¹ with hc
  have hpos : 0 < 1 + ‖t‖ ^ 2 := by positivity
  refine ⟨((c : ℂ) * 1, (c : ℂ) * t), ?_, ?_⟩
  · simp only [norm_mul, Complex.norm_real, mul_one, mul_pow, Real.norm_eq_abs, sq_abs, hc,
      inv_pow, Real.sq_sqrt hpos.le]
    field_simp
  · rw [form_mul]
    refine mul_ne_zero (pow_ne_zero _ ?_) ht
    simp only [ne_eq, Complex.ofReal_eq_zero, hc, _root_.inv_eq_zero]
    positivity

/-- A homogeneous part is continuous. -/
theorem continuous_form (f : convergentSeries) (n : ℕ) : Continuous (form f n) :=
  continuous_finsetSum _ fun i _ =>
    (continuous_const.mul (continuous_fst.pow i)).mul (continuous_snd.pow (n - i))

open Polynomial in
/-- The form of degree `n` in the new coordinates, as a polynomial in the slope. -/
theorem exists_polynomial_form_rotate (f : convergentSeries) (n : ℕ) (w : ℂ × ℂ) :
    ∃ Q : ℂ[X], ∀ t : ℂ, Q.eval t = form f n (rotate w (1, t)) :=
  ⟨∑ i ∈ Finset.range (n + 1), Polynomial.C (MvPowerSeries.coeff (pairIndex i (n - i)) f.1) *
    (Polynomial.C (-conj w.2) + Polynomial.C w.1 * Polynomial.X) ^ i *
      (Polynomial.C (conj w.1) + Polynomial.C w.2 * Polynomial.X) ^ (n - i), fun t => by
    simp [form, rotate_apply, Polynomial.eval_finsetSum]⟩

/-- **The zeros of a germ lie in a cone over a small disc**, in unitary coordinates adapted to a
direction off the tangent cone along which the derivative has no small zero on the curve. -/
theorem exists_rootDisc_germFun {f : convergentSeries} {n : ℕ} (hn : IsOrder f n)
    (h0 : constantCoeff f.1 = 0) (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1) (hform : form f n w ≠ 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hreg : ∀ p : ℂ × ℂ, p ≠ 0 → ‖p‖ < δ → germFun f p = 0 →
      germFun (partialDeriv 0 f) p * w.1 + germFun (partialDeriv 1 f) p * w.2 ≠ 0) :
    Nonempty (RootDisc (germFun f ∘ rotate w)) := by
  obtain ⟨R, hR, hconv⟩ := exists_convergesOn f
  obtain ⟨K, hK, hbound⟩ := exists_bound_sub_form hconv hn (half_pos hR) (half_lt_self hR)
  obtain ⟨Q, hQ⟩ := exists_polynomial_form_rotate f n w
  have hlt : ∀ {p : ℂ × ℂ}, ‖p‖ < min (R / 4) (δ / 2) →
      ‖rotate w p‖ < R / 2 ∧ ‖rotate w p‖ < δ := fun {p} hp => by
    have := norm_rotate_le hw p
    rw [lt_min_iff] at hp
    constructor <;> linarith [hp.1, hp.2]
  refine exists_rootDisc (φ := form f n ∘ rotate w) (K := K * 2 ^ (n + 1))
    (lt_min (by positivity : 0 < R / 4) (by positivity : 0 < δ / 2)) ?_ (hn.pos h0)
    ((continuous_form f n).comp (rotate w).continuous) (fun c a b => ?_)
    (by simpa [rotate_axis] using hform) hQ (fun p hp => ?_) (fun p hp0 hp h => ?_)
  · exact (contDiffOn_germFun hconv).comp (rotate w).contDiff.contDiffOn fun p hp =>
      mem_ball_zero_iff.2 ((hlt (mem_ball_zero_iff.1 hp)).1.trans (half_lt_self hR))
  · simp only [Function.comp_apply]
    rw [show ((c * a, c * b) : ℂ × ℂ) = c • (a, b) by simp, map_smul]
    obtain ⟨a', b'⟩ := rotate w (a, b)
    exact form_mul f n c a' b'
  · calc ‖germFun f (rotate w p) - form f n (rotate w p)‖
        ≤ K * ‖rotate w p‖ ^ (n + 1) := hbound _ (hlt hp).1.le
      _ ≤ K * (2 * ‖p‖) ^ (n + 1) := by gcongr; exact norm_rotate_le hw p
      _ = K * 2 ^ (n + 1) * ‖p‖ ^ (n + 1) := by rw [mul_pow]; ring
  · have hne : rotate w p ≠ 0 := fun h' => hp0 (by
      rw [← unrotate_rotate hw p, h']
      simp [unrotate])
    have hd := (hasFDerivAt_germFun hconv ((hlt hp).1.trans (half_lt_self hR))).comp p
      (rotate w).hasFDerivAt
    rw [hd.fderiv]
    simpa [rotate_axis] using hreg _ hne (hlt hp).2 h

end SkeinStructure.PlaneCurve
