/-
Tests for the equations of the character variety of the `(-2, 3, 2n + 1)`-pretzel knots.
-/
import Canon.Lemmas.Links3.CharacterVariety.PretzelTwoThree
import Canon.Published3.CharacterVariety.PretzelTwoThree
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic

/-!
# Tests for the character variety of the `(-2, 3, 2n + 1)`-pretzel knots
-/

noncomputable section

namespace Published3.PretzelTwoThree.Sanity

open MvPolynomial Matrix

/-- The addition formula of the polynomials `S_k`. -/
theorem chebyshev_add (m k : ℤ) : Polynomial.Chebyshev.S ℂ (m + k) =
    Polynomial.Chebyshev.S ℂ m * Polynomial.Chebyshev.S ℂ k -
      Polynomial.Chebyshev.S ℂ (m - 1) * Polynomial.Chebyshev.S ℂ (k - 1) := by
  induction k using Polynomial.Chebyshev.induct with
  | zero => simp
  | one => simp [Polynomial.Chebyshev.S_add_one, mul_comm]
  | add_two k ih1 ih2 =>
    have h₁ := Polynomial.Chebyshev.S_add_two ℂ (m + k)
    have h₂ := Polynomial.Chebyshev.S_add_two ℂ (k - 1)
    have h₃ := Polynomial.Chebyshev.S_add_two ℂ k
    linear_combination (norm := ring_nf) h₁ + (Polynomial.X : Polynomial ℂ) * ih1 - ih2 -
      Polynomial.Chebyshev.S ℂ m * h₃ + Polynomial.Chebyshev.S ℂ (m - 1) * h₂
  | neg_add_one k ih1 ih2 =>
    have h₁ := Polynomial.Chebyshev.S_add_two ℂ (m + (-k - 1))
    have h₂ := Polynomial.Chebyshev.S_add_two ℂ (-k - 2)
    have h₃ := Polynomial.Chebyshev.S_add_two ℂ (-k - 1)
    linear_combination (norm := ring_nf) h₁ + (Polynomial.X : Polynomial ℂ) * ih1 - ih2 -
      Polynomial.Chebyshev.S ℂ m * h₃ + Polynomial.Chebyshev.S ℂ (m - 1) * h₂

/-- The value of `S_k` at `y`. -/
def s (y : ℂ) (k : ℤ) : ℂ := (Polynomial.Chebyshev.S ℂ k).eval y

/-- The recursion of the values. -/
theorem s_add_one (y : ℂ) (k : ℤ) : s y (k + 1) = y * s y k - s y (k - 1) := by
  simp [s, Polynomial.Chebyshev.S_add_one]

/-- The value of `S_k` as a polynomial in the variables. -/
theorem eval_chebyshevY (v : Fin 3 → ℂ) (k : ℤ) : eval v (chebyshevY k) = s (v 1) k := by
  have h := map_chebyshevY (aeval v : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] ℂ) k
  rw [aeval_X, Polynomial.coe_aeval_eq_eval] at h
  exact h

/-- The value of `P`. -/
theorem eval_traceP (x y z : ℂ) : eval ![x, y, z] traceP =
    x - x * y + (-3 + x ^ 2 + y ^ 2) * z - x * y * z ^ 2 + z ^ 3 := by
  simp [traceP]

/-- The value of `Q_n`. -/
theorem eval_traceQ (n : ℤ) (x y z : ℂ) : eval ![x, y, z] (traceQ n) =
    s y (n - 2) + s y (n - 3) - s y (n - 4) - s y (n - 5) - s y (n - 2) * x ^ 2 +
      (s y (n - 1) + s y (n - 3) + s y (n - 4)) * x * z -
      (s y (n - 2) + s y (n - 3)) * z ^ 2 := by
  simp [traceQ, eval_chebyshevY]

/-- The values of `S_k` near `k = n`, in terms of two of them. -/
theorem s_values (y : ℂ) (n : ℤ) :
    s y (n - 1) = y * s y (n - 2) - s y (n - 3) ∧
    s y n = y * (y * s y (n - 2) - s y (n - 3)) - s y (n - 2) ∧
    s y (n - 4) = y * s y (n - 3) - s y (n - 2) ∧
    s y (n - 5) = y * (y * s y (n - 3) - s y (n - 2)) - s y (n - 3) ∧
    s y (2 * n - 3) = s y (n - 2) * (y * s y (n - 2) - 2 * s y (n - 3)) ∧
    s y (n - 2) ^ 2 - y * s y (n - 2) * s y (n - 3) + s y (n - 3) ^ 2 = 1 := by
  have h₁ : s y (n - 1) = y * s y (n - 2) - s y (n - 3) := by
    convert s_add_one y (n - 2) using 2 <;> ring_nf
  have h₂ : s y n = y * s y (n - 1) - s y (n - 2) := by
    convert s_add_one y (n - 1) using 2 <;> ring_nf
  have h₃ : s y (n - 2) = y * s y (n - 3) - s y (n - 4) := by
    convert s_add_one y (n - 3) using 2 <;> ring_nf
  have h₄ : s y (n - 3) = y * s y (n - 4) - s y (n - 5) := by
    convert s_add_one y (n - 4) using 2 <;> ring_nf
  have h₅ : s y (2 * n - 3) = s y (n - 2) * s y (n - 1) - s y (n - 3) * s y (n - 2) := by
    have h := congrArg (Polynomial.eval y) (chebyshev_add (n - 2) (n - 1))
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul] at h
    convert h using 2 <;> ring_nf <;> rfl
  have h₆ : s y (n - 3) ^ 2 + s y (n - 2) ^ 2 - y * s y (n - 3) * s y (n - 2) = 1 := by
    have h := congrArg (Polynomial.eval y) (Polynomial.Chebyshev.S_sq_add_S_sq ℂ (n - 3))
    rw [show n - 3 + 1 = n - 2 by ring] at h
    simpa [s] using h
  refine ⟨h₁, by rw [h₂, h₁], ?_, ?_, ?_, ?_⟩
  · linear_combination h₃
  · linear_combination h₄ + y * h₃
  · rw [h₅, h₁]
    ring
  · linear_combination h₆

/-- The value of the resultant is the resultant of the values. -/
theorem eval_traceResultant (n : ℤ) (v : Fin 2 → ℂ) : eval v (traceResultant n) =
    ((inZ traceP).map (eval v)).resultant ((inZ (traceQ n)).map (eval v)) 3 2 := by
  rw [Polynomial.resultant_map_map, traceResultant, natDegree_inZ_traceP, natDegree_inZ_traceQ]

/-- The value of the resultant in terms of the `S_k`. -/
theorem eval_traceResultant_eq (n : ℤ) (x y : ℂ) : eval ![x, y] (traceResultant n) =
    (y + 2 - x ^ 2) * (s y (n - 2) * x ^ 4 +
      ((s y (n - 2) ^ 2 + 2) * (s y (n - 1) - s y n) - (y + 5) * s y (n - 2)) * x ^ 2 +
      (s y n + s y (n - 1)) * (s y (2 * n - 3) + s y 2)) := by
  have hs (k : ℤ) : eval ![x, y] (chebyshev k) = s y k :=
    (map_chebyshev (aeval ![x, y]) k).trans (by simp [s])
  obtain ⟨h₁, h₂, h₄, h₅, h₆, h₇⟩ := s_values y n
  have h₃ : s y 2 = y ^ 2 - 1 := by simp [s, Polynomial.Chebyshev.S_two]
  rw [traceResultant_eq_det n rfl rfl rfl rfl rfl rfl rfl, RingHom.map_det]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, hs]
  rw [h₁, h₂, h₄, h₅, h₆, h₃]
  generalize s y (n - 2) = A at *
  generalize s y (n - 3) = B at *
  linear_combination (y + 2 - x ^ 2) * (A * x ^ 4 - 2 * A * x ^ 2 * y ^ 2 + A * x ^ 2 * y -
    3 * A * x ^ 2 + A * y ^ 4 + A * y ^ 3 - 2 * A * y ^ 2 - A * y + A + 2 * B * x ^ 2 * y -
    2 * B * x ^ 2 - B * y ^ 3 - B * y ^ 2 + B * y + B) * h₇

/-- The value of `T_k` at `y`: it is `u ^ k + u ^ (-k)` for `y = u + u⁻¹`. -/
def c (y : ℂ) (k : ℤ) : ℂ := (Polynomial.Chebyshev.C ℂ k).eval y

/-- **The resultant in terms of the `T_k`**, as in the source. -/
theorem mul_eval_traceResultant (n : ℤ) (x y : ℂ) :
    (y ^ 2 - 4) * (y + 2) * eval ![x, y] (traceResultant n) =
      (y + 2 - x ^ 2) * (c y (3 * n) + 3 * c y (3 * n - 1) + 3 * c y (3 * n - 2) +
        c y (3 * n - 3) + c y (n + 5) + 3 * c y (n + 4) + 3 * c y (n + 3) + c y (n + 2) -
        2 * c y (n - 1) - 6 * c y (n - 2) - 6 * c y (n - 3) - 2 * c y (n - 4) +
        x ^ 2 * (-c y (3 * n - 1) - c y (3 * n - 2) - 2 * c y (n + 3) - 3 * c y (n + 2) -
          c y (n + 1) - 5 * c y n - 2 * c y (n - 1) + 8 * c y (n - 2) + 6 * c y (n - 3) +
          c y (n - 4)) +
        x ^ 4 * (c y (n + 1) + 2 * c y n - 2 * c y (n - 2) - c y (n - 3))) := by
  have h (k : ℤ) : c y k = 2 * s y k - y * s y (k - 1) := by
    simp [c, s, Polynomial.Chebyshev.C_eq_S_sub_X_mul_S]
  have hc (j k l : ℤ) (hk : k = j + 1) (hl : l = j + 2) : c y l = y * c y k - c y j := by
    simp [c, Polynomial.Chebyshev.C_add_two, hk, hl]
  have hm (j k : ℤ) : c y (j + k) = c y j * c y k - c y (j - k) := by
    have h' := congrArg (Polynomial.eval y) (Polynomial.Chebyshev.C_mul_C ℂ j k)
    rw [Polynomial.eval_mul, Polynomial.eval_add] at h'
    exact eq_sub_of_add_eq h'.symm
  have h0 : c y 0 = 2 := by simp [c]
  have h2n : c y (2 * n) = c y n ^ 2 - 2 := by
    rw [two_mul, hm, sub_self, h0, sq]
  have h3 (j : ℤ) : c y (3 * n - j) = (c y n ^ 2 - 2) * c y (n - j) - c y (n + j) := by
    rw [← h2n, show 3 * n - j = 2 * n + (n - j) by ring, hm,
      show 2 * n - (n - j) = n + j by ring]
  have h30 : c y (3 * n) = (c y n ^ 2 - 2) * c y n - c y n := by
    simpa using h3 0
  obtain ⟨h₁, h₂, h₄, h₅, h₆, h₇⟩ := s_values y n
  have hs2 : s y 2 = y ^ 2 - 1 := by simp [s, Polynomial.Chebyshev.S_two]
  have a0 := h n
  have a1 : c y (n - 1) = 2 * s y (n - 1) - y * s y (n - 2) := by
    rw [h, show n - 1 - 1 = n - 2 by ring]
  have e1 := hc (n - 1) n (n + 1) (by ring) (by ring)
  have e2 := hc n (n + 1) (n + 2) rfl rfl
  have e3 := hc (n + 1) (n + 2) (n + 3) (by ring) (by ring)
  have e4 := hc (n + 2) (n + 3) (n + 4) (by ring) (by ring)
  have e5 := hc (n + 3) (n + 4) (n + 5) (by ring) (by ring)
  have d2 : c y (n - 2) = y * c y (n - 1) - c y n := by
    linear_combination hc (n - 2) (n - 1) n (by ring) (by ring)
  have d3 : c y (n - 3) = y * c y (n - 2) - c y (n - 1) := by
    linear_combination hc (n - 3) (n - 2) (n - 1) (by ring) (by ring)
  have d4 : c y (n - 4) = y * c y (n - 3) - c y (n - 2) := by
    linear_combination hc (n - 4) (n - 3) (n - 2) (by ring) (by ring)
  rw [eval_traceResultant_eq, h30, h3, h3, h3, e5, e4, e3, e2, e1, d4, d3, d2, a1, a0, hs2, h₆,
    h₂, h₁]
  generalize s y (n - 2) = A at *
  generalize s y (n - 3) = B at *
  linear_combination (y + 2 - x ^ 2) * (A * x ^ 2 * y ^ 4 + 3 * A * x ^ 2 * y ^ 3 -
    2 * A * x ^ 2 * y ^ 2 - 8 * A * x ^ 2 * y - A * y ^ 5 - 3 * A * y ^ 4 + 2 * A * y ^ 3 +
    8 * A * y ^ 2 - 8 * A * y - 16 * A - B * x ^ 2 * y ^ 3 - 2 * B * x ^ 2 * y ^ 2 + B * y ^ 4 +
    4 * B * y ^ 3 + 4 * B * y ^ 2) * h₇

/-- **The resultant vanishes exactly below the common zeros**: its curve is the projection of the
character variety to the plane of `x` and `y`. -/
theorem eval_traceResultant_eq_zero_iff (n : ℤ) (x y : ℂ) :
    eval ![x, y] (traceResultant n) = 0 ↔
      ∃ z, ∀ p ∈ relationIdeal n, eval ![x, y, z] p = 0 := by
  have hz (z : ℂ) (p : MvPolynomial (Fin 3) ℂ) :
      ((inZ p).map (eval ![x, y])).eval z = eval ![x, y, z] p := by
    have h : (Polynomial.eval₂RingHom (eval ![x, y]) z).comp (inZ : _ →+* _) =
        eval ![x, y, z] := by
      ext i
      · simp
      · fin_cases i <;> simp [inZ]
    rw [Polynomial.eval_map]
    exact DFunLike.congr_fun h p
  have hm : (inZ traceP).Monic := by
    rw [inZ_traceP]
    monicity!
  have h := Polynomial.resultant_eq_prod_eval ((inZ traceP).map (eval ![x, y]))
    ((inZ (traceQ n)).map (eval ![x, y])) 2
    (Polynomial.natDegree_map_le.trans (natDegree_inZ_traceQ n).le) (IsAlgClosed.splits _)
  rw [hm.natDegree_map, natDegree_inZ_traceP, (hm.map _).leadingCoeff, one_pow, one_mul] at h
  rw [eval_traceResultant, h, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  refine exists_congr fun z => ?_
  rw [Polynomial.mem_roots (hm.map _).ne_zero, Polynomial.IsRoot.def, hz, hz]
  refine ⟨fun h p hp => ?_, fun h => ⟨h _ (Ideal.subset_span (by simp)),
    h _ (Ideal.subset_span (by simp))⟩⟩
  have h' : relationIdeal n ≤ RingHom.ker (eval ![x, y, z]) := by
    rw [relationIdeal, Ideal.span_le]
    rintro q (rfl | rfl)
    exacts [h.1, h.2]
  exact h' hp

/-- The powers of a matrix of determinant one. -/
theorem coe_zpow (w : SpecialLinearGroup (Fin 2) ℂ) (n : ℤ) :
    (w ^ n).1 = s w.1.trace (n - 1) • w.1 - s w.1.trace (n - 2) • 1 := by
  have hw := w.det_coe
  rw [det_fin_two] at hw
  induction n using Int.induction_on with
  | zero => simp [s]
  | succ n ih =>
    have h := s_add_one w.1.trace (n - 1)
    rw [sub_add_cancel, show (n : ℤ) - 1 - 1 = n - 2 by ring] at h
    rw [zpow_add_one, SpecialLinearGroup.coe_mul, ih, add_sub_cancel_right,
      show (n : ℤ) + 1 - 2 = n - 1 by ring, h]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two]
    · linear_combination -s (w.1 0 0 + w.1 1 1) (n - 1) * hw
    · ring
    · ring
    · linear_combination -s (w.1 0 0 + w.1 1 1) (n - 1) * hw
  | pred n ih =>
    have h := s_add_one w.1.trace (-n - 2)
    rw [show -(n : ℤ) - 2 + 1 = -n - 1 by ring] at h
    rw [zpow_sub_one, SpecialLinearGroup.coe_mul, ih, SpecialLinearGroup.coe_inv,
      show -(n : ℤ) - 1 - 1 = -n - 2 by ring, show -(n : ℤ) - 1 - 2 = -n - 2 - 1 by ring, h]
    generalize s w.1.trace (-n - 2) = A
    generalize s w.1.trace (-n - 2 - 1) = B
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, adjugate_fin_two]
    · linear_combination ((w.1 0 0 + w.1 1 1) * A - B) * hw
    · ring
    · ring
    · linear_combination ((w.1 0 0 + w.1 1 1) * A - B) * hw

/-- The traces `x`, `y`, `z` of two matrices and of their product. -/
def traces (a w : SpecialLinearGroup (Fin 2) ℂ) : Fin 3 → ℂ :=
  ![a.1.trace, w.1.trace, (a.1 * w.1).trace]

/-- The word `E`. -/
def wordE (a w : SpecialLinearGroup (Fin 2) ℂ) : SpecialLinearGroup (Fin 2) ℂ :=
  a * w * a⁻¹ * w⁻¹ * a⁻¹

/-- The word `F`. -/
def wordF (a w : SpecialLinearGroup (Fin 2) ℂ) : SpecialLinearGroup (Fin 2) ℂ :=
  a⁻¹ * w⁻¹ * a * w * a * w⁻¹

/-- `P` is the trace of `E` minus that of `F`. -/
theorem eval_traceP_traces (a w : SpecialLinearGroup (Fin 2) ℂ) :
    eval (traces a w) traceP = Matrix.trace (wordE a w).1 - Matrix.trace (wordF a w).1 := by
  have hE : Matrix.trace (wordE a w).1 = a.1.trace * a.1.det * w.1.det := by
    simp only [wordE, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv]
    rw [eta_fin_two a.1, eta_fin_two w.1]
    simp only [adjugate_fin_two_of, mul_fin_two, trace_fin_two_of, det_fin_two_of]
    ring
  have hF : Matrix.trace (wordF a w).1 = a.1.trace * w.1.trace * a.1.det * w.1.det +
      3 * (a.1 * w.1).trace * a.1.det * w.1.det - a.1.trace ^ 2 * (a.1 * w.1).trace * w.1.det -
      w.1.trace ^ 2 * (a.1 * w.1).trace * a.1.det +
      a.1.trace * w.1.trace * (a.1 * w.1).trace ^ 2 - (a.1 * w.1).trace ^ 3 := by
    simp only [wordF, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv]
    rw [eta_fin_two a.1, eta_fin_two w.1]
    simp only [adjugate_fin_two_of, mul_fin_two, trace_fin_two_of, det_fin_two_of]
    ring
  rw [hE, hF, a.det_coe, w.det_coe, traces, eval_traceP]
  ring

/-- `Q_n` is the trace of `w ^ n E a` minus that of `F w ^ n a`. -/
theorem eval_traceQ_traces (n : ℤ) (a w : SpecialLinearGroup (Fin 2) ℂ) :
    eval (traces a w) (traceQ n) =
      Matrix.trace (w ^ n * wordE a w * a).1 - Matrix.trace (wordF a w * w ^ n * a).1 := by
  have hE : Matrix.trace ((wordE a w).1 * a.1) = a.1.trace ^ 2 * a.1.det * w.1.det +
      w.1.trace ^ 2 * a.1.det ^ 2 + (a.1 * w.1).trace ^ 2 * a.1.det -
      a.1.trace * w.1.trace * (a.1 * w.1).trace * a.1.det - 2 * a.1.det ^ 2 * w.1.det := by
    simp only [wordE, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv]
    rw [eta_fin_two a.1, eta_fin_two w.1]
    simp only [adjugate_fin_two_of, mul_fin_two, trace_fin_two_of, det_fin_two_of]
    ring
  have hE' : Matrix.trace (w.1 * (wordE a w).1 * a.1) = w.1.trace * a.1.det ^ 2 * w.1.det := by
    simp only [wordE, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv]
    rw [eta_fin_two a.1, eta_fin_two w.1]
    simp only [adjugate_fin_two_of, mul_fin_two, trace_fin_two_of, det_fin_two_of]
    ring
  have hF : Matrix.trace ((wordF a w).1 * a.1) =
      w.1.trace * (a.1.trace * w.1.trace * (a.1 * w.1).trace * a.1.det +
        3 * a.1.det ^ 2 * w.1.det - w.1.trace ^ 2 * a.1.det ^ 2 -
        (a.1 * w.1).trace ^ 2 * a.1.det) - a.1.trace * (a.1 * w.1).trace * a.1.det * w.1.det := by
    simp only [wordF, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv]
    rw [eta_fin_two a.1, eta_fin_two w.1]
    simp only [adjugate_fin_two_of, mul_fin_two, trace_fin_two_of, det_fin_two_of]
    ring
  have hF' : Matrix.trace ((wordF a w).1 * w.1 * a.1) =
      a.1.trace * w.1.trace * (a.1 * w.1).trace * a.1.det * w.1.det +
        2 * a.1.det ^ 2 * w.1.det ^ 2 - w.1.trace ^ 2 * a.1.det ^ 2 * w.1.det -
        (a.1 * w.1).trace ^ 2 * a.1.det * w.1.det := by
    simp only [wordF, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv]
    rw [eta_fin_two a.1, eta_fin_two w.1]
    simp only [adjugate_fin_two_of, mul_fin_two, trace_fin_two_of, det_fin_two_of]
    ring
  simp only [SpecialLinearGroup.coe_mul, coe_zpow, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, trace_sub, trace_smul,
    hE, hE', hF, hF', a.det_coe, w.det_coe, smul_eq_mul]
  obtain ⟨h₁, h₂, h₄, h₅, h₆, h₇⟩ := s_values w.1.trace n
  rw [traces, eval_traceQ, h₁, h₄, h₅]
  ring

/-- The traces of a representation of the group of the knot are a common zero of the ideal. -/
theorem eval_eq_zero (n : ℤ) (a w : SpecialLinearGroup (Fin 2) ℂ)
    (h : w ^ n * wordE a w = wordF a w * w ^ n) (p : MvPolynomial (Fin 3) ℂ)
    (hp : p ∈ relationIdeal n) : eval (traces a w) p = 0 := by
  have hP : eval (traces a w) traceP = 0 := by
    have h' : wordE a w = (w ^ n)⁻¹ * (wordF a w * w ^ n) := eq_inv_mul_of_mul_eq h
    rw [eval_traceP_traces, h', SpecialLinearGroup.coe_mul, trace_mul_comm,
      ← SpecialLinearGroup.coe_mul, mul_assoc, mul_inv_cancel, mul_one, sub_self]
  have hQ : eval (traces a w) (traceQ n) = 0 := by
    rw [eval_traceQ_traces, h, sub_self]
  have h' : relationIdeal n ≤ RingHom.ker (eval (traces a w)) := by
    rw [relationIdeal, Ideal.span_le]
    rintro q (rfl | rfl)
    exacts [hP, hQ]
  exact h' hp

/-- The resultant vanishes at the traces of a representation of the group of the knot. -/
theorem eval_traceResultant_eq_zero (n : ℤ) (a w : SpecialLinearGroup (Fin 2) ℂ)
    (h : w ^ n * wordE a w = wordF a w * w ^ n) :
    eval ![a.1.trace, w.1.trace] (traceResultant n) = 0 :=
  (eval_traceResultant_eq_zero_iff n _ _).mpr ⟨_, eval_eq_zero n a w h⟩

/-- The trivial representation. -/
theorem eval_two (n : ℤ) (p : MvPolynomial (Fin 3) ℂ) (hp : p ∈ relationIdeal n) :
    eval ![2, 2, 2] p = 0 := by
  have h := eval_eq_zero n 1 1 (by simp [wordE, wordF]) p hp
  simpa [traces] using h

/-- The origin is a zero of `P`, but not of `Q_0`. -/
theorem exists_eval_ne_zero : ∃ p ∈ relationIdeal 0, eval ![0, 0, 0] p ≠ 0 := by
  refine ⟨traceQ 0, Ideal.subset_span (by simp), ?_⟩
  obtain ⟨-, -, h₄, h₅, -, -⟩ := s_values 0 0
  have h₂ : s 0 (0 - 2) = -1 := by simp [s]
  have h₃ : s 0 (0 - 3) = 0 := by
    have h := congrArg (Polynomial.eval 0) (Polynomial.Chebyshev.S_neg_sub_two ℂ 1)
    norm_num at h
    simpa [s] using h
  rw [eval_traceQ, h₄, h₅, h₂, h₃]
  norm_num

/-- For `n = 0` the knot is the torus knot of type `(2, 5)`, and the curve of the resultant consists
of the parabola `y = x² - 2` of the abelian representations and of two parabolas
`y = c (x² - 1)` with `c² + c = 1`. -/
theorem traceResultant_zero : traceResultant 0 =
    (X 1 + 2 - X 0 ^ 2) * (X 1 ^ 2 + (X 0 ^ 2 - 1) * X 1 - (X 0 ^ 2 - 1) ^ 2) := by
  refine MvPolynomial.funext fun v => ?_
  have hv : v = ![v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  have h := Polynomial.Chebyshev.S_neg_sub_two ℂ 1
  norm_num at h
  rw [hv, eval_traceResultant_eq]
  simp [s, Polynomial.Chebyshev.S_two, h, -mul_eq_mul_left_iff]
  ring

end Published3.PretzelTwoThree.Sanity

end
