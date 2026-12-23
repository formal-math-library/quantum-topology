import Canon.Published3.Algebra.DegreeTwoTrace
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Tests for traces of degree two

The trace of `2 × 2` matrices, the sum of the two conjugates in a commutative algebra with an
involution and the reduced trace of the quaternions are traces of degree two.  The multiples of the
trace of `3 × 3` matrices, the trace of degree one, and two maps that satisfy all conditions but one
are none.
-/

namespace Published3.IsDegreeTwoTrace.Sanity

section Examples

variable {k A : Type*} [CommRing k] [Invertible (2 : k)]

/-- A trace of degree two whose values are scalars: the conditions on the linear form. -/
theorem isDegreeTwoTrace_linearMap_comp [Ring A] [Algebra k A] {t : A →ₗ[k] k} (h1 : t 1 = 2)
    (hc : ∀ a b, t (a * b) = t (b * a))
    (h : ∀ a, a ^ 2 - t a • a + algebraMap k A (⅟2 * (t a ^ 2 - t (a ^ 2))) = 0) :
    IsDegreeTwoTrace (Algebra.linearMap k A ∘ₗ t) where
  commute a b := Algebra.commutes (t a) b
  map_mul_comm a b := congrArg (algebraMap k A) (hc a b)
  map_trace_mul a b := by
    change algebraMap k A (t (algebraMap k A (t a) * b)) =
      algebraMap k A (t a) * algebraMap k A (t b)
    rw [← Algebra.smul_def, map_smul, smul_eq_mul, map_mul]
  map_one := (congrArg (algebraMap k A) h1).trans (map_ofNat _ 2)
  cayley_hamilton a := by
    change a ^ 2 - algebraMap k A (t a) * a +
      (⅟2 : k) • (algebraMap k A (t a) ^ 2 - algebraMap k A (t (a ^ 2))) = 0
    rw [← map_pow, ← map_sub, Algebra.smul_def ⅟2, ← map_mul, ← Algebra.smul_def, h]

/-- The trace of `2 × 2` matrices is a trace of degree two. -/
theorem isDegreeTwoTrace_matrix : IsDegreeTwoTrace
    (Algebra.linearMap k (Matrix (Fin 2) (Fin 2) k) ∘ₗ Matrix.traceLinearMap (Fin 2) k k) := by
  refine isDegreeTwoTrace_linearMap_comp (by simp) Matrix.trace_mul_comm fun a => ?_
  have h : ⅟(2 : k) * 2 = 1 := invOf_mul_self 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
      Matrix.algebraMap_matrix_apply, Matrix.traceLinearMap_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
  · simp
    linear_combination (a 0 0 * a 1 1 - a 0 1 * a 1 0) * h
  · simp
    ring
  · simp
    ring
  · simp
    linear_combination (a 0 0 * a 1 1 - a 0 1 * a 1 0) * h

/-- In a commutative algebra with an involution the sum `a + s a` of the conjugates is a trace of
degree two. -/
theorem isDegreeTwoTrace_involution [CommRing A] [Algebra k A] (s : A →ₐ[k] A)
    (hs : ∀ a, s (s a) = a) : IsDegreeTwoTrace (LinearMap.id + s.toLinearMap) where
  commute a b := Commute.all _ b
  map_mul_comm a b := by rw [mul_comm]
  map_trace_mul a b := by
    simp [hs]
    ring
  map_one := by simp [one_add_one_eq_two]
  cayley_hamilton a := by
    have h : (a + s a) ^ 2 - (a ^ 2 + s a ^ 2) = (2 : k) • (a * s a) := by
      rw [ofNat_smul_eq_nsmul, two_nsmul]
      ring
    simp [h, smul_smul]
    ring

end Examples

/-- The reduced trace `q ↦ 2 re q` of the quaternions. -/
noncomputable def reducedTrace : Quaternion ℝ →ₗ[ℝ] ℝ :=
  (2 : ℝ) • QuaternionAlgebra.reₗ (-1) 0 (-1)

theorem reducedTrace_apply (q : Quaternion ℝ) : reducedTrace q = 2 * q.re :=
  rfl

/-- The reduced trace is a trace of degree two on the quaternions. -/
theorem isDegreeTwoTrace_quaternion :
    IsDegreeTwoTrace (Algebra.linearMap ℝ (Quaternion ℝ) ∘ₗ reducedTrace) := by
  refine isDegreeTwoTrace_linearMap_comp (mul_one 2) (fun a b => ?_) fun a => ?_
  · simp only [reducedTrace_apply, Quaternion.re_mul]
    ring
  have hc : ⅟2 * (reducedTrace a ^ 2 - reducedTrace (a ^ 2)) =
      a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := by
    simp only [reducedTrace_apply, sq, Quaternion.re_mul, invOf_eq_inv]
    ring
  rw [hc, reducedTrace_apply]
  generalize hx : a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 = x
  ext <;> simp only [sq, Quaternion.re_add, Quaternion.re_sub, Quaternion.re_mul,
      Quaternion.re_smul, Quaternion.imI_add, Quaternion.imI_sub, Quaternion.imI_mul,
      Quaternion.imI_smul, Quaternion.imJ_add, Quaternion.imJ_sub, Quaternion.imJ_mul,
      Quaternion.imJ_smul, Quaternion.imK_add, Quaternion.imK_sub, Quaternion.imK_mul,
      Quaternion.imK_smul, smul_eq_mul]
  · change _ + x = (0 : ℝ)
    rw [← hx]
    ring
  · change _ + (0 : ℝ) = (0 : ℝ)
    ring
  · change _ + (0 : ℝ) = (0 : ℝ)
    ring
  · change _ + (0 : ℝ) = (0 : ℝ)
    ring

section NonExamples

/-- The identity of the rational numbers is a trace of degree one, not of degree two. -/
theorem not_isDegreeTwoTrace_id : ¬ IsDegreeTwoTrace (LinearMap.id : ℚ →ₗ[ℚ] ℚ) := fun h => by
  have h1 : (1 : ℚ) = 2 := h.map_one
  norm_num at h1

/-- No multiple of the trace of `3 × 3` matrices is a trace of degree two. -/
theorem not_isDegreeTwoTrace_matrix_three (c : ℚ) :
    ¬ IsDegreeTwoTrace (Algebra.linearMap ℚ (Matrix (Fin 3) (Fin 3) ℚ) ∘ₗ
      (c • Matrix.traceLinearMap (Fin 3) ℚ ℚ)) := by
  intro h
  have h0 (x : ℚ) : algebraMap ℚ (Matrix (Fin 3) (Fin 3) ℚ) x 1 1 = x := by
    rw [Matrix.algebraMap_matrix_apply, if_pos rfl]
    rfl
  have h1 : c * Matrix.trace (1 : Matrix (Fin 3) (Fin 3) ℚ) = 2 :=
    (h0 _).symm.trans ((congrFun (congrFun h.map_one 1) 1).trans rfl)
  have ha : (Matrix.single 0 0 1 : Matrix (Fin 3) (Fin 3) ℚ) ^ 2 = Matrix.single 0 0 1 := by
    rw [sq, Matrix.single_mul_single_same, mul_one]
  have ht : (Algebra.linearMap ℚ (Matrix (Fin 3) (Fin 3) ℚ) ∘ₗ
      (c • Matrix.traceLinearMap (Fin 3) ℚ ℚ)) (Matrix.single 0 0 1) = algebraMap ℚ _ c := by
    simp
  have h2 := congrFun (congrFun (h.cayley_hamilton (Matrix.single 0 0 1)) 1) 1
  rw [ha, ht, ← map_pow, ← map_sub, ← Algebra.smul_def, Matrix.add_apply, Matrix.smul_apply,
    h0] at h2
  have h3 : c = 2 / 3 := by
    rw [Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat] at h1
    linarith
  norm_num [h3] at h2

/-- The map `(x, y) ↦ (2 x, x + y)` is not linear over its values. -/
theorem not_isDegreeTwoTrace_prod : ¬ IsDegreeTwoTrace
    ((2 • LinearMap.fst ℚ ℚ ℚ).prod (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ)) := by
  intro h
  have h1 := congrArg Prod.snd (h.map_trace_mul (0, 1) (1, 0))
  norm_num at h1

/-- Twice the even part of an element `x + y i + z j + w i j` of the exterior algebra with the
generators `i` and `j` is no trace: the generators anticommute. -/
theorem not_isDegreeTwoTrace_even
    (t : QuaternionAlgebra ℚ 0 0 0 →ₗ[ℚ] QuaternionAlgebra ℚ 0 0 0)
    (ht : ∀ a, t a = ⟨2 * a.re, 0, 0, 2 * a.imK⟩) : ¬ IsDegreeTwoTrace t := by
  intro h
  have h1 := congrArg QuaternionAlgebra.imK (h.map_mul_comm ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩)
  norm_num [ht] at h1

end NonExamples

section Properties

variable {k A : Type*} [CommRing k] [Invertible (2 : k)] [Ring A] [Algebra k A] {t : A →ₗ[k] A}

/-- The identity of degree two, made bilinear. -/
theorem mul_add_mul (h : IsDegreeTwoTrace t) (a b : A) :
    a * b + b * a = t a * b + t b * a + (t (a * b) - t a * t b) := by
  have h1 := h.cayley_hamilton (a + b)
  have ha := h.cayley_hamilton a
  have hb := h.cayley_hamilton b
  have h2 : (⅟2 : k) • (2 * (t a * t b - t (a * b))) = t a * t b - t (a * b) := by
    rw [two_mul, ← two_smul k, smul_smul, invOf_mul_self, one_smul]
  have h3 : t (a + b) ^ 2 - t ((a + b) ^ 2) =
      t a ^ 2 - t (a ^ 2) + (t b ^ 2 - t (b ^ 2)) + 2 * (t a * t b - t (a * b)) := by
    rw [sq (a + b), add_mul, mul_add, mul_add, map_add, map_add, map_add, map_add,
      h.map_mul_comm b a, ← sq a, ← sq b, sq (t a + t b), add_mul, mul_add, mul_add,
      (h.commute b (t a)).eq]
    noncomm_ring
  rw [h3, smul_add, smul_add, h2, map_add] at h1
  linear_combination (norm := noncomm_ring) h1 - ha - hb

end Properties

end Published3.IsDegreeTwoTrace.Sanity
