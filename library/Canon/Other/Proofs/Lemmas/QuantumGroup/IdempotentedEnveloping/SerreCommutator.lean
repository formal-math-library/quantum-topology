import Canon.Other.Proofs.Lemmas.Algebra.AdjointPowers
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Enveloping
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# A derivation kills the Serre elements

For a generalised Cartan matrix let `x` and `h` be families with
`h k * x l - x l * h k = -a k l • x l`. In a first order deformation of `x` by `h` in one colour the
Serre elements keep a zero second component: this is why a raising generator of a Kac–Moody algebra
commutes with the Serre elements of the lowering ones.

## Main statements

* `Canon.GeneralizedCartanMatrix.snd_serre_deformation`: the deformed Serre element vanishes.
-/

noncomputable section

open Finset TrivSqZeroExt

namespace Canon.GeneralizedCartanMatrix

variable {I : Type*} (C : GeneralizedCartanMatrix I) {A : Type*} [Ring A] [Algebra ℚ A]

open scoped Classical in
/-- Deforming a family by `h` in the colour `k` does not change the second component, zero, of a
Serre element. -/
theorem snd_serre_deformation {x h : I → A}
    (hh : ∀ k l, h k * x l = x l * h k - (C.a k l : ℚ) • x l) (k : I) {i j : I} (hij : i ≠ j) :
    (C.serre (fun l => inl (x l) + inr (if l = k then h k else 0) : I → TrivSqZeroExt A A)
      i j).snd = 0 := by
  set y : I → TrivSqZeroExt A A := fun l => inl (x l) + inr (if l = k then h k else 0)
  rw [serre_eq_adjoint_pow]
  set D : ℕ → TrivSqZeroExt A A := fun t => (ExpAdjoint.adjoint ℚ (y i) ^ t) (y j)
  set P : ℕ → A := fun t => (ExpAdjoint.adjoint ℚ (x i) ^ t) (x j)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 - C.a i j).toNat = N + 1 :=
    ⟨(-C.a i j).toNat, by have := C.a_nonpos hij; omega⟩
  have hD : ∀ t, (D t).fst = P t := by
    intro t
    induction t with
    | zero => simp [D, P, y]
    | succ t ih =>
      simp only [D, P, pow_succ', Module.End.mul_apply, ExpAdjoint.adjoint_apply] at ih ⊢
      rw [fst_sub, fst_mul, fst_mul, ih]
      simp [y]
  have hrec : ∀ t, (D (t + 1)).snd = (x i * (D t).snd - (D t).snd * x i) +
      if i = k then h k * P t - P t * h k else 0 := by
    intro t
    have e : D (t + 1) = y i * D t - D t * y i := by
      simp only [D, pow_succ', Module.End.mul_apply, ExpAdjoint.adjoint_apply]
    rw [e, snd_sub, snd_mul, snd_mul]
    simp only [hD, smul_eq_mul, op_smul_eq_mul]
    by_cases hik : i = k
    · simp [y, hik]; abel
    · simp [y, hik]
  rw [hN]
  show (D (N + 1)).snd = 0
  by_cases hik : i = k
  · subst hik
    -- the bracket of `h i` with an iterated commutator is a multiple of it
    have hc : ∀ t : ℕ, h i * P t = P t * h i - (2 * (t : ℚ) + C.a i j) • P t := by
      intro t
      induction t with
      | zero => simpa [P] using hh i j
      | succ t ih =>
        have hi := hh i i
        rw [C.a_self] at hi
        have e : P (t + 1) = x i * P t - P t * x i := by
          simp only [P, pow_succ', Module.End.mul_apply, ExpAdjoint.adjoint_apply]
        rw [e]
        simp only [mul_sub, sub_mul, ← mul_assoc, hi, ih, smul_mul_assoc]
        simp only [mul_assoc, ih, hi, mul_smul_comm, mul_sub]
        push_cast
        match_scalars <;> ring
    have hQ : ∀ t : ℕ, (D (t + 1)).snd = (-((t : ℚ) + 1) * (C.a i j + t)) • P t := by
      intro t
      induction t with
      | zero =>
        rw [hrec, if_pos rfl, hc]
        simp [D, y, hij.symm]
      | succ t ih =>
        rw [hrec (t + 1), ih, if_pos rfl, hc]
        have e : P (t + 1) = x i * P t - P t * x i := by
          simp only [P, pow_succ', Module.End.mul_apply, ExpAdjoint.adjoint_apply]
        rw [e]
        simp only [mul_smul_comm, smul_mul_assoc, sub_mul, smul_sub]
        push_cast
        match_scalars <;> ring
    rw [hQ]
    have : (C.a i j : ℚ) + N = 0 := by
      have := C.a_nonpos hij
      exact_mod_cast (show C.a i j + N = 0 by omega)
    rw [this, mul_zero, zero_smul]
  · by_cases hjk : j = k
    · subst hjk
      have h1 : (D 1).snd = (C.a j i : ℚ) • x i := by
        rw [hrec, if_neg hik, add_zero]
        simp [D, y, hh j i]
      have h2 : ∀ t : ℕ, (D (t + 2)).snd = 0 := by
        intro t
        induction t with
        | zero => rw [hrec, if_neg hik, h1]; simp
        | succ t ih => rw [hrec, if_neg hik, ih]; simp
      cases N with
      | zero =>
        rw [h1, (C.a_eq_zero_iff i j).1 (by have := C.a_nonpos hij; omega), Int.cast_zero,
          zero_smul]
      | succ N => exact h2 N
    · have hQ : ∀ t : ℕ, (D t).snd = 0 := by
        intro t
        induction t with
        | zero => simp [D, y, hjk]
        | succ t ih => simp [hrec, ih, hik]
      exact hQ _

end Canon.GeneralizedCartanMatrix

end
