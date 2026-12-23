/-
Tests for the algebra maps out of the quantum coordinate ring of SL(2) from the cup matrix.
-/
import Canon.Published2.OqSL2.CupLift
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-!
# Tests for `Published2.OqSL2.liftCup`

* The algebra maps out of `O_q(SL(2))` are, by their values on the generators, exactly the matrices
  that satisfy the relations of the cup matrix.
* The identity matrix gives the counit. Over a commutative algebra with `r = 1` the relations say
  that the determinant is one. An example with entries that do not commute.
* The cup matrix: the loop value `-q² - q⁻²` as a trace, and the exchange of the two states.
-/

namespace Published2.OqSL2.CupLiftSanity

open Matrix QuantumGroup QuantumGroup.OqSL2

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B]

/-! ### The universal property -/

/-- The map sends the matrix of generators to the given matrix. -/
theorem liftCup_gen (r : Rˣ) (g : Matrix (Fin 2) (Fin 2) B) (hg : IsCupInvariant r g) (i j : Fin 2) :
    liftCup r g hg (gen i j) = g i j := by
  fin_cases i <;> fin_cases j
  · exact lift_a ..
  · exact lift_b ..
  · exact lift_c ..
  · exact lift_d ..

/-- The entries of a product of three matrices with the cup matrix in the middle. -/
theorem mul_cupMatrix_mul (r : Rˣ) (g h : Matrix (Fin 2) (Fin 2) B) (i j : Fin 2) :
    (g * (cupMatrix r).map (algebraMap R B) * h) i j =
      r⁻¹ • (g i 0 * h 1 j - (r ^ 4)⁻¹ • (g i 1 * h 0 j)) := by
  have h5 : r⁻¹ ^ 5 = r⁻¹ * (r ^ 4)⁻¹ := by rw [pow_succ', inv_pow]
  simp only [mul_apply, Fin.sum_univ_two, map_apply, cupMatrix, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one, map_zero, mul_zero, zero_add, add_zero, map_neg, h5, smul_sub,
    Units.smul_def, Algebra.smul_def]
  rw [mul_neg, neg_mul, ← Algebra.commutes, ← Algebra.commutes, mul_assoc, mul_assoc,
    neg_add_eq_sub, Units.val_mul, map_mul, mul_assoc]

/-- The two relations in terms of the entries: those of a quantum matrix of determinant one. -/
theorem isCupInvariant_iff (r : Rˣ) (g : Matrix (Fin 2) (Fin 2) B) :
    IsCupInvariant r g ↔ (g 1 0 * g 0 0 = r ^ 4 • (g 0 0 * g 1 0) ∧
      g 1 1 * g 0 1 = r ^ 4 • (g 0 1 * g 1 1) ∧ g 0 1 * g 0 0 = r ^ 4 • (g 0 0 * g 0 1) ∧
        g 1 1 * g 1 0 = r ^ 4 • (g 1 0 * g 1 1)) ∧ g 0 1 * g 1 0 = g 1 0 * g 0 1 ∧
          g 0 0 * g 1 1 - (r ^ 4)⁻¹ • (g 0 1 * g 1 0) = 1 ∧
            g 1 1 * g 0 0 - r ^ 4 • (g 1 0 * g 0 1) = 1 := by
  constructor
  · intro hg
    have h := fun x y (e : x = y) => congrArg (liftCup r g hg) e
    have hg' := liftCup_gen r g hg
    have h1 := h _ _ c_mul_a
    have h2 := h _ _ d_mul_b
    have h3 := h _ _ b_mul_a
    have h4 := h _ _ d_mul_c
    have h5 := h _ _ b_mul_c
    have h6 := h _ _ a_mul_d_sub
    have h7 := h _ _ d_mul_a_sub
    simp only [a, b, c, d, map_mul, map_sub, map_one, map_smul, Units.smul_def, hg'] at *
    exact ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩
    have h8 : g 1 0 * g 0 1 - (r ^ 4)⁻¹ • (g 1 1 * g 0 0) = -((r ^ 4)⁻¹ • 1) := by
      rw [← h7, smul_sub, inv_smul_smul, neg_sub]
    have e01 : r⁻¹ • (1 : B) = algebraMap R B (cupMatrix r 0 1) := by
      simp [cupMatrix, Units.smul_def, Algebra.smul_def]
    have e10 : r⁻¹ • (-((r ^ 4)⁻¹ • 1) : B) = algebraMap R B (cupMatrix r 1 0) := by
      have h5 : r⁻¹ ^ 5 = r⁻¹ * (r ^ 4)⁻¹ := by rw [pow_succ', inv_pow]
      simp [cupMatrix, h5, Units.smul_def, Algebra.smul_def]
    have e00 : ∀ i, algebraMap R B (cupMatrix r i i) = 0 := fun i => by
      fin_cases i <;> simp [cupMatrix]
    constructor
    · ext i j
      rw [mul_cupMatrix_mul, map_apply]
      fin_cases i <;> fin_cases j
      · simp [e00, h1]
      · simp [← e01, ← h5, h6]
      · simp [← e10, h5, h8]
      · simp [e00, h2]
    · ext i j
      rw [mul_cupMatrix_mul, map_apply]
      fin_cases i <;> fin_cases j
      · simp [e00, h3]
      · simp [← e01, h6]
      · simp [← e10, h8]
      · simp [e00, h4]

/-- The generators of the quantum coordinate ring satisfy the relations. -/
theorem isCupInvariant_gen (r : Rˣ) :
    IsCupInvariant r (of fun i j => (gen i j : OqSL2 R (r ^ 4))) :=
  (isCupInvariant_iff r _).2
    ⟨⟨c_mul_a, d_mul_b, b_mul_a, d_mul_c⟩, b_mul_c, a_mul_d_sub, d_mul_a_sub⟩

/-- **The universal property**: an algebra map out of the quantum coordinate ring is the same as a
matrix that satisfies the relations of the cup matrix. -/
theorem bijective_liftCup (r : Rˣ) : Function.Bijective
    fun g : {g : Matrix (Fin 2) (Fin 2) B // IsCupInvariant r g} => liftCup r g.1 g.2 := by
  constructor
  · intro g h hgh
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    rw [← liftCup_gen r g.1 g.2, ← liftCup_gen r h.1 h.2]
    exact congrArg (fun φ : OqSL2 R (r ^ 4) →ₐ[R] B => φ (gen i j)) hgh
  · intro φ
    have hφ : IsCupInvariant r (of fun i j => φ (gen i j)) := by
      obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := (isCupInvariant_iff r _).1 (isCupInvariant_gen r)
      refine (isCupInvariant_iff r _).2 ?_
      rw [h5] at h6
      simp only [of_apply, Units.smul_def] at *
      simp only [← map_mul, ← map_smul, ← map_sub, h1, h2, h3, h4, h5, h6, h7, map_one, and_self]
    exact ⟨⟨_, hφ⟩, algHom_ext (liftCup_gen r _ hφ 0 0) (liftCup_gen r _ hφ 0 1)
      (liftCup_gen r _ hφ 1 0) (liftCup_gen r _ hφ 1 1)⟩

/-- The identity matrix gives the **counit**. -/
theorem liftCup_one (r : Rˣ) (h : IsCupInvariant r (1 : Matrix (Fin 2) (Fin 2) R)) :
    liftCup r 1 h = Bialgebra.counitAlgHom R (OqSL2 R (r ^ 4)) :=
  algHom_ext ((liftCup_gen r _ h 0 0).trans Presented.counit_a.symm)
    ((liftCup_gen r _ h 0 1).trans Presented.counit_b.symm)
    ((liftCup_gen r _ h 1 0).trans Presented.counit_c.symm)
    ((liftCup_gen r _ h 1 1).trans Presented.counit_d.symm)

/-! ### Examples -/

/-- The identity matrix satisfies the relations. -/
theorem isCupInvariant_one (r : Rˣ) : IsCupInvariant r (1 : Matrix (Fin 2) (Fin 2) B) :=
  ⟨by simp, by simp⟩

/-- For `r = 1` and a commutative algebra the relations say that the determinant is one. -/
theorem isCupInvariant_one_iff_det {B : Type*} [CommRing B] [Algebra R B]
    (g : Matrix (Fin 2) (Fin 2) B) : IsCupInvariant (1 : Rˣ) g ↔ g.det = 1 := by
  rw [isCupInvariant_iff, det_fin_two]
  simp [mul_comm]

/-- Entries that do not commute, for `r = 2`: the matrices `a = diag (1, 16)`, `b = E₁₂` and
`d = a⁻¹`. -/
theorem isCupInvariant_triangular :
    IsCupInvariant (R := ℚ) (Units.mk0 2 two_ne_zero)
      !![!![1, 0; 0, 16], !![0, 1; 0, 0]; 0, (!![1, 0; 0, 1 / 16] : Matrix (Fin 2) (Fin 2) ℚ)] := by
  rw [isCupInvariant_iff]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Units.smul_def, Matrix.mul_apply]

/-! ### The cup matrix -/

/-- The **loop value** `-q² - q⁻²` from the cup matrix and its inverse. -/
theorem trace_cupMatrix (r : Rˣ) :
    ((cupMatrix r)ᵀ * (cupMatrix r)⁻¹).trace = -(r : R) ^ 4 - ((r⁻¹ : Rˣ) : R) ^ 4 := by
  have hr : ((r⁻¹ : Rˣ) : R) * r = 1 := r.inv_mul
  have hC : cupMatrix r = !![0, ((r⁻¹ : Rˣ) : R); -((r⁻¹ : Rˣ) : R) ^ 5, 0] := by
    rw [cupMatrix, Units.val_pow_eq_pow_val]
  rw [hC]
  generalize ((r⁻¹ : Rˣ) : R) = s at *
  have h : !![0, s; -s ^ 5, 0] * !![0, -(r : R) ^ 5; (r : R), 0] = 1 := by
    have h5 : s ^ 5 * (r : R) ^ 5 = 1 := by rw [← mul_pow, hr, one_pow]
    simp [one_fin_two, hr, h5]
  rw [inv_eq_right_inv h]
  simp only [trace_fin_two, mul_apply, Fin.sum_univ_two, transpose_apply, of_apply, cons_val',
    cons_val_zero, cons_val_one, cons_val_fin_one]
  linear_combination (-s ^ 4 - (r : R) ^ 4) * hr

/-- The **exchange of the two states** of a trivial arc: its value with the states `+-` is `q²`
times that with the states `-+`, plus `q^(-1/2)` times the loop value. -/
theorem cupMatrix_exchange (r : Rˣ) : cupMatrix r 1 0 = (r : R) ^ 4 * cupMatrix r 0 1 +
    ((r⁻¹ : Rˣ) : R) * (-(r : R) ^ 4 - ((r⁻¹ : Rˣ) : R) ^ 4) := by
  have hC : cupMatrix r = !![0, ((r⁻¹ : Rˣ) : R); -((r⁻¹ : Rˣ) : R) ^ 5, 0] := by
    rw [cupMatrix, Units.val_pow_eq_pow_val]
  rw [hC]
  generalize ((r⁻¹ : Rˣ) : R) = s
  simp
  ring

end Published2.OqSL2.CupLiftSanity
