import Canon.Published.QuantumGroup.CurrentExchange
import Canon.QuantumGroup.QuantumAffine
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.QuantumAffine.Presentation
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the exchange relation of the Drinfeld currents

The generators `x^±_{i,k}` of the quantum affine algebra satisfy the relation. So do the operators
of a representation of dimension 4 of the quantum affine algebra of `sl(2)`, whose products do not
vanish. At `q = 1` the relation holds in every commutative algebra, and otherwise it fails for
constants. Neighbouring modes of one current commute up to the factor `q_i ^ (± 2)`.
-/

namespace Published.QuantumGroup

open _root_.QuantumGroup

namespace CurrentExchangeSanity

variable {I K A : Type*} [CommRing K] [Ring A] [Algebra K A]

/-- The generators `x^+_{i,k}`, and likewise the generators `x^-_{i,k}`, of the quantum affine
algebra satisfy the exchange relation. -/
theorem hasCurrentExchange_quantumAffine (C : CartanDatum I) (q : ℂˣ) (s : ℤˣ) :
    HasCurrentExchange C q s (QuantumAffine.x C q s) := by
  intro i j k l
  have hq : QuantumAffine.qPow C q i ^ ((s : ℤ) * C.cartan i j) = q ^ (s * C.pairing i j) := by
    rw [QuantumAffine.qPow, ← zpow_natCast, ← zpow_mul, CartanDatum.pairing]
    ring_nf
  have h := QuantumAffine.mk_eq_of_rel (C := C) (q := q) (.inr <| .inr <| .inr <| .inr <| .inr <|
    .inr <| .inr <| .inr <| .inl ⟨s, i, j, k, l, rfl, rfl⟩)
  simp only [map_sub, map_mul, map_smul, hq] at h
  exact h

/-- At `q = 1` every family of elements of a commutative algebra satisfies the relation. -/
theorem hasCurrentExchange_one (C : CartanDatum I) (s : ℤˣ) (x : I → ℤ → K) :
    HasCurrentExchange C (1 : Kˣ) s x := by
  intro i j k l
  simp only [one_zpow, one_smul]
  ring

/-- Neighbouring modes of one current satisfy
`x_{i,k+1} x_{i,k} = q_i ^ (± 2) x_{i,k} x_{i,k+1}`. -/
theorem mul_succ_eq (C : CartanDatum I) (q : Kˣ) (s : ℤˣ) (x : I → ℤ → A)
    (h : HasCurrentExchange C q s x) (h2 : IsUnit (2 : K)) (i : I) (k : ℤ) :
    x i (k + 1) * x i k = q ^ (s * (2 * C.d i : ℤ)) • (x i k * x i (k + 1)) := by
  have h1 := h i i k k
  have h3 : C.pairing i i = 2 * C.d i := by rw [CartanDatum.pairing, C.cartan_diag, mul_comm]
  rw [h3, sub_eq_sub_iff_add_eq_add, ← two_smul K, ← two_smul K] at h1
  exact (h2.smul_left_cancel).1 h1

/-- A constant current that is not zero satisfies the relation only if `q_i ^ 2 = 1`. -/
theorem not_hasCurrentExchange_const :
    ¬ HasCurrentExchange (CartanDatum.typeA 1) (Units.mk0 (2 : ℚ) two_ne_zero) 1
      fun _ _ => (1 : ℚ) := by
  intro h
  have h1 := h 0 0 0 0
  have h2 : (CartanDatum.typeA 1).pairing 0 0 = 2 := by decide
  rw [h2] at h1
  norm_num [Units.smul_def, zpow_ofNat] at h1

/-- Matrices that satisfy the relation for `sl(2)` and have products other than zero: the sum of two
nilpotent currents, concentrated at the points `a` and `b`. -/
theorem hasCurrentExchange_matrix {K : Type*} [Field K] (q a b : Kˣ) :
    HasCurrentExchange (CartanDatum.typeA 1) q 1 fun _ k =>
      !![0, 0, 0, 0; (a : K) ^ k, 0, 0, 0; (b : K) ^ k, 0, 0, 0;
        0, (b : K) ^ k * (a - q ^ 2 * b), (a : K) ^ k * (q ^ 2 * a - b), 0] := by
  intro i j k l
  have h2 : (CartanDatum.typeA 1).pairing i j = 2 := by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    decide
  rw [h2]
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [Units.smul_def, zpow_add_one₀, zpow_ofNat]
  ring

end CurrentExchangeSanity

end Published.QuantumGroup
