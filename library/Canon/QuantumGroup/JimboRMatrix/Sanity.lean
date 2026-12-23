/-
Tests for Jimbo's R-matrix.
-/
import Canon.QuantumGroup.JimboRMatrix
import Canon.QuantumGroup.GlVector
import Canon.Hopf.FRT.Classical.RMatrix
import Canon.Skein.TemperleyLieb.Word
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.QuantumGroup.TensorAction
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Tests for Jimbo's R-matrix

Its values on the standard basis, the quadratic relation, the flip at `q = 1`, commutation with
the coproduct of `U_q(gl_2)`, and the comparisons with the matrix form `HeckeAlgebra.jimboMatrix`
and with the standard R-matrix of type `A` composed with the flip, and the same operator in the
basis numbered backwards.
-/

namespace QuantumGroup.JimboRMatrixSanity

open scoped TensorProduct

variable {k : Type*} [CommRing k] (q : kˣ) {N : ℕ}

/-- `Ř (e_a ⊗ e_a) = q e_a ⊗ e_a`. -/
theorem apply_same (a : Fin N) :
    jimboRMatrix q N (Pi.single a 1 ⊗ₜ[k] Pi.single a 1) =
      (q : k) • (Pi.single a 1 ⊗ₜ[k] Pi.single a 1) := by
  have h := Module.Basis.tensorProduct_apply (Pi.basisFun k (Fin N)) (Pi.basisFun k (Fin N)) a a
  simp only [Pi.basisFun_apply] at h
  rw [← h, jimboRMatrix, Module.Basis.constr_basis]
  simp

/-- For `a < b`, `Ř (e_a ⊗ e_b) = e_b ⊗ e_a`. -/
theorem apply_lt {a b : Fin N} (hab : a < b) :
    jimboRMatrix q N (Pi.single a 1 ⊗ₜ[k] Pi.single b 1) =
      Pi.single b 1 ⊗ₜ[k] Pi.single a 1 := by
  have h := Module.Basis.tensorProduct_apply (Pi.basisFun k (Fin N)) (Pi.basisFun k (Fin N)) a b
  simp only [Pi.basisFun_apply] at h
  rw [← h, jimboRMatrix, Module.Basis.constr_basis]
  simp [hab.ne, not_lt.2 hab.le]

/-- For `a < b`, `Ř (e_b ⊗ e_a) = e_a ⊗ e_b + (q - q⁻¹) e_b ⊗ e_a`. -/
theorem apply_gt {a b : Fin N} (hab : a < b) :
    jimboRMatrix q N (Pi.single b 1 ⊗ₜ[k] Pi.single a 1) =
      Pi.single a 1 ⊗ₜ[k] Pi.single b 1 +
        ((q : k) - ((q⁻¹ : kˣ) : k)) • (Pi.single b 1 ⊗ₜ[k] Pi.single a 1) := by
  have h := Module.Basis.tensorProduct_apply (Pi.basisFun k (Fin N)) (Pi.basisFun k (Fin N)) b a
  simp only [Pi.basisFun_apply] at h
  rw [← h, jimboRMatrix, Module.Basis.constr_basis]
  simp [hab.ne', hab]

/-- Two endomorphisms of `k^N ⊗ k^N` agree if they agree on the standard basis. -/
theorem ext_basis {f g : Module.End k ((Fin N → k) ⊗[k] (Fin N → k))}
    (h : ∀ a b, f (Pi.single a 1 ⊗ₜ[k] Pi.single b 1) = g (Pi.single a 1 ⊗ₜ[k] Pi.single b 1)) :
    f = g :=
  ((Pi.basisFun k (Fin N)).tensorProduct (Pi.basisFun k (Fin N))).ext fun p => by
    rw [Module.Basis.tensorProduct_apply', Pi.basisFun_apply, Pi.basisFun_apply]
    exact h p.1 p.2

/-- The quadratic relation `(Ř - q)(Ř + q⁻¹) = 0`. -/
theorem quadratic :
    (jimboRMatrix q N - (q : k) • 1) * (jimboRMatrix q N + ((q⁻¹ : kˣ) : k) • 1) = 0 := by
  refine ext_basis fun a b => ?_
  rcases lt_trichotomy a b with h | rfl | h
  · simp [apply_lt q h, apply_gt q h, smul_smul]
    module
  · simp [apply_same, smul_smul]
  · simp [apply_lt q h, apply_gt q h, smul_smul, smul_add]
    module

/-- In the basis `f_a = e_{N - 1 - a}`, numbered backwards, it fixes `f_a ⊗ f_a` up to the factor
`q` and sends `f_a ⊗ f_b` to `f_b ⊗ f_a + (q - q⁻¹) f_a ⊗ f_b` for `a < b`, to `f_b ⊗ f_a` for
`b < a`. -/
theorem apply_rev (a b : Fin N) :
    jimboRMatrix q N (Pi.single a.rev 1 ⊗ₜ[k] Pi.single b.rev 1) =
      if a = b then (q : k) • (Pi.single a.rev 1 ⊗ₜ[k] Pi.single b.rev 1)
      else if a < b then
        Pi.single b.rev 1 ⊗ₜ[k] Pi.single a.rev 1 +
          ((q : k) - ((q⁻¹ : kˣ) : k)) • (Pi.single a.rev 1 ⊗ₜ[k] Pi.single b.rev 1)
      else Pi.single b.rev 1 ⊗ₜ[k] Pi.single a.rev 1 := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [if_neg h.ne, if_pos h, apply_gt q (Fin.rev_lt_rev.2 h)]
  · rw [if_pos rfl, apply_same]
  · rw [if_neg h.ne', if_neg h.asymm, apply_lt q (Fin.rev_lt_rev.2 h)]

/-- At `q = 1` it is the flip. -/
theorem at_one : jimboRMatrix (1 : kˣ) N = (TensorProduct.comm k _ _).toLinearMap := by
  refine ext_basis fun a b => ?_
  rcases lt_trichotomy a b with h | rfl | h
  · simp [apply_lt _ h]
  · simp [apply_same]
  · simp [apply_gt _ h]

/-- It is the matrix `HeckeAlgebra.jimboMatrix` on two factors, column by column. -/
theorem eq_jimboMatrix (a : Fin 2 → Fin N) :
    jimboRMatrix q N (Pi.single (a 0) 1 ⊗ₜ[k] Pi.single (a 1) 1) =
      ∑ b : Fin 2 → Fin N, HeckeAlgebra.jimboMatrix k q 0 1 b a •
        (Pi.single (b 0) (1 : k) ⊗ₜ[k] Pi.single (b 1) (1 : k)) := by
  simp only [HeckeAlgebra.jimboMatrix, add_smul, ite_smul, zero_smul, one_smul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_and]
  rcases lt_trichotomy (a 0) (a 1) with h | h | h
  · simp [apply_lt q h, h.ne, not_lt.2 h.le]
  · rw [h, apply_same]
    simp
  · simp [apply_gt q h, h.ne', h]

/-- For `q = 2` it is not the flip: its value on `e_1 ⊗ e_1` is doubled. -/
theorem two_values :
    jimboRMatrix (Units.mk0 (2 : ℚ) two_ne_zero) 2 (Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 0 1) =
        (2 : ℚ) • (Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 0 1) ∧
      jimboRMatrix (Units.mk0 (2 : ℚ) two_ne_zero) 2 (Pi.single 1 1 ⊗ₜ[ℚ] Pi.single 0 1) =
        Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 1 1 +
          ((2 : ℚ) - 2⁻¹) • (Pi.single 1 1 ⊗ₜ[ℚ] Pi.single 0 1) ∧
      jimboRMatrix (Units.mk0 (2 : ℚ) two_ne_zero) 2 (Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 1 1) =
        Pi.single 1 1 ⊗ₜ[ℚ] Pi.single 0 1 := by
  refine ⟨?_, ?_, apply_lt _ Fin.zero_lt_one⟩
  · exact apply_same _ _
  · simpa using apply_gt (Units.mk0 (2 : ℚ) two_ne_zero) (a := (0 : Fin 2)) (b := 1) Fin.zero_lt_one

/-- It commutes with the action of `E` of `U_q(gl_2)` on the square of the vector representation,
through `Δ E = E ⊗ K_1 K_2⁻¹ + 1 ⊗ E`. -/
theorem commute_E {K : Type*} [Field K] (q : Kˣ) (hq : q ^ 2 ≠ 1) :
    Commute (jimboRMatrix q 2)
      (Hopf.tensorRep (glVectorRep q 2 hq) (glVectorRep q 2 hq)
        (Uq.E K q (glLattice 2) 0)) := by
  rw [Hopf.tensorRep_of_comul_eq _ _ (g := Uq.K K q (glLattice 2) ((glLattice 2).root 0))
    (by rw [Uq.comul_apply, Uq.comul_E])]
  have hr : (glLattice 2).root 0 = ![1, -1] := by decide
  rw [hr]
  have E0 : glVectorRep q 2 hq (Uq.E K q (glLattice 2) 0) (Pi.single 0 1) = 0 := by
    ext a
    fin_cases a <;> simp [glVectorRep, Matrix.mulVec_single]
  have E1 : glVectorRep q 2 hq (Uq.E K q (glLattice 2) 0) (Pi.single 1 1) = Pi.single 0 1 := by
    ext a
    fin_cases a <;> simp [glVectorRep, Matrix.mulVec_single]
  have K0 : glVectorRep q 2 hq (Uq.K K q (glLattice 2) ![1, -1]) (Pi.single 0 1) =
      (q : K) • Pi.single 0 1 := by
    ext a
    fin_cases a <;> simp [glVectorRep, Matrix.mulVec_single]
  have K1 : glVectorRep q 2 hq (Uq.K K q (glLattice 2) ![1, -1]) (Pi.single 1 1) =
      ((q⁻¹ : Kˣ) : K) • Pi.single 1 1 := by
    ext a
    fin_cases a <;> simp [glVectorRep, Matrix.mulVec_single]
  refine ext_basis fun a b => ?_
  have h01 : (0 : Fin 2) < 1 := Fin.zero_lt_one
  fin_cases a <;> fin_cases b <;>
    simp [E0, E1, K0, K1, apply_same, apply_lt q h01, apply_gt q h01,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul] <;>
    match_scalars <;> field_simp <;> ring

/-- `Ř` is the standard R-matrix of type `A` after the flip: `Ř (e_a ⊗ e_b)` is the sum of the
`R_((i,j),(b,a)) e_i ⊗ e_j`. -/
theorem eq_rMatrix_flip {K : Type*} [Field K] (q : Kˣ) (N : ℕ) (a b : Fin N) :
    jimboRMatrix q N (Pi.single a 1 ⊗ₜ[K] Pi.single b 1) =
      ∑ i : Fin N, ∑ j : Fin N,
        ClassicalSeries.A.rMatrix N q (i, j) (b, a) •
          (Pi.single i (1 : K) ⊗ₜ[K] Pi.single j (1 : K)) := by
  have hR : ∀ i j : Fin N, ClassicalSeries.A.rMatrix N q (i, j) (b, a) =
      (if b = i then (if a = j then (if b = a then (q : K) else 1) else 0) else 0) +
        if a = i then (if b = j then (if b < a then (q : K) - ↑q⁻¹ else 0) else 0) else 0 := by
    intro i j
    simp only [ClassicalSeries.rMatrix, ClassicalSeries.scale, Matrix.of_apply, pow_one, ne_eq,
      not_true, false_and, if_false, sub_zero, ← ite_and]
    congr 1 <;> split_ifs <;> grind
  simp only [hR, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rcases lt_trichotomy a b with h | rfl | h
  · simp [apply_lt q h, h.ne', not_lt.2 h.le]
  · simp [apply_same]
  · simp [apply_gt q h, h.ne, h]

end QuantumGroup.JimboRMatrixSanity
