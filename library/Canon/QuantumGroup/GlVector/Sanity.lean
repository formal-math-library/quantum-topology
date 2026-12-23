/-
Tests for the quantum group of gl_N and its vector representation.
-/
import Canon.QuantumGroup.GlVector
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `U_q(gl_N)` and its vector representation

The lattice data give the exponents of the relations of `gl_N`, the vector representation has its
values on all the standard vectors, and `U_q(gl_N)` is more than `U_q(sl_N)`.
-/

namespace QuantumGroup.GlVectorSanity

variable {k : Type*} [Field k]

/-- The simple root `α_i` is `e_i - e_(i+1)`. -/
theorem root_apply (N : ℕ) (i : Fin (N - 1)) (a : Fin N) :
    (glLattice N).root i a =
      (if a.val = i.val then 1 else 0) - (if a.val = i.val + 1 then 1 else 0) := by
  simp [glLattice, Pi.single_apply, Fin.ext_iff]

/-- The exponent with which `K_a` scales `E_i` is `δ_(a,i) - δ_(a,i+1)`. -/
theorem pairing_single (N : ℕ) (i : Fin (N - 1)) (a : Fin N) :
    (glLattice N).pairing i (Pi.single a 1) =
      (if a.val = i.val then 1 else 0) - (if a.val = i.val + 1 then 1 else 0) := by
  simp [glLattice, Pi.single_apply, Fin.ext_iff, eq_comm]

/-- For `gl_3`, `K_1 E_1 = q E_1 K_1` and `K_2 E_1 = q⁻¹ E_1 K_2`. -/
theorem gl_three_exponents :
    (glLattice 3).pairing 0 (Pi.single 0 1) = 1 ∧ (glLattice 3).pairing 0 (Pi.single 1 1) = -1 ∧
      (glLattice 3).pairing 0 (Pi.single 2 1) = 0 := by
  exact ⟨by rw [pairing_single]; rfl, by rw [pairing_single]; rfl, by rw [pairing_single]; rfl⟩

/-- The relation `K_a E_i = q^(δ_(a,i) - δ_(a,i+1)) E_i K_a` of `U_q(gl_N)`. -/
theorem K_mul_E (q : kˣ) (N : ℕ) (i : Fin (N - 1)) (a : Fin N) :
    Uq.K k q (glLattice N) (Pi.single a 1) * Uq.E k q (glLattice N) i =
      ((q ^ ((if a.val = i.val then 1 else 0) - (if a.val = i.val + 1 then 1 else 0) : ℤ) : kˣ) :
          k) •
        (Uq.E k q (glLattice N) i * Uq.K k q (glLattice N) (Pi.single a 1)) := by
  rw [Uq.K_mul_E, pairing_single]

/-- The pairing of the simple roots is the Cartan matrix of type `A`: `2` on the diagonal, `-1`
for neighbours, `0` otherwise. -/
theorem pairing_root (N : ℕ) (i j : Fin (N - 1)) :
    (glLattice N).pairing i ((glLattice N).root j) =
      if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0 := by
  simp [glLattice, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> omega

variable (q : kˣ) (hq : q ^ 2 ≠ 1)

/-- `K_μ v_b = q^(μ_b) v_b`. -/
theorem vector_K (N : ℕ) (μ : Fin N → ℤ) (b : Fin N) :
    glVectorRep q N hq (Uq.K k q (glLattice N) μ) (Pi.single b 1) =
      ((q ^ μ b : kˣ) : k) • Pi.single b 1 := by
  ext a
  simp [glVectorRep, Uq.lift_K, Matrix.mulVec_single, Pi.single_apply]

/-- `K_a v_b = q^(δ_(ab)) v_b`. -/
theorem vector_K_single (N : ℕ) (a b : Fin N) :
    glVectorRep q N hq (Uq.K k q (glLattice N) (Pi.single a 1)) (Pi.single b 1) =
      (if a = b then (q : k) else 1) • Pi.single b 1 := by
  rw [vector_K]
  rcases eq_or_ne a b with rfl | h
  · simp
  · simp [h]

/-- `E_i v_(i+1) = v_i` and `E_i` kills the other basis vectors. -/
theorem vector_E (N : ℕ) (i : Fin (N - 1)) (b : Fin N) :
    glVectorRep q N hq (Uq.E k q (glLattice N) i) (Pi.single b 1) =
      if b.val = i.val + 1 then Pi.single ⟨i.val, by have := i.isLt; omega⟩ 1 else 0 := by
  ext a
  simp [glVectorRep, Uq.lift_E, Matrix.mulVec_single, Matrix.single_apply, Fin.ext_iff]
  split_ifs <;> simp_all [Fin.ext_iff]
  omega

/-- `F_i v_i = v_(i+1)` and `F_i` kills the other basis vectors. -/
theorem vector_F (N : ℕ) (i : Fin (N - 1)) (b : Fin N) :
    glVectorRep q N hq (Uq.F k q (glLattice N) i) (Pi.single b 1) =
      if b.val = i.val then Pi.single ⟨i.val + 1, by have := i.isLt; omega⟩ 1 else 0 := by
  ext a
  simp [glVectorRep, Uq.lift_F, Matrix.mulVec_single, Matrix.single_apply, Fin.ext_iff]
  split_ifs <;> simp_all [Fin.ext_iff]

/-- `K_1 K_2` is a central torus element that acts as `q` on `k²`, so it is not `1`: the torus is
that of `gl_2`, not of `sl_2`. -/
theorem determinant_torus (b : Fin 2) :
    glVectorRep q 2 hq (Uq.K k q (glLattice 2) ![1, 1]) (Pi.single b 1) =
        (q : k) • Pi.single b 1 ∧
      Uq.K k q (glLattice 2) ![1, 1] ≠ 1 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [vector_K]
    fin_cases b <;> simp
  · have h1 := vector_K q hq 2 ![1, 1] 0
    rw [h, map_one] at h1
    have h2 := congrFun h1 0
    simp at h2
    exact hq (by rw [show q = 1 from Units.ext h2.symm, one_pow])

/-- The vector representation is not commutative: `E F` and `F E` differ on `v_1`. -/
theorem vector_not_commutative :
    glVectorRep q 2 hq (Uq.E k q (glLattice 2) 0 * Uq.F k q (glLattice 2) 0) (Pi.single 0 1) =
        Pi.single 0 1 ∧
      glVectorRep q 2 hq (Uq.F k q (glLattice 2) 0 * Uq.E k q (glLattice 2) 0) (Pi.single 0 1) =
        0 := by
  have hF : glVectorRep q 2 hq (Uq.F k q (glLattice 2) 0) (Pi.single 0 1) = Pi.single 1 1 :=
    (vector_F q hq 2 0 0).trans (if_pos rfl)
  have hE : glVectorRep q 2 hq (Uq.E k q (glLattice 2) 0) (Pi.single 1 1) = Pi.single 0 1 :=
    (vector_E q hq 2 0 1).trans (if_pos rfl)
  have hE' : glVectorRep q 2 hq (Uq.E k q (glLattice 2) 0) (Pi.single 0 1) = 0 :=
    (vector_E q hq 2 0 0).trans (if_neg (by simp))
  simp [map_mul, hF, hE, hE']

/-- Over `ℚ` at `q = 2`, `E_1` sends `v_2` to `v_1` in `ℚ²`. -/
theorem vector_values_at_two (hq : (Units.mk0 (2 : ℚ) two_ne_zero) ^ 2 ≠ 1) :
    glVectorRep (Units.mk0 (2 : ℚ) two_ne_zero) 2 hq
        (Uq.E ℚ (Units.mk0 (2 : ℚ) two_ne_zero) (glLattice 2) 0) (Pi.single 1 1) =
      Pi.single 0 1 :=
  (vector_E _ hq 2 0 1).trans (if_pos rfl)

/-- `q = 2` over `ℚ` is an allowed parameter. -/
theorem exists_parameter : ∃ q : ℚˣ, q ^ 2 ≠ 1 :=
  ⟨Units.mk0 2 (by norm_num), fun h => by
    have := congrArg Units.val h
    norm_num at this⟩

end QuantumGroup.GlVectorSanity
