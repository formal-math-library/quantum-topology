import Canon.RingTheory.HopfAlgebra.Nichols.FominKirillov
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Derivation.Basic

open Polynomial

namespace LinearMap

/-- For every algebra endomorphism `σ` and every `a`, the map `x ↦ xa - aσ(x)` is an
`(id, σ)`-derivation.
Catalogue: rt-def-skew-derivation. -/
theorem isSkewDerivation_mulRight_sub_mulLeft_comp {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (σ : A →ₐ[R] A) (a : A) :
    (LinearMap.mulRight R a - LinearMap.mulLeft R a ∘ₗ σ.toLinearMap).IsSkewDerivation σ := by
  intro x y
  simp only [LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_mul, mul_sub, sub_mul, mul_assoc]
  abel

/-- On `ℚ[X]` with `σ(X) = 2X`, an `(id, σ)`-derivation with `D(X) = 1` has `D(X²) = 3X`.
Catalogue: rt-def-skew-derivation. -/
theorem IsSkewDerivation.apply_X_sq_of_aeval_two_mul_X {D : ℚ[X] →ₗ[ℚ] ℚ[X]}
    (hD : D.IsSkewDerivation (aeval (2 * X : ℚ[X]))) (h1 : D X = 1) : D (X ^ 2) = 3 * X := by
  rw [sq, hD, h1, aeval_X]
  ring

/-- For `σ = id` on a commutative algebra, the `(id, id)`-derivations are exactly Mathlib's
derivations: `D` is a skew derivation for `AlgHom.id R A` iff it underlies a `Derivation R A A`.
Catalogue: rt-def-skew-derivation. -/
theorem isSkewDerivation_id_iff {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : A →ₗ[R] A) :
    D.IsSkewDerivation (AlgHom.id R A) ↔ ∃ D' : Derivation R A A, (D' : A →ₗ[R] A) = D := by
  constructor
  · intro hD
    refine ⟨Derivation.mk' D fun a b => ?_, rfl⟩
    rw [hD, AlgHom.id_apply, smul_eq_mul, smul_eq_mul, mul_comm (D a)]
  · rintro ⟨D', rfl⟩ a b
    rw [Derivation.coeFn_coe, Derivation.leibniz, AlgHom.id_apply, smul_eq_mul, smul_eq_mul,
      mul_comm b]

end LinearMap

namespace FominKirillovAlgebra

open FominKirillov

section Matrices

/-- `E₀₁`. -/
def matA : Matrix (Fin 4) (Fin 4) ℚ := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- `E₀₂ + E₁₃`. -/
def matB : Matrix (Fin 4) (Fin 4) ℚ := !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0]

/-- `E₂₃`. -/
def matC : Matrix (Fin 4) (Fin 4) ℚ := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]

/-- `E₀₃`. -/
def matD : Matrix (Fin 4) (Fin 4) ℚ := !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- The images of the generators: `x_(01) ↦ E₀₁`, `x_(12) ↦ E₀₂ + E₁₃`, `x_(02) ↦ E₂₃`. -/
def genTable : Fin 3 → Fin 3 → Matrix (Fin 4) (Fin 4) ℚ :=
  ![![0, matA, matC], ![0, 0, matB], ![0, 0, 0]]

theorem matA_mul_matA : matA * matA = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [matA, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_four, Fin.zero_eta,
      Matrix.cons_val, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, add_zero, mul_one,
      mul_zero]

theorem matB_mul_matB : matB * matB = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [matB, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_four, Fin.zero_eta,
      Matrix.cons_val, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, add_zero, mul_one,
      mul_zero]

theorem matC_mul_matC : matC * matC = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [matC, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_four, Fin.zero_eta,
      Matrix.cons_val, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, add_zero, mul_one,
      mul_zero]

theorem matA_mul_matB : matA * matB = matD := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [matA, matB, matD, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_four,
      Fin.zero_eta, Matrix.cons_val, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.mul_apply, Matrix.of_apply, add_zero, mul_one, mul_zero,
      zero_add]

theorem matB_mul_matC : matB * matC = matD := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [matB, matC, matD, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_four,
      Fin.zero_eta, Matrix.cons_val, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.mul_apply, Matrix.of_apply, add_zero, mul_one, mul_zero,
      zero_add]

theorem matC_mul_matA : matC * matA = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [matA, matC, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_four,
      Fin.zero_eta, Matrix.cons_val, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, add_zero, mul_one,
      mul_zero]

theorem matB_mul_matA : matB * matA = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [matA, matB, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_four,
      Fin.zero_eta, Matrix.cons_val, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, add_zero, mul_one,
      mul_zero]

theorem matC_mul_matB : matC * matB = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [matB, matC, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_four,
      Fin.zero_eta, Matrix.cons_val, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, add_zero, mul_one,
      mul_zero]

theorem matA_mul_matC : matA * matC = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [matA, matC, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_four,
      Fin.zero_eta, Matrix.cons_val, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, add_zero, mul_one,
      mul_zero]

theorem matD_ne_zero : matD ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 3
  simp only [matD, Fin.isValue, Matrix.cons_val, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.cons_val_zero, Matrix.of_apply, Matrix.zero_apply, one_ne_zero] at this

end Matrices

/-- The algebra map `T(V) → M₄(ℚ)` on the generators of `E_3`. -/
noncomputable def liftT : TensorAlgebra ℚ (Transposition 3 →₀ ℚ) →ₐ[ℚ] Matrix (Fin 4) (Fin 4) ℚ :=
  TensorAlgebra.lift ℚ (Finsupp.linearCombination ℚ fun p : Transposition 3 => genTable p.1.1 p.1.2)

theorem liftT_gen (i j : Fin 3) (h : i < j) : liftT (gen ℚ i j h) = genTable i j := by
  simp only [liftT, gen, TensorAlgebra.lift_ι_apply, Finsupp.linearCombination_single, one_smul]

/-- `x_(01) ↦ E₀₁`, `x_(12) ↦ E₀₂ + E₁₃`, `x_(02) ↦ E₂₃` extends to an algebra map
`E_3 → M₄(ℚ)`: these matrices satisfy (3.21)–(3.23) with the source's signs.
Catalogue: rt-def-fomin-kirillov-algebra. -/
theorem exists_algHom_three_matrix :
    ∃ f : FominKirillovAlgebra ℚ 3 →ₐ[ℚ] Matrix (Fin 4) (Fin 4) ℚ,
      f (x ℚ 0 1 (by decide)) = matA ∧ f (x ℚ 1 2 (by decide)) = matB ∧
        f (x ℚ 0 2 (by decide)) = matC := by
  have key : ∀ a b c d : Fin 3, ¬(a < b ∧ c < d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) := by
    decide
  have hker : relations ℚ 3 ⊆ TwoSidedIdeal.ker liftT := by
    intro r hr
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    rcases hr with (⟨i, j, h, rfl⟩ | ⟨i, j, i', j', h, h', h1, h2, h3, h4, rfl⟩) |
      ⟨i, j, l, hij, hjl, rfl | rfl⟩
    · rw [map_mul, liftT_gen]
      fin_cases i <;> fin_cases j <;>
        simp_all only [Decidable.not_not, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Fin.reduceLT,
          Fin.zero_eta, Matrix.cons_val, Matrix.cons_val', Matrix.cons_val_fin_one,
          Matrix.cons_val_one, Matrix.cons_val_zero, genTable, matA_mul_matA, matB_mul_matB,
          matC_mul_matC, lt_self_iff_false, ne_eq, not_and, not_lt_zero]
    · exact (key i j i' j' ⟨h, h', h1, h2, h3, h4⟩).elim
    · simp only [map_sub, map_mul, liftT_gen]
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp_all only [Decidable.not_not, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Fin.reduceLT,
          Fin.zero_eta, Matrix.cons_val, Matrix.cons_val', Matrix.cons_val_fin_one,
          Matrix.cons_val_one, Matrix.cons_val_zero, genTable, matA_mul_matB, matB_mul_matC,
          matC_mul_matA, sub_self, lt_self_iff_false, ne_eq, not_and, not_lt_zero]
    · simp only [map_sub, map_mul, liftT_gen]
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp_all only [Decidable.not_not, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Fin.reduceLT,
          Fin.zero_eta, Matrix.cons_val, Matrix.cons_val', Matrix.cons_val_fin_one,
          Matrix.cons_val_one, Matrix.cons_val_zero, genTable, matB_mul_matA, matC_mul_matB,
          matA_mul_matC, sub_self, lt_self_iff_false, ne_eq, not_and, not_lt_zero]
  refine ⟨RingQuot.liftAlgHom ℚ ⟨liftT, ?_⟩, ?_⟩
  · rintro a b ⟨hx, rfl⟩
    rw [map_zero]
    exact (TwoSidedIdeal.mem_ker _).1 (TwoSidedIdeal.span_le.2 hker hx)
  · simp only [x, mk, RingQuot.liftAlgHom_mkAlgHom_apply, liftT_gen, genTable, Fin.isValue,
    Matrix.cons_val, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_one,
    Matrix.cons_val_zero, and_self]

/-- `E_3` is not commutative: `x_(01) x_(12) ≠ x_(12) x_(01)`.
Catalogue: rt-def-fomin-kirillov-algebra. -/
theorem x_mul_x_ne_three :
    x ℚ (0 : Fin 3) 1 (by decide) * x ℚ 1 2 (by decide) ≠
      x ℚ 1 2 (by decide) * x ℚ (0 : Fin 3) 1 (by decide) := by
  obtain ⟨f, hA, hB, -⟩ := exists_algHom_three_matrix
  intro h
  have := congrArg f h
  simp only [map_mul, hA, hB, matA_mul_matB, matB_mul_matA, matD_ne_zero, Fin.isValue] at this

theorem mk_eq_zero_of_mem_relations (k : Type*) [CommRing k] {n : ℕ}
    {r : TensorAlgebra k (Transposition n →₀ k)} (hr : r ∈ relations k n) : mk k r = 0 := by
  rw [← map_zero (mk k (n := n))]
  exact RingQuot.mkAlgHom_rel k ⟨TwoSidedIdeal.subset_span hr, rfl⟩

/-- The braid relation `x_(01) x_(12) x_(01) = x_(12) x_(01) x_(12)` holds in `E_3`.
Catalogue: rt-def-fomin-kirillov-algebra. -/
theorem x_mul_x_mul_x_three (k : Type*) [CommRing k] :
    x k (0 : Fin 3) 1 (by decide) * x k 1 2 (by decide) * x k 0 1 (by decide) =
      x k 1 2 (by decide) * x k (0 : Fin 3) 1 (by decide) * x k 1 2 (by decide) := by
  have h01 : (0 : Fin 3) < 1 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  have ha : x k 0 1 h01 * x k 0 1 h01 = 0 := by
    have := mk_eq_zero_of_mem_relations k (Or.inl (Or.inl ⟨0, 1, h01, rfl⟩))
    rwa [map_mul] at this
  have hb : x k 1 2 h12 * x k 1 2 h12 = 0 := by
    have := mk_eq_zero_of_mem_relations k (Or.inl (Or.inl ⟨1, 2, h12, rfl⟩))
    rwa [map_mul] at this
  have hab : x k 0 1 h01 * x k 1 2 h12 =
      x k 1 2 h12 * x k 0 2 (h01.trans h12) + x k 0 2 (h01.trans h12) * x k 0 1 h01 := by
    have := mk_eq_zero_of_mem_relations k (Or.inr ⟨0, 1, 2, h01, h12, Or.inl rfl⟩)
    rw [map_sub, map_sub, map_mul, map_mul, map_mul, sub_sub, sub_eq_zero] at this
    exact this
  calc x k 0 1 h01 * x k 1 2 h12 * x k 0 1 h01
      = (x k 1 2 h12 * x k 0 2 (h01.trans h12) + x k 0 2 (h01.trans h12) * x k 0 1 h01) *
          x k 0 1 h01 := by rw [hab]
    _ = x k 1 2 h12 * x k 0 2 (h01.trans h12) * x k 0 1 h01 := by
          rw [add_mul, mul_assoc (x k 0 2 _), ha, mul_zero, add_zero]
    _ = x k 1 2 h12 * (x k 0 1 h01 * x k 1 2 h12) := by
          rw [hab, mul_add, ← mul_assoc (x k 1 2 h12) (x k 1 2 h12), hb, zero_mul, zero_add,
            mul_assoc]
    _ = x k 1 2 h12 * x k 0 1 h01 * x k 1 2 h12 := (mul_assoc _ _ _).symm

theorem ideal_le_ker_algebraMapInv (k : Type*) [CommRing k] (n : ℕ) :
    ideal k n ≤ TwoSidedIdeal.ker (TensorAlgebra.algebraMapInv (R := k)
      (M := Transposition n →₀ k)) := by
  refine TwoSidedIdeal.span_le.2 fun r hr => ?_
  have hg : ∀ (i j : Fin n) (h : i < j), TensorAlgebra.algebraMapInv (gen k i j h) = 0 :=
    fun i j h => by
      simp only [gen, TensorAlgebra.algebraMapInv, TensorAlgebra.lift_ι_apply, LinearMap.zero_apply]
  rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
  rcases hr with (⟨i, j, h, rfl⟩ | ⟨i, j, i', j', h, h', -, -, -, -, rfl⟩) |
    ⟨i, j, l, hij, hjl, rfl | rfl⟩ <;>
    simp only [map_mul, map_sub, hg, mul_zero, sub_self]

/-- For `n ≤ 1` there are no generators and `E_n = k`: the structure map `k → E_n` is bijective.
Catalogue: rt-def-fomin-kirillov-algebra. -/
theorem algebraMap_bijective_of_le_one (k : Type*) [CommRing k] {n : ℕ} (hn : n ≤ 1) :
    Function.Bijective (algebraMap k (FominKirillovAlgebra k n)) := by
  let ε : FominKirillovAlgebra k n →ₐ[k] k :=
    RingQuot.liftAlgHom k ⟨TensorAlgebra.algebraMapInv, by
      rintro a b ⟨ha, rfl⟩
      rw [map_zero]
      exact (TwoSidedIdeal.mem_ker _).1 (ideal_le_ker_algebraMapInv k n ha)⟩
  refine ⟨Function.LeftInverse.injective (g := ε) fun c => ε.commutes c, fun y => ?_⟩
  have : IsEmpty (Transposition n) :=
    ⟨fun p => absurd (p.2.trans_le (Fin.le_iff_val_le_val.2 (by omega))) (lt_irrefl _)⟩
  obtain ⟨t, rfl⟩ := RingQuot.mkAlgHom_surjective k _ y
  induction t using TensorAlgebra.induction with
  | algebraMap c => exact ⟨c, ((RingQuot.mkAlgHom k _).commutes c).symm⟩
  | ι v => exact ⟨0, by rw [Subsingleton.elim v 0, map_zero, map_zero, map_zero]⟩
  | mul a b ha hb =>
    obtain ⟨c, hc⟩ := ha; obtain ⟨d, hd⟩ := hb
    exact ⟨c * d, by rw [map_mul, map_mul, hc, hd]⟩
  | add a b ha hb =>
    obtain ⟨c, hc⟩ := ha; obtain ⟨d, hd⟩ := hb
    exact ⟨c + d, by rw [map_add, map_add, hc, hd]⟩

end FominKirillovAlgebra
