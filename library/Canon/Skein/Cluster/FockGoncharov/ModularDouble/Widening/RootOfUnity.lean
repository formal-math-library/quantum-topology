import Canon.Skein.Cluster.FockGoncharov.ModularDouble
import Mathlib.LinearAlgebra.Matrix.Notation


noncomputable section

namespace QCommuteWidening

open LinearMap.BilinForm LinearMap.BilinForm.QuantumTorus

theorem pauli_qCommute_neg_one :
    QCommute (-1 : ℤˣ) (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) !![1, 0; 0, -1] ∧
      ¬ Commute (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) !![1, 0; 0, -1] := by
  refine ⟨⟨1, ?_⟩, fun h => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · have h01 := congrFun (congrFun h.eq 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem neg_one_not_formal : ¬ ∀ n : ℤ, (-1 : ℤˣ) ^ n = 1 → n = 0 := by
  intro h
  have h2 := h 2 (by simp)
  omega

theorem pauli_exponent_not_unique :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; 0, -1] =
        (↑((-1 : ℤˣ) ^ (1 : ℤ)) : ℤ) • (!![1, 0; 0, -1] * !![0, 1; 1, 0]) ∧
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; 0, -1] =
        (↑((-1 : ℤˣ) ^ (3 : ℤ)) : ℤ) • (!![1, 0; 0, -1] * !![0, 1; 1, 0]) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem formal_X_qCommute {E : Type*} [AddCommGroup E] (B : LinearMap.BilinForm ℤ E) (a b : E) :
    QCommute formalQ (Formal.X B a) (Formal.X B b) := by
  have zMul : ∀ c d : E, monomial (LaurentPolynomial ℤ) formalQ B c *
      monomial (LaurentPolynomial ℤ) formalQ B d = algebraMap (LaurentPolynomial ℤ) _
        ↑(formalQ ^ B c d) * monomial (LaurentPolynomial ℤ) formalQ B (c + d) := by
    intro c d
    simp only [monomial]
    rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom (LaurentPolynomial ℤ) _), ← map_mul]
    exact RingQuot.mkAlgHom_rel (LaurentPolynomial ℤ) (Or.inl ⟨c, d, rfl, rfl⟩)
  refine ⟨B a b - B b a, ?_⟩
  simp only [Formal.X]
  rw [zMul, zMul, add_comm b a, Algebra.smul_def, ← mul_assoc, ← map_mul, ← Units.val_mul,
    ← zpow_add, sub_add_cancel]

end QCommuteWidening
