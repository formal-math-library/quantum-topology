/-
The integer signature and the real signature agree.

`Matrix.intSignature` is defined for integer matrices through the rational quadratic form, and
`Matrix.signature` for real matrices through the real roots of the characteristic polynomial.
For a symmetric integer matrix the two give the same integer.
-/
import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Basic.Widening.EigenvalueSignature
import Canon.Lemmas.Inertia.Basic

namespace Matrix

/-- A symmetric integer matrix, read with real entries, is Hermitian. -/
theorem IsSymm.isHermitian_map_intCast {n : Type*} {Λ : Matrix n n ℤ} (hΛ : Λ.IsSymm) :
    (Λ.map (Int.cast : ℤ → ℝ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.transpose_map,
    hΛ.eq]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For a symmetric integer matrix, `Matrix.intSignature` is `Matrix.signature` of the same
matrix read with real entries. -/
theorem intSignature_eq_signature_map (Λ : Matrix n n ℤ) (hΛ : Λ.IsSymm) :
    Λ.intSignature = (Λ.map (Int.cast : ℤ → ℝ)).signature := by
  have h := hΛ.isHermitian_map_intCast
  rw [ReshetikhinTuraevEigenSignature.signature_eq_card_pos_sub_card_neg Λ h, Matrix.signature,
    Matrix.posInertia_eq_card_of_isHermitian h, Matrix.negInertia_eq_card_of_isHermitian h,
    Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq]
  rfl

/-- The helper that field notation finds on an integer matrix, in files where the real signature
is not imported, has the value of `Matrix.intSignature`. -/
theorem _root_.Function.signature_eq_intSignature (Λ : Matrix n n ℤ) :
    Function.signature Λ = Λ.intSignature :=
  rfl

/-- The integer signature of the hyperbolic form `!![0, 1; 1, 0]` is the real signature of the
same matrix. -/
theorem intSignature_hyperbolic : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).intSignature =
    (!![(0 : ℝ), 1; 1, 0]).signature := by
  rw [intSignature_eq_signature_map _ (by ext i j; fin_cases i <;> fin_cases j <;> rfl)]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end Matrix
