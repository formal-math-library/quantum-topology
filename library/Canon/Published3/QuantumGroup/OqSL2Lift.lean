/-
The universal property of the quantum coordinate ring of `SL(2)`.
-/
import Canon.Lemmas.QuantumGroup.OqSL2.Basic

/-!
# The universal property of `O_q(SL(2))`

An algebra map out of the quantum coordinate ring `O_q(SL(2))` is the same thing as a `2 × 2`
matrix over the target whose entries satisfy the defining relations of this ring.

## Main definition

* `Published3.OqSL2.lift`: the bijection between the two.
-/

noncomputable section

open QuantumGroup QuantumGroup.OqSL2

namespace Published3

variable {R : Type*} [CommRing R] (q : Rˣ) {B : Type*} [Ring B] [Algebra R B]

/-- The universal property of the quantum coordinate ring `O_q(SL(2))`, for an `R`-algebra `B`: a
`2 × 2` matrix over `B`, with rows `a' b'` and `c' d'`, whose entries satisfy the defining relations
`c' a' = q a' c'`, `d' b' = q b' d'`, `b' a' = q a' b'`, `d' c' = q c' d'`, `b' c' = c' b'`,
`a' d' - q⁻¹ b' c' = 1` and `d' a' - q c' b' = 1`, is sent to the algebra map `O_q(SL(2)) → B` with
`a ↦ a'`, `b ↦ b'`, `c ↦ c'` and `d ↦ d'`.  This is a bijection onto all algebra maps to `B`; its
inverse sends an algebra map to the matrix of the images of the generators.

See more: costantino-le-stated-skein p.24
Convention: the parameter is the scalar in `b a = q a b`, so that the ring of the source is the case `q ^ 2`; the algebra `B` need not be commutative. -/
def OqSL2.lift :
    {M : Matrix (Fin 2) (Fin 2) B //
      M 1 0 * M 0 0 = q • (M 0 0 * M 1 0) ∧ M 1 1 * M 0 1 = q • (M 0 1 * M 1 1) ∧
      M 0 1 * M 0 0 = q • (M 0 0 * M 0 1) ∧ M 1 1 * M 1 0 = q • (M 1 0 * M 1 1) ∧
      M 0 1 * M 1 0 = M 1 0 * M 0 1 ∧ M 0 0 * M 1 1 - q⁻¹ • (M 0 1 * M 1 0) = 1 ∧
      M 1 1 * M 0 0 - q • (M 1 0 * M 0 1) = 1} ≃ (OqSL2 R q →ₐ[R] B) where
  toFun M := QuantumGroup.OqSL2.lift q (M.1 0 0) (M.1 0 1) (M.1 1 0) (M.1 1 1) M.2.1 M.2.2.1
    M.2.2.2.1 M.2.2.2.2.1 M.2.2.2.2.2.1 M.2.2.2.2.2.2.1 M.2.2.2.2.2.2.2
  invFun f := ⟨!![f a, f b; f c, f d], by
    simp [← map_mul, c_mul_a, d_mul_b, b_mul_a, d_mul_c, b_mul_c, a_mul_d, d_mul_a,
      Units.smul_def]⟩
  left_inv M := Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp
  right_inv f := algHom_ext (by simp) (by simp) (by simp) (by simp)

end Published3

end
