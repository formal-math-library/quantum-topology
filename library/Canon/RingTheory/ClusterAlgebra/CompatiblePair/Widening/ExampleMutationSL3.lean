import Canon.RingTheory.ClusterAlgebra.CompatiblePair
import Mathlib.LinearAlgebra.Matrix.Notation

namespace CompatiblePairMutationExample

open Matrix

/-- The labels `[1, 8]`, counted from `0`, written as `ex ⊕ ([1, 8] − ex)`: the exchangeable
label `j` is `j + 3` (`ex = {3, 4, 5, 6}`), and the frozen labels are `1, 2, 7, 8`.
See more: Berenstein–Zelevinsky, Quantum cluster algebras, Example 3.2, pdf pp. 5–6.

Catalogue: qt-def-mutation-of-a-compatible-pair. -/
def idx : Fin 4 ⊕ Fin 4 → Fin 8 := Sum.elim (fun j => ⟨j.val + 2, by omega⟩) ![0, 1, 6, 7]

/-- The `8 × 8` skew-symmetric matrix `Λ` of BZ Example 3.2, rows and columns in the order
`1, …, 8`.
See more: Berenstein–Zelevinsky, Quantum cluster algebras, Example 3.2, pdf p. 6.

Catalogue: qt-def-mutation-of-a-compatible-pair. -/
def lambdaSL3 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, -1, -1, -1, 0, 0, 0;
     0, 0, 0, -1, -1, -1, 0, 0;
     1, 0, 0, 0, -1, 0, 1, 0;
     1, 1, 0, 0, 0, 0, 1, 1;
     1, 1, 1, 0, 0, 1, 1, 1;
     0, 1, 0, 0, -1, 0, 0, 1;
     0, 0, -1, -1, -1, 0, 0, 0;
     0, 0, 0, -1, -1, -1, 0, 0]

/-- The `8 × 4` matrix `B̃` of BZ Example 3.2, rows in the order `1, …, 8`, columns indexed by
`ex = {3, 4, 5, 6}`.
See more: Berenstein–Zelevinsky, Quantum cluster algebras, Example 3.2, pdf p. 5.

Catalogue: qt-def-mutation-of-a-compatible-pair. -/
def bSL3 : Matrix (Fin 8) (Fin 4) ℤ :=
  !![-1, 0, 0, 0;
     1, -1, 0, 0;
     0, 1, -1, 0;
     -1, 0, 1, -1;
     1, -1, 0, 1;
     0, 1, -1, 0;
     0, -1, 0, 1;
     0, 0, 0, -1]

/-- The matrix `Λ` of BZ Example 3.2 with its rows and columns labelled by `ex ⊕ ([1, 8] − ex)`.
See more: Berenstein–Zelevinsky, Quantum cluster algebras, Example 3.2, pdf p. 6.

Catalogue: qt-def-mutation-of-a-compatible-pair. -/
def Λ : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℤ := of fun a b => lambdaSL3 (idx a) (idx b)

/-- The matrix `B̃` of BZ Example 3.2 with its rows labelled by `ex ⊕ ([1, 8] − ex)`.
See more: Berenstein–Zelevinsky, Quantum cluster algebras, Example 3.2, pdf p. 5.

Catalogue: qt-def-mutation-of-a-compatible-pair. -/
def B : Matrix (Fin 4 ⊕ Fin 4) (Fin 4) ℤ := of fun a j => bSL3 (idx a) j

/-- The direction `k = 3` of BZ's labels: the first exchangeable index.
See more: Berenstein–Zelevinsky, Quantum cluster algebras, Definition 3.5, pdf p. 7.

Catalogue: qt-def-mutation-of-a-compatible-pair. -/
def k₃ : Fin 4 := 0

/-- The pair `(Λ, B̃)` of BZ Example 3.2 is compatible, with `B̃ᵀ Λ = (2 I₄ | 0)`, so that it lies
in the domain of BZ Definition 3.5.
See more: Berenstein–Zelevinsky, Quantum cluster algebras, Example 3.2, pdf p. 6.
Catalogue: qt-def-mutation-of-a-compatible-pair. -/
theorem isCompatiblePair_sl3 : IsCompatiblePair Λ B :=
  ⟨by decide, fun _ => 2, fun _ => two_pos, by decide⟩

/-- The mutation `μ₃(Λ, B̃) = (Λ', B̃')` of the pair of BZ Example 3.2, computed. In the order
`1, …, 8` of rows and columns,
`Λ'` has rows `(0, 0, 0, −1, −1, 0, 0, 0)`, `(0, 0, −1, −1, −1, −1, 0, 0)`,
`(0, 1, 0, −1, 0, 0, 0, 1)`, `(1, 1, 1, 0, 0, 0, 1, 1)`, `(1, 1, 0, 0, 0, 1, 1, 1)`,
`(0, 1, 0, 0, −1, 0, 0, 1)`, `(0, 0, 0, −1, −1, 0, 0, 0)`, `(0, 0, −1, −1, −1, −1, 0, 0)`, and
`B̃'` has rows `(1, 0, −1, 0)`, `(−1, 0, 0, 0)`, `(0, −1, 1, 0)`, `(1, 0, 0, −1)`,
`(−1, 0, 0, 1)`, `(0, 1, −1, 0)`, `(0, −1, 0, 1)`, `(0, 0, 0, −1)`.
See more: Berenstein–Zelevinsky, Quantum cluster algebras, Definition 3.5 with (3.2) and (3.4),
pdf pp. 6–7, applied to Example 3.2.
Catalogue: qt-def-mutation-of-a-compatible-pair. -/
theorem mutatePair_sl3 : Λ.mutatePair B k₃ =
    (of fun a b => !![0, 0, 0, -1, -1, 0, 0, 0;
                      0, 0, -1, -1, -1, -1, 0, 0;
                      0, 1, 0, -1, 0, 0, 0, 1;
                      1, 1, 1, 0, 0, 0, 1, 1;
                      1, 1, 0, 0, 0, 1, 1, 1;
                      0, 1, 0, 0, -1, 0, 0, 1;
                      0, 0, 0, -1, -1, 0, 0, 0;
                      0, 0, -1, -1, -1, -1, 0, 0] (idx a) (idx b),
     of fun a j => !![1, 0, -1, 0;
                      -1, 0, 0, 0;
                      0, -1, 1, 0;
                      1, 0, 0, -1;
                      -1, 0, 0, 1;
                      0, 1, -1, 0;
                      0, -1, 0, 1;
                      0, 0, 0, -1] (idx a) j) := by
  decide

/-- The mutation in direction `3` is not a sign change, and it moves `Λ`: `Λ' ≠ Λ`, `Λ' ≠ −Λ`
and `B̃' ≠ −B̃`. The matrix `E_+` is not diagonal: `e₁₃ = e₄₃ = 1`, the values
`max(0, −b_{13})` and `max(0, −b_{43})` of (3.2). The entry `b'₁₅ = −1` differs from `b₁₅ = 0`
and from `−b₁₅`: it is `b₁₅ + (|b₁₃| b₃₅ + b₁₃ |b₃₅|)/2` with `b₁₃ = b₃₅ = −1`, the second
case (⸤otherwise⸥) of matrix mutation (2.1).
See more: Berenstein–Zelevinsky, Quantum cluster algebras, (2.1) and (3.2), pdf pp. 4 and 6.
Catalogue: qt-def-mutation-of-a-compatible-pair. -/
theorem mutatePair_sl3_ne :
    (Λ.mutatePair B k₃).1 ≠ Λ ∧ (Λ.mutatePair B k₃).1 ≠ -Λ ∧ (Λ.mutatePair B k₃).2 ≠ -B ∧
      B.mutationMatrixE k₃ 1 (.inr 0) (.inl k₃) = 1 ∧
      B.mutationMatrixE k₃ 1 (.inl 1) (.inl k₃) = 1 ∧
      (Λ.mutatePair B k₃).2 (.inr 0) 2 = -1 ∧ B (.inr 0) 2 = 0 := by
  decide

/-- BZ Proposition 3.4 (1), at this pair: `μ₃(Λ, B̃)` is again compatible, with the same
`D̃ = (2 I₄ | 0)`.
See more: Berenstein–Zelevinsky, Quantum cluster algebras, Proposition 3.4, pdf p. 7.
Catalogue: qt-def-mutation-of-a-compatible-pair. -/
theorem isCompatiblePair_mutatePair_sl3 :
    IsCompatiblePair (Λ.mutatePair B k₃).1 (Λ.mutatePair B k₃).2 :=
  ⟨by decide, fun _ => 2, fun _ => two_pos, by decide⟩

/-- BZ (3.1), at this pair: the `B̃`-part of `μ₃(Λ, B̃)`, which `Matrix.mutatePair` takes as
matrix mutation `μ₃(B̃)`, equals `E_ε B̃ F_ε` for both signs `ε`.
See more: Berenstein–Zelevinsky, Quantum cluster algebras, (3.1)–(3.3), pdf p. 6.
Catalogue: qt-def-mutation-of-a-compatible-pair. -/
theorem mutationMatrixE_mul_mul_mutationMatrixF_sl3 (ε : ℤˣ) :
    B.mutationMatrixE k₃ ε * B * B.mutationMatrixF k₃ ε = (Λ.mutatePair B k₃).2 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> decide

/-- BZ Proposition 3.4 (2), at this pair: `E_−ᵀ Λ E_−` equals the `Λ`-part `E_+ᵀ Λ E_+` of
`μ₃(Λ, B̃)`, although `E_− ≠ E_+`.
See more: Berenstein–Zelevinsky, Quantum cluster algebras, Proposition 3.4, pdf p. 7.
Catalogue: qt-def-mutation-of-a-compatible-pair. -/
theorem mutationMatrixE_conj_sl3_neg :
    (B.mutationMatrixE k₃ (-1))ᵀ * Λ * B.mutationMatrixE k₃ (-1) = (Λ.mutatePair B k₃).1 ∧
      B.mutationMatrixE k₃ (-1) ≠ B.mutationMatrixE k₃ 1 := by
  decide

/-- BZ Proposition 3.6, at this pair: `μ₃(μ₃(Λ, B̃)) = (Λ, B̃)`.
See more: Berenstein–Zelevinsky, Quantum cluster algebras, Proposition 3.6, pdf p. 7.
Catalogue: qt-def-mutation-of-a-compatible-pair. -/
theorem mutatePair_mutatePair_sl3 :
    (Λ.mutatePair B k₃).1.mutatePair (Λ.mutatePair B k₃).2 k₃ = (Λ, B) := by
  decide

end CompatiblePairMutationExample
