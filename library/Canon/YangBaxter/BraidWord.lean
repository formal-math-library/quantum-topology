import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Pi

/-!
# The operator of a braid word built from an `R`-matrix

Let `V` be a free module with basis `e₀, …, e_{N-1}` and let `R`, `R'` be two operators on
`V ⊗ V`, given by their matrices in the basis `e_a ⊗ e_b`.  A word in the generators of the braid
group on `m` strands and their inverses acts on the `m`-th tensor power of `V`: a generator acts
by `R` on two neighbouring tensor factors, the inverse of a generator by `R'`.  This file gives
the matrix of that operator in the basis `e_{a₀} ⊗ ⋯ ⊗ e_{a_{m-1}}`; no relation between `R` and
`R'` is needed to write it down.  State sums for link invariants built from an enhanced
Yang–Baxter operator are traces of these matrices.

## Main definitions

* `YangBaxter.letterMatrix R R' m x`: the matrix of one letter.
* `YangBaxter.wordMatrix R R' m w`: the matrix of a word.
* `YangBaxter.wordExponent w`: the exponent sum of a word.
* `YangBaxter.oneTangle R R' μ m w`: the operator on `V` left when the strands `1, …, m - 1` of
  the word are closed up through `μ` and the strand `0` stays open.
-/

namespace YangBaxter

variable {k : Type*} [Semiring k] {N : ℕ}

/-- The matrix of one letter of a braid word on `m` strands, for operators `R` and `R'` on the
tensor square of a space with basis `e₀, …, e_{N-1}`: the letter `(i, true)` (the generator
`σ_i`) acts by `R` and the letter `(i, false)` (its inverse) by `R'` on the tensor factors `i`
and `i + 1`, and both act by the identity on the other factors.  An entry `R (c, d) (a, b)` is
the coefficient of `e_c ⊗ e_d` in the image of `e_a ⊗ e_b`, and the entry of the result in row
`b` and column `a` is the coefficient of `e_{b₀} ⊗ ⋯ ⊗ e_{b_{m-1}}` in the image of
`e_{a₀} ⊗ ⋯ ⊗ e_{a_{m-1}}`. -/
def letterMatrix (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k) (m : ℕ)
    (x : Fin (m - 1) × Bool) : Matrix (Fin m → Fin N) (Fin m → Fin N) k :=
  fun b a =>
    if ∀ j : Fin m, j.val ≠ x.1.val → j.val ≠ x.1.val + 1 → b j = a j then
      (bif x.2 then R else R') (b ⟨x.1.val, by omega⟩, b ⟨x.1.val + 1, by omega⟩)
        (a ⟨x.1.val, by omega⟩, a ⟨x.1.val + 1, by omega⟩)
    else 0

/-- The matrix of a braid word on `m` strands, for operators `R` and `R'` on the tensor square
of a space with basis `e₀, …, e_{N-1}`: the product of the matrices of its letters, in the order
of the word.  As the entry in row `b` and column `a` is the coefficient of `e_b` in the image of
`e_a`, this is the composition of the operators of the letters, the last letter acting first. -/
def wordMatrix (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k) (m : ℕ)
    (w : List (Fin (m - 1) × Bool)) : Matrix (Fin m → Fin N) (Fin m → Fin N) k :=
  (w.map (letterMatrix R R' m)).prod

/-- The exponent sum of a braid word: the number of its letters that are generators minus the
number of its letters that are inverses of generators. -/
def wordExponent {m : ℕ} (w : List (Fin (m - 1) × Bool)) : ℤ :=
  (w.map fun x => bif x.2 then (1 : ℤ) else -1).sum

/-- The operator on `V` obtained from a braid word `w` on `m` strands by closing up all strands
but the first through an operator `μ` of `V`: the matrix of the iterated partial trace, over the
tensor factors `1, …, m - 1`, of the operator of the word composed with `1 ⊗ μ ⊗ ⋯ ⊗ μ`, which
acts first.  Its entry in row `i` and column `l` is the sum, over all labellings `b` and `a` of
the strands with `b₀ = i` and `a₀ = l`, of the entry of `wordMatrix R R' m w` in row `b` and
column `a` times the product over `j = 1, …, m - 1` of `μ (a j) (b j)`, the coefficient of
`e_{a_j}` in the image of `e_{b_j}` under `μ`. -/
def oneTangle {k : Type*} [CommSemiring k] {N : ℕ}
    (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k) (μ : Matrix (Fin N) (Fin N) k) (m : ℕ)
    (w : List (Fin (m - 1) × Bool)) : Matrix (Fin N) (Fin N) k :=
  fun i l => ∑ b : Fin m → Fin N, ∑ a : Fin m → Fin N,
    if ∀ j : Fin m, j.val = 0 → b j = i ∧ a j = l then
      wordMatrix R R' m w b a * ∏ j : Fin m, if j.val = 0 then 1 else μ (a j) (b j)
    else 0

end YangBaxter
