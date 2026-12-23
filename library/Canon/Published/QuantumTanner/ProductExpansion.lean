/-
Product expansion of a pair of linear codes.
-/
import Mathlib.Data.Real.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Pi

/-!
# Product expansion of a pair of codes

Let `P` and `Q` be linear codes of words on finite sets `A` and `B`. The arrays on `A × B` whose
columns are in `P` form the tensor product of `P` with all words on `B`, and those whose rows are in
`Q` the tensor product of all words on `A` with `Q`. The pair of codes is *product-expanding* if
each sum of two such arrays is the sum of two such arrays with few nonzero columns and rows, as
compared to the weight of the sum. The local codes of good quantum Tanner codes have this property.

* `Published.QuantumTanner.columnCode`, `Published.QuantumTanner.rowCode`: the two codes of arrays.
* `Published.QuantumTanner.IsProductExpanding`: product expansion.
-/

namespace Published.QuantumTanner

variable {A B F : Type*} [Field F]

/-- The *tensor product of a code with all words*, `P ⊗ F^B`: the arrays on `A × B` all of whose
columns are in the code `P` of words on `A`.

See more: abn-nlts-hamiltonians-good p.9
Convention: the first index of an array runs along its columns. -/
def columnCode (P : Submodule F (A → F)) (B : Type*) : Submodule F (A × B → F) :=
  ⨅ b : B, P.comap (LinearMap.funLeft F F fun a : A => (a, b))

/-- The *tensor product of all words with a code*, `F^A ⊗ Q`: the arrays on `A × B` all of whose
rows are in the code `Q` of words on `B`.

See more: abn-nlts-hamiltonians-good p.9
Convention: the second index of an array runs along its rows. -/
def rowCode (A : Type*) (Q : Submodule F (B → F)) : Submodule F (A × B → F) :=
  ⨅ a : A, Q.comap (LinearMap.funLeft F F fun b : B => (a, b))

variable [Fintype A] [Fintype B] [DecidableEq F]

/-- A pair of linear codes `P` and `Q`, of words on `A` and on `B`, is *`ρ`-product-expanding* if
each array `x` in the sum of `P ⊗ F^B` and `F^A ⊗ Q` is the sum of an array `c` of the first and an
array `r` of the second with the following property: `ρ` times the number of places in the nonzero
columns of `c` and in the nonzero rows of `r`, where a place in both counts twice, is at most the
Hamming weight of `x`.

See more: standard textbooks
Convention: a column has `|A|` places and a row `|B|`, so for codes of one length `n` the condition is that the weight of `x` is at least `ρ * n` times the number of these columns and rows. -/
def IsProductExpanding (P : Submodule F (A → F)) (Q : Submodule F (B → F)) (ρ : ℝ) : Prop :=
  ∀ x ∈ columnCode P B ⊔ rowCode A Q, ∃ c ∈ columnCode P B, ∃ r ∈ rowCode A Q, c + r = x ∧
    ρ * (Fintype.card A * hammingNorm (fun b a => c (a, b)) +
      Fintype.card B * hammingNorm (fun a b => r (a, b))) ≤ hammingNorm x

end Published.QuantumTanner
