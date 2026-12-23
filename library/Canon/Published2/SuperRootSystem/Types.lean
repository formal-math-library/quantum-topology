/-
Root systems of Lie superalgebras: types and bases.
-/
import Canon.Published2.ExceptionalRoots
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Types and bases of the root systems of Lie superalgebras

The root system of a basic classical Lie superalgebra consists of a vector space with a bilinear
form, the set of even roots and the set of odd roots. It is given here by the form `B` and the sets
`Φ 0` and `Φ 1`.

## Main definitions

* `Published2.SuperRootSystem.IsTypeD B Φ m n`: the root system of `osp(2m|2n)`.
* `Published2.SuperRootSystem.IsTypeG B Φ`: the root system of `G(3)`.
* `Published2.SuperRootSystem.IsBase K Φ α`: the family `α` is a base of the set of roots `Φ`.
-/

namespace Published2.SuperRootSystem

open ClassicalRoots ExceptionalRoots

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The form `B`, the even roots `Φ 0` and the odd roots `Φ 1` are the root system of
**`osp(2m|2n)`**, of type `D(m,n)`: there are pairwise orthogonal vectors `ε_1, …, ε_m` of square
length `c ≠ 0` and `δ_1, …, δ_n` of square length `-c` such that the even roots are the
`±ε_i ± ε_j`, the `±δ_i ± δ_j` and the `±2δ_j`, and the odd roots are the `±ε_i ± δ_j`.

See more: standard textbooks
Convention: the form is fixed up to a factor only, and the roots need not span the space; for `m = 1` the type is also called `C(n+1)`. -/
def IsTypeD (B : LinearMap.BilinForm K V) (Φ : ZMod 2 → Set V) (m n : ℕ) : Prop :=
  ∃ (c : K) (ε : Fin m → V) (δ : Fin n → V), c ≠ 0 ∧
    (∀ i j, B (ε i) (ε j) = if i = j then c else 0) ∧
    (∀ i j, B (δ i) (δ j) = if i = j then -c else 0) ∧
    (∀ i j, B (ε i) (δ j) = 0 ∧ B (δ j) (ε i) = 0) ∧
    Φ 0 = typeD ε ∪ typeC δ ∧ Φ 1 = {x | ∃ i j, ∃ s t : ℤˣ, x = s • ε i + t • δ j}

/-- The form `B`, the even roots `Φ 0` and the odd roots `Φ 1` are the root system of **`G(3)`**:
there are three vectors `ε_1`, `ε_2`, `ε_3` with sum zero and `(ε_i, ε_i) = -2c`, `(ε_i, ε_j) = c`
for `i ≠ j`, where `c ≠ 0`, and a vector `δ` orthogonal to them of square length `2c`, such that the
even roots are the `ε_i - ε_j`, the `±ε_i` and `±2δ`, and the odd roots are `±δ` and the `±ε_i ± δ`.

See more: standard textbooks
Convention: the form is fixed up to a factor only, and the roots need not span the space. -/
def IsTypeG (B : LinearMap.BilinForm K V) (Φ : ZMod 2 → Set V) : Prop :=
  ∃ (c : K) (ε : Fin 3 → V) (δ : V), c ≠ 0 ∧ ∑ i, ε i = 0 ∧
    (∀ i j, B (ε i) (ε j) = if i = j then -2 * c else c) ∧ B δ δ = 2 * c ∧
    (∀ i, B (ε i) δ = 0 ∧ B δ (ε i) = 0) ∧ Φ 0 = gThreeEven ε δ ∧ Φ 1 = gThreeOdd ε δ

variable (K) in
/-- The finite family `α` is a **base**, or a system of simple roots, of the set `Φ` of the even and
odd roots of a Lie superalgebra: the `α_i` are linearly independent roots, and every root is a
combination of them with integer coefficients that are all nonnegative or all nonpositive.

See more: standard textbooks
Convention: in characteristic zero; the simple roots of `psl(n|n)` are linearly dependent and not covered. -/
def IsBase [CharZero K] {ι : Type*} [Fintype ι] (Φ : Set V) (α : ι → V) : Prop :=
  (∀ i, α i ∈ Φ) ∧ LinearIndependent K α ∧
    ∀ β ∈ Φ, ∃ c : ι → ℤ, ((∀ i, 0 ≤ c i) ∨ ∀ i, c i ≤ 0) ∧ β = ∑ i, c i • α i

end Published2.SuperRootSystem
