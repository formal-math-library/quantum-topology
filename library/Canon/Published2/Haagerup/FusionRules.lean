/-
The fusion rules of the Haagerup subfactor.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Fusion rules of the Haagerup subfactor

Let `X` be the `N`-`M`-bimodule of the Haagerup subfactor, of index `(5 + √13) / 2`. The irreducible
`N`-`N`-bimodules in the powers of `X X̄` are `1`, `S`, `S²`, `Y`, `S Y` and `S² Y`, where `S` is
given by an automorphism of order three and `X X̄ = 1 ⊕ Y`. The irreducible `N`-`M`-bimodules are
`X`, `S X`, `S² X` and one more, `Z`, with `X X̄ X = 2 X ⊕ Z`.

The pair `(i, 0)` stands for the bimodule `S ^ i` and `(i, 1)` for `S ^ i Y`. Likewise `some i`
stands for `S ^ i X`, and `none` for `Z`.

## Main definitions

* `Published2.Haagerup.fusion`: the multiplicities in the products of the `N`-`N`-bimodules.
* `Published2.Haagerup.fusionOdd`: the multiplicities in the products of `N`-`N`-bimodules with
  `N`-`M`-bimodules.
* `Published2.Haagerup.fusionMatrix`, `Published2.Haagerup.fusionMatrixOdd`: the matrices of
  multiplication by `X X̄`.
-/

namespace Published2.Haagerup

/-- The fusion rules of the even part of the Haagerup subfactor: `fusion a b c` is the multiplicity
of the irreducible bimodule `c` in the product of `a` and `b`. They follow from `S³ = 1`,
`S Y = Y S²` and `Y² = 1 ⊕ Y ⊕ S Y ⊕ S² Y`: the product `S ^ i Y S ^ j Y` contains `S ^ (i - j)`
once and each of `Y`, `S Y`, `S² Y` once, and the other products are irreducible.

See more: asaeda-haagerup-exotic-subfactors p.6
See more: asaeda-haagerup-exotic-subfactors p.8
Convention: `(i, 0)` stands for `S ^ i` and `(i, 1)` for `S ^ i Y`, where `Y` is the complement of the trivial bimodule in `X X̄`. -/
def fusion (a b c : ZMod 3 × ZMod 2) : ℕ :=
  (if c = (if a.2 = 0 then a.1 + b.1 else a.1 - b.1, a.2 + b.2) then 1 else 0) +
    if a.2 = 1 ∧ b.2 = 1 ∧ c.2 = 1 then 1 else 0

/-- The fusion rules of the `N`-`M`-bimodules of the Haagerup subfactor: `fusionOdd a x y` is the
multiplicity of the irreducible `N`-`M`-bimodule `y` in the product of the `N`-`N`-bimodule `a` with
the `N`-`M`-bimodule `x`. They follow from `Y X = X ⊕ Z`, `S Z = Z` and
`Y Z = X ⊕ S X ⊕ S² X ⊕ 2 Z`.

See more: asaeda-haagerup-exotic-subfactors p.7
See more: asaeda-haagerup-exotic-subfactors p.8
Convention: `some i` stands for `S ^ i X` and `none` for the fourth bimodule `Z`, with `X X̄ X = 2 X ⊕ Z`. -/
def fusionOdd (a : ZMod 3 × ZMod 2) : Option (ZMod 3) → Option (ZMod 3) → ℕ
  | some j, some k => if k = (if a.2 = 0 then a.1 + j else a.1 - j) then 1 else 0
  | some _, none => if a.2 = 0 then 0 else 1
  | none, some _ => if a.2 = 0 then 0 else 1
  | none, none => if a.2 = 0 then 1 else 2

/-- The fusion matrix of the object `X X̄ = 1 ⊕ Y` of the even part of the Haagerup subfactor: the
entry at `a`, `b` is the multiplicity of the irreducible bimodule `b` in the product of `a` with
`1 ⊕ Y`.

See more: asaeda-haagerup-exotic-subfactors p.5
See more: asaeda-haagerup-exotic-subfactors p.7 -/
def fusionMatrix : Matrix (ZMod 3 × ZMod 2) (ZMod 3 × ZMod 2) ℕ :=
  .of fun a b => fusion a (0, 0) b + fusion a (0, 1) b

/-- The matrix of the product with `X X̄ = 1 ⊕ Y` on the `N`-`M`-bimodules of the Haagerup
subfactor: the entry at `x`, `y` is the multiplicity of the irreducible bimodule `y` in the product
of `1 ⊕ Y` with `x`.

See more: asaeda-haagerup-exotic-subfactors p.7
See more: asaeda-haagerup-exotic-subfactors p.8 -/
def fusionMatrixOdd : Matrix (Option (ZMod 3)) (Option (ZMod 3)) ℕ :=
  .of fun x y => fusionOdd (0, 0) x y + fusionOdd (0, 1) x y

end Published2.Haagerup
