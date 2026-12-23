/-
The integral core form of a quantum group over the ring of square roots of cyclotomic values.
-/
import Canon.QuantumGroup.CyclotomicSqrtExtension
import Canon.QuantumGroup.PBWDividedElement
import Mathlib.Data.PNat.Defs
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.NumberTheory.Divisors

/-!
# The integral core form `X_ℤ`

Let `A = ℤ[v, v⁻¹]` act on the field `k(v)` through `v ↦ v` and let `Ã` be `A` with a square root
`s_e` of each cyclotomic value `φ_e(q)`, `q = v²`. Habiro and Lê dilate the elements `e(n, δ)` of
the quantum group by the square roots of `(q; q)_n`, a product of such values up to sign, and
call the `Ã`-module spanned by the results the integral core form `X_ℤ`.

## Main definitions

* `CyclotomicSqrtExtension.sqrtQPochhammer d m`: a square root in `Ã` of the product of the
  `q ^ (d j) - 1`, `j = 1, …, m`, that is of `(q_d; q_d)_m` up to sign, where `q_d = q ^ d`.
* `QuantumGroup.Uq.integralCoreForm k C w`: the submodule `X_ℤ` of the extension of the quantum
  group to `Ã`.
-/

noncomputable section

open TensorProduct

/-- The square root in `Ã` of `(-1) ^ m (q ^ d; q ^ d)_m = ∏_{j = 1}^m (q ^ (d j) - 1)` that is the
product of the adjoined roots `s_e`, over `j = 1, …, m` and the divisors `e` of `d j`. -/
def CyclotomicSqrtExtension.sqrtQPochhammer (d m : ℕ) : CyclotomicSqrtExtension :=
  ∏ j ∈ Finset.range m, ∏ e ∈ (d * (j + 1)).divisors,
    CyclotomicSqrtExtension.sqrtCyclotomic e.toPNat'

/-- The algebra structure of `k(v)` over `ℤ[v, v⁻¹]` that sends `v` to the variable. -/
abbrev RatFunc.intLaurentAlgebra (k : Type*) [Field k] :
    Algebra (LaurentPolynomial ℤ) (RatFunc k) :=
  (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc k))
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero)).toAlgebra

namespace QuantumGroup

attribute [local instance] RatFunc.intLaurentAlgebra

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [Field k]

/-- The integral core form `X_ℤ` of the quantum group `U` of a Cartan datum over `k(v)`, attached
to a word `w = (i_1, …, i_t)` in the simple reflections: the `Ã`-submodule of `Ã ⊗ U`, the tensor
product over `A = ℤ[v, v⁻¹]`, spanned by the elements `√((q; q)_n) e(n, δ)`, for `n` in
`ℕ^t × ℕ^ℓ × ℕ^t` and `δ` in `{0, 1}^ℓ`. Here `(q; q)_n` is the product over the coordinates of
`n` of the factorials `(q_γ; q_γ)_(n_i)`, with `q_γ = q ^ d` for the symmetrizer `d` of the letter
at the position of the root `γ` in the two outer blocks and of the simple root in the middle one.

See more: habiro-le-unified-simple-lie p.63
See more: habiro-le-unified-simple-lie p.63
Convention: √ of (q; q)_n, a product of cyclotomic values up to sign, is the product of the adjoined roots; the module is taken inside Ã ⊗ U over k(v), where the free module Ã ⊗ U_ℤ lies; that the generators form a basis is a theorem; any field, Cartan datum and word are allowed. -/
def Uq.integralCoreForm (C : CartanDatum I) (w : List I) :
    Submodule CyclotomicSqrtExtension
      (CyclotomicSqrtExtension ⊗[LaurentPolynomial ℤ]
        Uq (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C)) :=
  Submodule.span CyclotomicSqrtExtension (Set.range fun p :
      ((Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ)) × (I → Fin 2) =>
    ((∏ r, CyclotomicSqrtExtension.sqrtQPochhammer (C.d (w.get r)) (p.1.1 r)) *
          (∏ j, CyclotomicSqrtExtension.sqrtQPochhammer (C.d j) (p.1.2.1 j)) *
        ∏ r, CyclotomicSqrtExtension.sqrtQPochhammer (C.d (w.get r)) (p.1.2.2 r)) •
      ((1 : CyclotomicSqrtExtension) ⊗ₜ[LaurentPolynomial ℤ]
        Uq.pbwDividedElement k C w p.1 p.2))

end QuantumGroup

end
