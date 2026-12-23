/-
The quasi-R-matrix of a quantum group along a word in the simple reflections.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Canon.QuantumGroup.LusztigRepQuasiR
import Canon.QuantumGroup.PBW

/-!
# The quasi-R-matrix along a word

Let `U` be the quantum group of a Cartan datum at a parameter `q`, and let `w` be a word in the
simple reflections, with roots `γ_1, …, γ_t` and root vectors `E_r`, `F_r`.  The quasi-R-matrix
along `w` is the formal sum of the tensors `F_n ⊗ E_n` over all families `n` of exponents, where
`F_n` and `E_n` are multiples of the ordered monomials in the divided powers of the root vectors:

`F_n ⊗ E_n = ∏_r (-1) ^ n_r q_r ^ (-n_r (n_r - 1) / 2) {n_r}_r! • F ^ (n) ⊗ E ^ (n)`,

with `q_r = q ^ ((γ_r, γ_r) / 2)` and
`{m}_r! = (q_r - q_r⁻¹) (q_r² - q_r⁻²) ⋯ (q_r ^ m - q_r ^ (-m))`.

Its component of degree `ν` is the sum over the families with `∑ n_r γ_r = ν`, a finite sum when
`w` is reduced.  For a reduced word of the longest element, and `q` not a root of unity, it is the
quasi-R-matrix of `U`.

## Main definitions

* `Published3.quasiRMatrix k q C w ν`: the component of degree `ν`.
-/

namespace Published3

open _root_.QuantumGroup TensorProduct

variable {I : Type*} [DecidableEq I]

/-- The component `Θ_ν`, for `ν` in the root lattice, of the quasi-R-matrix along a word `w` with
the roots `γ_r`: the sum, over the families `n` of exponents with `∑ n_r γ_r = ν`, of the tensors
`F_n ⊗ E_n`, which are the products of the numbers `(-1) ^ n_r q_r ^ (-n_r (n_r - 1) / 2) {n_r}_r!`
and of the ordered monomials `F ^ (n)` and `E ^ (n)` in the divided powers of the root vectors.
Here `q_r` is `q ^ d i` for the letter `i` of `w` at `r`.

See more: habiro-le-unified-simple-lie p.42
See more: habiro-le-unified-simple-lie p.43
See more: balagovic-kolb-universal-k-matrix p.17
Convention: any word is allowed, where the sources take a reduced word of the longest element; for other words an infinite sum is read as `0`; `q` is any unit of a field, in the sources an indeterminate, and a divided power whose quantum factorial vanishes is read as `0`. -/
noncomputable def quasiRMatrix (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I) (w : List I)
    (ν : I →₀ ℤ) : Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C) :=
  ∑ᶠ (n : Fin w.length → ℕ) (_ : ∑ r, n r • C.wordRoot w r = ν),
    (∏ r, (-1) ^ n r * (((q ^ C.d (w.get r)) ^ (-((n r).choose 2 : ℤ)) : kˣ) : k) *
        curlyQFactorial (q ^ C.d (w.get r)) (n r)) •
      (Uq.negDividedMonomial k q C w n ⊗ₜ[k] Uq.posDividedMonomial k q C w n)

end Published3
