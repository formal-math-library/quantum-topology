/-
The parameter of a root of a Cartan datum.
-/
import Canon.RootSystem.Basic

/-!
# The parameter `v_α` of a root and the symbol `{n}_α`

Let `C` be a Cartan datum and `v` a unit of a ring `k`.  Every root `α` has its own parameter
`v_α = v ^ d_α`, where `d_α = (α, α) / 2` is half its square length for the invariant form.  The
quantum numbers of the root are formed with this parameter: the symbol `{n}_α = v_α^n - v_α^(-n)`,
and the quantum integer `[n]_α = {n}_α / {1}_α`.  For a simple root `α_i` the parameter is
`v_i = v ^ d i`, and `{1}_i = v_i - v_i⁻¹` is the denominator of the commutator of the generators
`E_i` and `F_i` of the quantized enveloping algebra.

## Main definitions

* `Published3.QuantumGroup.rootParameter C v α`: the parameter `v_α`.
* `Published3.QuantumGroup.rootBrace C v α n`: the symbol `{n}_α`.
-/

namespace Published3.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type*} [Ring k] (v : kˣ) (α : I → ℤ)

/-- The parameter `v_α = v ^ d_α` of a root `α`, where `d_α = (α, α) / 2` for the invariant form of
the Cartan datum.  For the simple root `α_i` it is `v ^ d i`.

See more: habiro-le-unified-simple-lie p.36
Convention: `α` holds the coefficients of a root on the simple roots, and may be any element of the root lattice, where `(α, α)` is even; `v` is a unit of any ring, in the source the indeterminate of `ℤ[v, v⁻¹]`. -/
def rootParameter : kˣ :=
  v ^ (C.rootNorm α / 2)

/-- The symbol `{n}_α = v_α ^ n - v_α ^ (-n)` of a root `α` and an integer `n`.

See more: habiro-le-unified-simple-lie p.36
Convention: `n` may be negative, and `α` and `v` are as general as for `v_α`. -/
def rootBrace (n : ℤ) : k :=
  ((rootParameter C v α ^ n : kˣ) : k) - ((rootParameter C v α ^ (-n) : kˣ) : k)

end Published3.QuantumGroup
