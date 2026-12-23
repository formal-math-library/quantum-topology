import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Monomials of the quantum Weyl algebra and the filtration of a discrete function

On the functions on `ℤ ^ r` the quantum Weyl algebra acts by the operators `Q i`, which multiply
the value at `n` by `q ^ n i`, and `E i`, which shift the `i`-th argument by one. Its monomials
`Q ^ α E ^ β` filter the algebra by total degree. Applied to a single function `f` they filter the
module that `f` generates.

## Main definitions

* `Published3.qWeylMonomial q α β`: the operator `Q ^ α E ^ β` on functions on `ℤ ^ r`.
* `Published3.qWeylFiltration q f m`: the span of the functions `Q ^ α E ^ β f` of degree at
  most `m`.
-/

namespace Published3

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {V : Type*} [AddCommGroup V] [Module R V]

/-- The monomial `Q ^ α E ^ β` of the quantum Weyl algebra in `r` variables, for exponents `α`
and `β` in `ℤ ^ r`, as an operator on the functions on `ℤ ^ r` with values in an `R`-module `V`: it
sends `f` to the function `n ↦ q ^ (α₁ n₁ + ⋯ + α_r n_r) • f (n + β)`. This is the product of the
powers `Q i ^ α i` of the operators `(Q i f) n = q ^ n i • f n` and of the powers `E i ^ β i` of
the operators `(E i f) n = f (n + e_i)`, the latter being applied first.

See more: gll-colored-homflypt-function p.26 ; gll-colored-homflypt-function p.25
Convention: the source writes `M i` and `L i` for `Q i` and `E i`; its ring `ℤ[q, q⁻¹]` is any commutative ring `R` with a unit `q`, and the indices `1, …, r` are a finite type `ι`. -/
def qWeylMonomial (q : Rˣ) (α β : ι → ℤ) : Module.End R ((ι → ℤ) → V) where
  toFun f n := q ^ (∑ i, α i * n i) • f (n + β)
  map_add' f g := funext fun n => smul_add _ (f (n + β)) (g (n + β))
  map_smul' c f := funext fun n => smul_comm _ c (f (n + β))

/-- The value of the function `Q ^ α E ^ β f` at `n`. -/
theorem qWeylMonomial_apply (q : Rˣ) (α β : ι → ℤ) (f : (ι → ℤ) → V) (n : ι → ℤ) :
    qWeylMonomial q α β f n = q ^ (∑ i, α i * n i) • f (n + β) :=
  rfl

/-- The step `F_m f` of the filtration of the module that a discrete function `f : ℤ ^ r → V`
generates over the quantum Weyl algebra: the `R`-span of the functions `Q ^ α E ^ β f` for the
monomials with exponents `α`, `β` in `ℕ ^ r` of total degree
`α₁ + ⋯ + α_r + β₁ + ⋯ + β_r` at most `m`.

See more: gll-colored-homflypt-function p.26 ; garoufalidis-le-q-holonomic p.7
Convention: the ring `ℤ[q, q⁻¹]` of the source is any commutative ring `R` with a unit `q`, and the indices `1, …, r` are a finite type `ι`. -/
def qWeylFiltration (q : Rˣ) (f : (ι → ℤ) → V) (m : ℕ) : Submodule R ((ι → ℤ) → V) :=
  Submodule.span R {g | ∃ α β : ι → ℕ, ∑ i, α i + ∑ i, β i ≤ m ∧
    g = qWeylMonomial q (fun i => (α i : ℤ)) (fun i => (β i : ℤ)) f}

end Published3
