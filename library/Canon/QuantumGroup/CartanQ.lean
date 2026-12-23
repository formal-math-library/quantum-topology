import Canon.QuantumGroup.CartanQEv

/-!
# The elements `Q(n, δ)` of the Cartan part

Habiro and Lê obtain a basis of the Cartan part of their integral form of a quantized enveloping
algebra from the elements `Q^ev(n)` of the even Cartan part: each `Q^ev(n)` is multiplied by the
square-free monomials `∏ K_j ^ δ_j`, `δ_j ∈ {0, 1}`, in the Cartan generators.

As for `HabiroLe.cartanQEv`, the elements live in the algebra of Laurent polynomials in the
generators `K_j` over the field of rational functions in `v`, which is the group algebra of
`ι → ℤ` over `RatFunc k`; `K_j` is the basis element of the `j`-th unit vector.

## Main definition

* `HabiroLe.cartanQ k d n δ`: the element `Q(n, δ) = Q^ev(n) ∏ K_j ^ δ_j`.
-/

namespace HabiroLe

open AddMonoidAlgebra

variable (k : Type*) [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The element `Q(n, δ)` of the Laurent polynomial algebra in the Cartan generators `K_j`,
`j ∈ ι`, over the field of rational functions in `v`: for a tuple `n` of natural numbers and a
tuple `δ` with every `δ j` in `{0, 1}`,

`Q(n, δ) = Q^ev(n) * ∏ j, K_j ^ δ j`,

where `Q^ev(n)` is `HabiroLe.cartanQEv k d n`, formed with `q_j = v ^ (2 * d j)`, and `K_j` is the
basis element of the `j`-th unit vector of `ι → ℤ`.

The source has `k = ℚ`, the index set of the simple roots of a simple Lie algebra, and for `d j`
the half square length of the `j`-th simple root; here `k` is any field and `d` any family of
natural numbers.

See more: habiro-le-unified-simple-lie p.56
See more: habiro-le-unified-simple-lie p.56
Convention: if `d j = 0` and `n j ≥ 1` for some `j` then `Q^ev(n) = 0` by the convention of `HabiroLe.cartanQEv`, and so `Q(n, δ) = 0`; the source has `d j ≥ 1`. -/
noncomputable def cartanQ (d n : ι → ℕ) (δ : ι → Fin 2) : AddMonoidAlgebra (RatFunc k) (ι → ℤ) :=
  cartanQEv k d n * ∏ j, single (Pi.single j 1) (1 : RatFunc k) ^ (δ j : ℕ)

end HabiroLe
