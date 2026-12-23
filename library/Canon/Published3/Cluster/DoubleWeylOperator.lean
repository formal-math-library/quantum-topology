import Canon.Cluster.QuantumIntertwiner

/-!
# The Weyl operators of the quantum double of a feed

Fock and Goncharov let the logarithms `x_p` and `b_p` of the generators of the quantum torus of the
cluster double of a feed act on `L²(ℝ^I)` by self-adjoint operators of first order. The exponentials
of their real linear combinations are unitary operators, which are defined everywhere.

## Main definition

* `Published3.doubleWeylOperator`: the unitary operators.
-/

noncomputable section

open Cluster

namespace Published3

variable {I : Type*} [Fintype I]

/-- The **Weyl operators of the quantum double** of a feed `f = (I, ε, d)`: for the pair
`u = (s, t)` of vectors of `ℝ^I` the unitary operator `exp (i ∑ p, (s p * x p + t p * b p))` of
`L²(ℝ^I)`. Here `x p = πi ħ_p ∂/∂a_p - ∑ q, ε p q * a q` and `b p = 2 a p`, with `ħ_p = ħ / d p`,
represent the logarithms of the generators `X_p` and `B_p` of the quantum torus of the double. So
the operator takes `h` to the function `a ↦ exp (i ℓ(a - v / 2)) h (a - v)`, where `v p = π ħ_p s p`
and `ℓ(a) = ∑ p, (2 t p * a p - s p * ∑ q, ε p q * a q)`.

See more: fock-goncharov-quantum-dilogarithm p.34
See more: fock-goncharov-quantum-dilogarithm p.33
Convention: the source has the self-adjoint operators `x p` and `b p`, of which continuous functions are taken; these are the unitary exponentials of their real linear combinations, the Weyl form of the representation. It is the realisation (78), as for `Cluster.RationalFeed.xGroup`. -/
def doubleWeylOperator (f : RationalFeed I) (ħ : ℝ) (u : (I → ℝ) × (I → ℝ)) :
    Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I :=
  Schrodinger.translation (fun p => -(Real.pi * (ħ / f.d p) * u.1 p / 2)) *
    Schrodinger.phase ⟨fun a => ∑ p, (2 * u.2 p * a p - u.1 p * f.logMonomial p a), by fun_prop⟩ *
    Schrodinger.translation (fun p => -(Real.pi * (ħ / f.d p) * u.1 p / 2))

end Published3
