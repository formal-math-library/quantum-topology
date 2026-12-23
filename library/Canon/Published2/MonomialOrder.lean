/-
The partial order on the monomials of q-characters.
-/
import Canon.QuantumGroup.QuantumAffineQCharacter
import Mathlib.Algebra.Group.Submonoid.Basic

/-!
# The partial order on the monomials of q-characters

The q-character of a module over a quantum affine algebra is a sum of Laurent monomials in the
variables `Y_{i,a}`.  The monomials `A_{i,a}` are the counterparts of the simple roots, and as the
simple roots order the weights, they order the monomials.

## Main definition

* `Published2.MonomialOrder.IsBelow C q m m'`: the monomial `m'` is the product of `m` with some of
  the monomials `A_{i,a}`.
-/

namespace Published2.MonomialOrder

open QuantumGroup QuantumGroup.QuantumAffine

/-- The **partial order** of Frenkel and Reshetikhin on the Laurent monomials in the variables
`Y_{i,a}`, given by their exponents: `m` is below `m'` when `m' / m` is a product of monomials
`A_{i,a}`, where the product may be empty and may have repeated factors.  The affine analogue of a
weight `λ'` such that `λ' - λ` is a sum of simple roots.

See more: hernandez-leclerc-cluster-algebras-quantum p.16
Convention: any Cartan datum on a finite set; it is a partial order if the Cartan matrix is invertible, as in finite type. -/
def IsBelow {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)
    (m m' : I × ℂˣ →₀ ℤ) : Prop :=
  m' - m ∈ AddSubmonoid.closure (Set.range fun x : I × ℂˣ => aExponent C q x.1 x.2)

end Published2.MonomialOrder
