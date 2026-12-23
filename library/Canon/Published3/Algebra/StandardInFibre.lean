/-
Standard monomials of the fibres of a map of exponents.
-/
import Mathlib.Data.Finsupp.MonomialOrder

/-!
# Standard monomials of fibres

A homomorphism `π` from the monoid of exponents to another monoid divides the monomials into its
fibres.  A term order chooses one monomial in every fibre, the smallest one: the standard monomial.
These are the monomials that are standard for the toric ideal of `π`.

## Main definitions

* `Published3.IsStandardInFibre m π u`: the monomial with exponents `u` is the standard one of its
  fibre.
-/

open MonomialOrder

namespace Published3

variable {σ N : Type*} (m : MonomialOrder σ) (π : (σ →₀ ℕ) → N) (u : σ →₀ ℕ)

/-- The monomial with exponents `u` is *standard* for the term order `m` and the map `π` of
exponents: it is the smallest monomial of its fibre, so `u ≤ v` in the term order for every `v` with
`π v = π u`.

Original citation: Sturmfels, Gröbner Bases and Convex Polytopes.
See more: standard notion (Hoşten and Maclagan, The vertex ideal of a lattice, arXiv:math/0012197, §2, proof of
Theorem 2.3)
Convention: in the usual setting `π` is the homomorphism `ℕⁿ → ℤᵈ` of a matrix; here it is any map, for example the one to the classes of a congruence. -/
def IsStandardInFibre : Prop :=
  ∀ v, π v = π u → u ≼[m] v

end Published3
