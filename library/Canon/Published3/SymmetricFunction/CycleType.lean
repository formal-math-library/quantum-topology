/-
The power sum of the cycle type of a permutation.
-/
import Canon.SymmetricFunction.PowerSum
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The power sum of a cycle type

A permutation `w` with cycles of the lengths `ρ₁, ρ₂, …` gives the symmetric function
`p_ρ = p_(ρ₁) p_(ρ₂) ⋯`. The characteristic map of Frobenius is built from it: a function `f` on the
symmetric group goes to the mean of the products `f(w) p_(ρ(w))`.

## Main definitions

* `Published3.cyclePowerSum R n`: the linear map from the group algebra of the symmetric group to
  the symmetric functions with the value `p_(ρ(w))` at `w`.
-/

noncomputable section

namespace Published3

open SymmetricFunction

/-- For a sequence `p` of elements of a commutative algebra, the linear map on the group algebra of
the symmetric group on `n` points that sends a permutation to the product of the elements `p k`, one
for each of its cycles, where `k` is the length of the cycle; fixed points are cycles of length
`1`. -/
def cycleLengthProduct (R : Type*) {A : Type*} [CommRing R] [CommRing A] [Algebra R A] (p : ℕ → A)
    (n : ℕ) : MonoidAlgebra R (Equiv.Perm (Fin n)) →ₗ[R] A :=
  (MonoidAlgebra.basis (Equiv.Perm (Fin n)) R).constr R fun w => (w.partition.parts.map p).prod

/-- The linear map `ψ : R[S_n] → Λ` from the group algebra of the symmetric group on `n` points to
the symmetric functions that sends a permutation `w` to the power sum `p_ρ = p_(ρ₁) p_(ρ₂) ⋯` of its
cycle type `ρ`, the lengths of all its cycles, fixed points included. The characteristic of a class
function `f` is `1 / n!` times the sum of the symmetric functions `f(w) ψ(w)`.

See more: standard textbooks
Convention: symmetric functions over `R` are polynomials in the complete functions, as for `SymmetricFunction.complete`; there is no factor `1 / n!`. -/
def cyclePowerSum (R : Type*) [CommRing R] (n : ℕ) :
    MonoidAlgebra R (Equiv.Perm (Fin n)) →ₗ[R] MvPolynomial ℕ R :=
  cycleLengthProduct R (powerSum R) n

end Published3
