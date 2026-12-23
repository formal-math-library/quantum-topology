/-
Matrix coefficients of a representation of an algebra.
-/
import Mathlib.Algebra.Algebra.Hom
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Matrix coefficients

For a representation of an algebra `A` on a module `V`, a vector `v` and a covector `f` of `V` give
the linear form `a ↦ f (a v)` on `A`.  In a basis of `V` these forms are the entries of the matrices
by which `A` acts; those of the standard representation of `U_q(sl₂)` are the generators of the
quantum coordinate ring.

## Main definitions

* `Published3.matrixCoefficient ρ f v`: the linear form `a ↦ f (ρ a v)`.
-/

namespace Published3

variable {k A V : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [AddCommMonoid V] [Module k V]

/-- The **matrix coefficient** `c_{f,v}` of a representation `ρ` of an algebra `A` on `V`, for a
vector `v` of `V` and a linear form `f` on `V`: the linear form on `A` that sends `a` to `f (a v)`,
where `a v = ρ a v`.

Convention: `A` is any algebra over a commutative semiring and `V` any module with a representation of `A`; the source takes a Hopf algebra over a field and a finite-dimensional representation.

See more: bzbj-integrating-quantum-groups p.42 -/
def matrixCoefficient (ρ : A →ₐ[k] Module.End k V) (f : Module.Dual k V) (v : V) :
    Module.Dual k A :=
  f ∘ₗ LinearMap.applyₗ v ∘ₗ ρ.toLinearMap

end Published3
