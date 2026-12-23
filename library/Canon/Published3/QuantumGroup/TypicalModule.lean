/-
The typical weight modules of the unrolled quantum group of `sl(2)`.
-/
import Canon.QuantumGroup.UnrolledWeight
import Mathlib.CategoryTheory.Simple

/-!
# Typical weight modules

Let `q = exp (π i / r)`.  A simple weight module of the unrolled quantum group `U_q^H sl(2)` is
typical when its highest weight, lowered by `r - 1`, is not an integer or is a multiple of `r`.

## Main definitions

* `Published3.UnrolledSl2.isTypical r`: the typical weight modules at level `r`, as a property of
  the objects of the category `QuantumGroup.UnrolledSl2.WeightModuleB r`.
-/

open CategoryTheory QuantumGroup QuantumGroup.UnrolledSl2

namespace Published3.UnrolledSl2

/-- The typical weight modules of the unrolled quantum group of `sl(2)` at `q = exp (π i / r)`: the
simple weight modules with a highest weight vector, that is a non-zero vector `x` with `E x = 0`
and `H x = λ x`, whose weight `λ` satisfies `λ - (r - 1) ∈ (ℂ ∖ ℤ) ∪ r ℤ`.

See more: costantino-geer-patureau-surgery-non-semisimple p.38
Convention: the source takes `r ≥ 2`; for `r = 1`, where `E` and `F` act by zero, every simple weight module is typical, and for `r = 0` there is no simple weight module. -/
def isTypical (r : ℕ) : ObjectProperty (WeightModuleB r) := fun V =>
  Simple V.obj ∧ ∃ (x : V.obj.V) (α : ℂ), x ≠ 0 ∧ V.obj.ρ E x = 0 ∧
    V.obj.ρ H x = (α + (r - 1)) • x ∧ ((∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r)

end Published3.UnrolledSl2
