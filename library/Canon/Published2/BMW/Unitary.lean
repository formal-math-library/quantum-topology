/-
Unitary representations of the Birman–Murakami–Wenzl algebras.
-/
import Canon.BMW.MinusTrace
import Mathlib.Algebra.Star.Unitary
import Mathlib.Data.Complex.Basic

/-!
# Unitary representations of the Birman–Murakami–Wenzl algebras

## Main definitions

* `Published2.BMW.IsUnitary π`: the representation `π` in a `*`-algebra is unitary.
-/

namespace Published2.BMW

open BWMAlgebra

/-- A representation `π` of the Birman–Murakami–Wenzl algebra `D_n(r, q)` in a complex `*`-algebra
is **unitary** when it sends every crossing `g i` to a unitary element and every `e i` to a
self-adjoint one.

See more: Wenzl, Quantum groups and subfactors of type B, C, and D (1990), main theorem
Convention: `D_n(r, q)` is `BWMAlgebra ℂ r d (q⁻¹ - q) n`, as in `BWMAlgebra.IsMarkovTrace`. -/
def IsUnitary {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {r q : ℂˣ} {n : ℕ}
    (π : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₐ[ℂ] A) : Prop :=
  ∀ i : Fin (n - 1), π (g r _ _ i).val ∈ unitary A ∧ IsSelfAdjoint (π (e r _ _ i))

end Published2.BMW
