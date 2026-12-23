/-
The annihilator ideal of a trace functional.
-/
import Mathlib.Algebra.Algebra.Defs
import Mathlib.RingTheory.TwoSidedIdeal.Basic

/-!
# The annihilator ideal of a trace functional

Dividing an algebra by this ideal makes the form `τ (a b)` of the trace functional `τ` nondegenerate.

## Main definitions

* `Published2.TraceFunctional.annihilator`: the ideal.
-/

namespace Published2.TraceFunctional

/-- The annihilator ideal of a trace functional `τ` on an algebra `A`: the two-sided ideal of the
elements `a` with `τ (a * b) = 0` for every `b`.

See more: tuba-wenzl-braided p.21
Convention: the source has the Markov trace on a Birman–Murakami–Wenzl algebra; any linear functional with `τ (a * b) = τ (b * a)` is allowed. -/
def annihilator {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (τ : A →ₗ[R] R)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) : TwoSidedIdeal A :=
  .mk' {a | ∀ b, τ (a * b) = 0}
    (fun b => by rw [zero_mul, map_zero])
    (fun ha ha' b => by rw [add_mul, map_add, ha, ha', add_zero])
    (fun ha b => by rw [neg_mul, map_neg, ha, neg_zero])
    (fun ha b => by rw [hτ, ← mul_assoc, hτ, ha])
    (fun ha b => by rw [mul_assoc, ha])

end Published2.TraceFunctional
