/-
The Temperley–Lieb relations between elements of an algebra.
-/
import Mathlib.Algebra.Algebra.Defs

/-!
# The Temperley–Lieb relations

* `Published2.TemperleyLieb.Relations δ e`: elements `e 0, …, e (N - 1)` of an algebra satisfy the
  relations between the generators of a Temperley–Lieb algebra with loop value `δ`.
-/

namespace Published2.TemperleyLieb

/-- Elements `e 0, …, e (N - 1)` of an algebra satisfy the **Temperley–Lieb relations** with loop
value `δ`: each of them is multiplied by `δ` when it is squared, it absorbs an element with a
neighbouring index that stands between two copies of it, and two elements with indices at distance
more than one commute.

See more: ridout-saint-aubin-temperley-lieb p.4
Convention: the elements are numbered from `0`, so that `e i` is the `u_{i+1}` of the source and `N` is its `n - 1`; they lie in any algebra over a commutative semiring, which they need not generate. -/
structure Relations {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (δ : R) {N : ℕ}
    (e : Fin N → A) : Prop where
  /-- The square of an element is `δ` times the element. -/
  mul_self : ∀ i, e i * e i = δ • e i
  /-- An element absorbs a neighbour that stands between two copies of it. -/
  mul_mul_self : ∀ i j : Fin N, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i → e i * e j * e i = e i
  /-- Elements that are neither equal nor neighbours commute. -/
  commute : ∀ i j : Fin N, (i : ℕ) + 1 < j → Commute (e i) (e j)

end Published2.TemperleyLieb
