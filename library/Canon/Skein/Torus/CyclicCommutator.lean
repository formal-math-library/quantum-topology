/-
The cyclic commutator relations among three elements of an algebra.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Set.Image

/-!
# The cyclic commutator relations `C(t₁, t₂, t₃)`

Let `A` be a unit of a commutative ring `R`. For elements `a`, `b` of an algebra over `R` write
`[a, b]_A = A a b - A⁻¹ b a` for their deformed commutator, and put `δ = A² - A⁻²`. For three
elements `t₁, t₂, t₃` of the algebra, `C(t₁, t₂, t₃)` is the set of the three relations

`[t₁, t₂]_A = δ t₃`, `[t₂, t₃]_A = δ t₁`, `[t₃, t₁]_A = δ t₂`.

These are the relations that hold in the Kauffman bracket skein algebra of the torus among the
three simple closed curves of slopes `(1, 0)`, `(0, 1)` and `(1, 1)`.

## Main definitions

* `Skein.cyclicCommutatorRelators A t`: the set `C(t₁, t₂, t₃)`, each relation being given by
  the element that it sets to zero.
-/

namespace Skein

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B]

/-- The relation set `C(t₁, t₂, t₃)` of three elements of an algebra `B` over a commutative ring
`R` with a unit `A`: the three relations `[tᵢ, tᵢ₊₁]_A = δ tᵢ₊₂`, with indices read modulo `3`,
where `[a, b]_A = A a b - A⁻¹ b a` is the deformed commutator and `δ = A² - A⁻²`. A relation
`x = y` is recorded as the element `x - y` of `B`, so the set consists of the three elements
`[tᵢ, tᵢ₊₁]_A - δ tᵢ₊₂`. The three elements are given as a family `t` indexed by `Fin 3`: `t 0`,
`t 1`, `t 2` stand for `t₁`, `t₂`, `t₃`.

See more: bullock-przytycki-multiplicative p.5
See more: bullock-przytycki-multiplicative p.5 -/
def cyclicCommutatorRelators (A : Rˣ) (t : Fin 3 → B) : Set B :=
  Set.range fun i : Fin 3 =>
    (A : R) • (t i * t (i + 1)) - (↑A⁻¹ : R) • (t (i + 1) * t i) -
      ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • t (i + 2)

end Skein
