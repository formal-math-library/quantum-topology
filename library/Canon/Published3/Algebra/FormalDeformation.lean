/-
Formal deformations of an associative algebra.
-/
import Canon.Hadic.Basic
import Mathlib.RingTheory.Ideal.Maps

/-!
# Formal deformations

A formal deformation of a topological algebra `B` over a field `k` is a topological algebra `A` over
the ring `k⟦h⟧` of formal power series that is topologically free as a module and has the quotient
`B` modulo `h`.

* `Published3.IsFormalDeformation k J π`: the homomorphism `π : A → B` is the reduction modulo `h`
  of a formal deformation `A` of `B`, for the topology on `B` that the ideal `J` gives.
-/

namespace Published3

open PowerSeries

/-- The algebra `A` over the ring `k⟦h⟧` of formal power series, `h = X`, is a **formal
deformation** of the algebra `B` over the field `k`, with the homomorphism `π : A → B` as reduction
modulo `h`: the module `A` over `k⟦h⟧` is topologically free, and `π` induces an isomorphism of
`k`-algebras from `A / h A` to `B`. The algebras are associative with unit and need not be
commutative. The powers of a proper two-sided ideal `J` give the topology of `B`, and those of the
ideal `π⁻¹(J)`, which contains `h`, that of `A`, for which `A` is complete. For `J = 0` the algebra
`B` is discrete, and `A` has the `h`-adic topology.

See more: etingof-kazhdan-quantization-lie-bialgebras p.10
See more: egno-tensor-categories p.134
See more: etingof-kazhdan-quantization-lie-bialgebras p.9
Convention: the second source speaks of the Hopf algebra `B = U(g)`, here only the multiplication is deformed. -/
structure IsFormalDeformation (k : Type*) [Field k] {A B : Type*} [Ring A] [Algebra k⟦X⟧ A]
    [Ring B] [Algebra k B] (J : Ideal B) [J.IsTwoSided] (π : A →+* B) : Prop where
  /-- The module `A` over `k⟦h⟧` is topologically free. -/
  isTopologicallyFree : Hadic.IsTopologicallyFree k A
  /-- The ideal is proper. -/
  ne_top : J ≠ ⊤
  /-- Every Cauchy sequence in `A` has exactly one limit. -/
  existsUnique_limit : ∀ f : ℕ → A, (∀ n, f (n + 1) - f n ∈ J.comap π ^ n) →
    ∃! a, ∀ n, a - f n ∈ J.comap π ^ n
  /-- The reduction is linear over `k`. -/
  map_C_smul : ∀ (c : k) (a : A), π ((C c : k⟦X⟧) • a) = c • π a
  /-- Every element of `B` is a reduction. -/
  surjective : Function.Surjective π
  /-- The elements with reduction `0` are the multiples of `h`. -/
  map_eq_zero_iff : ∀ a, π a = 0 ↔ ∃ b, a = (X : k⟦X⟧) • b

end Published3
