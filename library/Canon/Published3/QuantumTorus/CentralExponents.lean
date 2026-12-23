/-
The exponents of the central monomials of a quantum torus.
-/
import Canon.Skein.QuantumTorus
import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Central exponents of a quantum torus

In the quantum torus `Skein.QuantumTorus R q ω` of a lattice `Λ` the generators `e a` and `e b`
commute up to a power of `q`.

* `Published3.QuantumTorus.centralExponents q ω`: the subgroup of those `a` for which `e a` commutes
  with every `e b`. At a root of unity it has finite index, and over a domain the centre of the
  quantum torus is spanned by the `e a` with `a` in it.
-/

namespace Published3.QuantumTorus

variable {R : Type*} [CommRing R] {Λ : Type*} [AddCommGroup Λ]

/-- The **central exponents** of the quantum torus of the form `ω` on `Λ` at the unit `q`: the
subgroup of the `a` in `Λ` with `q ^ ω a b = q ^ ω b a` for all `b`. If `ω` is skew-symmetric and
`q ^ 2` has order `N`, this is the kernel of `ω` modulo `N`.

See more: korinman-stated-skein-survey p.17; korinman-unicity-reduced-stated p.7
Convention: `ω` need not be skew-symmetric and `q` need not be a root of unity; the relation of the quantum torus is `e a * e b = q ^ ω a b • e (a + b)`. -/
def centralExponents (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) : AddSubgroup Λ where
  carrier := {a | ∀ b, q ^ ω a b = q ^ ω b a}
  zero_mem' b := by simp
  add_mem' {a a'} ha ha' b := by
    simp only [map_add, AddMonoidHom.add_apply, zpow_add, ha b, ha' b]
  neg_mem' {a} ha b := by
    simp only [map_neg, AddMonoidHom.neg_apply, zpow_neg, ha b]

end Published3.QuantumTorus
