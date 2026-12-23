/-
The derivation of an algebra given by a central element and a deformation of the algebra.
-/
import Mathlib.Algebra.Ring.Hom.Defs

/-!
# Hamiltonian derivations

Let `A` be the fibre at `h = 0` of an algebra `B` over `k[h]`, with `B` flat over `k[h]`.  A central
element of `A` defines a derivation of `A`: lift the element to `B`, take commutators with lifts of
elements of `A`, divide by `h` and reduce modulo `h`.  On the centre of `A` this is the Hamiltonian
vector field of a Poisson bracket.

## Main definitions

* `Published3.IsReductionModulo π h`: the homomorphism `π` reduces an algebra modulo `h`.
* `Published3.IsHamiltonianDerivation π h z D`: the map `D` of `A` is the derivation given by the
  lift `z` to `B` of a central element of `A`.
-/

namespace Published3

variable {A B : Type*} [Ring A] [Ring B] (π : B →+* A) (h z : B) (D : A → A)

/-- The homomorphism `π` *reduces the algebra `B` modulo* the central element `h`: it is onto, its
kernel is `h B`, and `h c = 0` only if `π c = 0`. So it is for the fibre `B / h B` at `h = 0` of an
algebra `B` that is flat over `k[h]`, and for one that is flat over `k[h] / h ^ 2`.

See more: standard textbooks -/
structure IsReductionModulo : Prop where
  /-- `π` is onto. -/
  surjective : Function.Surjective π
  /-- The kernel of `π` is `h B`. -/
  map_eq_zero_iff (b : B) : π b = 0 ↔ ∃ c, b = h * c
  /-- `h` is central. -/
  commute (b : B) : h * b = b * h
  /-- `h` kills nothing outside the kernel of `π`. -/
  map_eq_zero_of_mul (c : B) : h * c = 0 → π c = 0

/-- The map `D` of the algebra `A` is the *Hamiltonian derivation* given by an element `z` of a
deformation `B` of `A`, where `π` reduces `B` to `A` modulo the parameter `h` of the deformation:
for every `b` in `B`, the commutator `z b - b z` is a multiple `h c` of the parameter, and `D` sends
the reduction `π b` of `b` to the reduction `π c`. In short, `D (π b) = π ((z b - b z) / h)`.

Such a `D` exists exactly when `π z` is central in `A`; it is then unique, and it is a derivation.

See more: ganev-jordan-safronov p.30
Convention: the source's deformation is a flat algebra over a ring of functions of `t` and its parameter is `h = t - q`. The derivation depends on the lift `z` of the central element `π z`, up to an inner derivation, so the lift is given. -/
def IsHamiltonianDerivation : Prop :=
  IsReductionModulo π h ∧ ∀ b : B, ∃ c : B, z * b - b * z = h * c ∧ D (π b) = π c

end Published3
