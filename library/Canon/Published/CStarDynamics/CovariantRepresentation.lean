import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Complex.Circle

/-!
# Covariant representations of twisted C⋆-dynamical systems

A twisted C⋆-dynamical system is an action of a group on a C⋆-algebra together with a 2-cocycle of
the group with values in the circle. A covariant representation represents the algebra on a
Hilbert space and each group element by a unitary operator, so that the unitaries implement the
action and multiply up to the values of the cocycle.

## Main definitions

* `Published.CStarDynamics.TwistedSystem G A`: twisted C⋆-dynamical systems of the group `G` and
  the C⋆-algebra `A`.
* `Published.CStarDynamics.IsCovariantRepresentation S π u`: the representation `π` and the
  unitaries `u` form a covariant representation of the system `S`.
-/

namespace Published.CStarDynamics

/-- A twisted C⋆-dynamical system: an action of the group `G` on the C⋆-algebra `A` by
⋆-automorphisms, and a 2-cocycle of `G` with values in the circle, which is `1` as soon as one of
its arguments is the unit.

See more: ogata-classification-pure-states p.12
See more: ogata-classification-pure-states p.4
Convention: the group is any group without topology, where the source takes a finite one, and the action is any action on a unital C⋆-algebra, where the source takes the on-site action on the algebra of a spin chain. -/
structure TwistedSystem (G A : Type*) [Group G] [CStarAlgebra A] where
  /-- The action of the group. -/
  action : G →* (A ≃⋆ₐ[ℂ] A)
  /-- The cocycle. -/
  cocycle : G → G → Circle
  /-- The cocycle identity. -/
  cocycle_mul_cocycle : ∀ g h k,
    cocycle g h * cocycle (g * h) k = cocycle h k * cocycle g (h * k)
  /-- The cocycle is normalised on the right. -/
  cocycle_one_right : ∀ g, cocycle g 1 = 1
  /-- The cocycle is normalised on the left. -/
  cocycle_one_left : ∀ g, cocycle 1 g = 1

/-- A covariant representation of a twisted C⋆-dynamical system on a Hilbert space `H`: a
representation `π` of the C⋆-algebra and a unitary operator `u g` for each group element `g`, such
that `u g` implements the action of `g` and `u g * u h` is `u (g * h)` times the value of the
cocycle at `g`, `h`.

See more: ogata-classification-pure-states p.12
See more: ogata-classification-pure-states p.5
Convention: the representation of the unital C⋆-algebra is unital. -/
structure IsCovariantRepresentation {G A H : Type*} [Group G] [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (S : TwistedSystem G A)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (u : G → unitary (H →L[ℂ] H)) : Prop where
  /-- The unitaries implement the action. -/
  implements : ∀ g a, (u g : H →L[ℂ] H) * π a * star (u g : H →L[ℂ] H) = π (S.action g a)
  /-- The unitaries multiply up to the cocycle. -/
  mul : ∀ g h, (u g : H →L[ℂ] H) * u h = (S.cocycle g h : ℂ) • (u (g * h) : H →L[ℂ] H)

end Published.CStarDynamics
