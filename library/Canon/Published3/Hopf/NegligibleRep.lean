/-
Negligible representations of a Hopf algebra with a pivotal element.
-/
import Canon.Hopf.QuantumTrace
import Canon.Hopf.Representation

/-!
# Negligible representations

Let `A` be a Hopf algebra over a commutative ring `R` with a pivotal element `g`, and let `ρ` be a
representation of `A` on a finite free `R`-module.

* `Published3.IsNegligibleRep ρ g`: every endomorphism of the representation `ρ` has quantum
  trace zero at `g`.
-/

namespace Published3

variable {R A V : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid V] [Module R V]

/-- A representation `ρ` of a Hopf algebra `A` on a finite free module `V` is *negligible*, with
respect to a pivotal element `g` of `A`, when every endomorphism `f` of the representation has
quantum trace `Tr (ρ g ∘ f)` equal to zero.

Convention: the formula uses no law of `g`, so `g` is any element of any `R`-algebra `A`; the notion of the source is that at the pivotal element of a Hopf algebra, in the source the element `q^{2ρ}` of a quantum group at a root of unity.

See more: sawin-roots-of-unity p.18 -/
def IsNegligibleRep [Module.Free R V] [Module.Finite R V] (ρ : A →ₐ[R] Module.End R V) (g : A) :
    Prop :=
  ∀ f : Module.End R V, Hopf.IsRepHom ρ ρ f → Hopf.quantumTraceB ρ g f = 0

end Published3
