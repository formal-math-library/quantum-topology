/-
Weyl modules of the restricted quantum group, as universal finite quotients of Verma modules.
-/
import Canon.QuantumGroup.RestrictedVerma
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Weyl modules as universal finite quotients of Verma modules

Let `U` be the restricted quantum group (Lusztig's form with divided powers) of a Cartan datum,
at a unit `ζ` of a commutative ring `B`, and let `M(x)` be its Verma module of highest weight
`x`.  A Weyl module of highest weight `x` is a quotient of `M(x)` that is finitely generated over
`B` and through which every quotient of `M(x)` that is finitely generated over `B` factors.

## Main definitions

* `QuantumGroup.RestrictedUq.IsWeylModule C B ζ x π`: the homomorphism `π : M(x) → Δ` of
  `U`-modules is a Weyl module of highest weight `x`.
-/

namespace QuantumGroup

namespace RestrictedUq

universe u v w

variable {I : Type u} (C : CartanDatum I) (B : Type v) [CommRing B] (ζ : Bˣ)

/-- A homomorphism `π : M(x) → Δ` of modules over the restricted quantum group `U` at a unit `ζ`
of a commutative ring `B` is a **Weyl module** of highest weight `x` when it is a surjection
from the Verma module `M(x) = U ⊗_{U(b)} C_x` onto a `U`-module `Δ` that is finitely generated
as a `B`-module, and it is universal among such quotients: whenever `p : M(x) → V` is a
surjection of `U`-modules with `V` finitely generated over `B`, there is exactly one
homomorphism `f : Δ → V` of `U`-modules with `f ∘ π = p`.

Here `U` is Lusztig's form with divided powers of the quantum group of the Cartan datum `C`,
specialised at `ζ`, and `x` is an integer weight in fundamental weight coordinates.  The Weyl
module `Δ(x)` is determined by this property up to a unique isomorphism under `M(x)`.

See more: ganev-jordan-safronov p.20
Convention: any integer weight `x`, dominant or not, any Cartan datum, commutative ring `B` and unit `ζ`; the quotients `V` are taken in the universe of `M(x)`, which contains a copy of every quotient of `M(x)`; `B` acts on the `U`-modules through `U`. -/
structure IsWeylModule (x : I → ℤ) {Δ : Type w} [AddCommGroup Δ] [Module B Δ]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) Δ]
    [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) Δ]
    (π : VermaModule C B ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] Δ) : Prop where
  /-- The map from the Verma module is onto. -/
  surjective : Function.Surjective π
  /-- The Weyl module is finitely generated over the base ring. -/
  finite : Module.Finite B Δ
  /-- Every quotient of the Verma module that is finitely generated over the base ring factors
  through the Weyl module, in exactly one way. -/
  existsUnique_comp_eq : ∀ (V : Type (max u v)) [AddCommGroup V] [Module B V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]
    [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) V]
    (p : VermaModule C B ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] V),
    Function.Surjective p → Module.Finite B V →
      ∃! f : Δ →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] V, f ∘ₗ π = p

end RestrictedUq

end QuantumGroup
