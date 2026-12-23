import Mathlib.Algebra.Algebra.Tower
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Localization.Away.Basic

universe u v w x

namespace Module

variable (R : Type u) (R' : Type v) (A : Type w) [CommRing R] [CommRing R'] [Algebra R R']
  [Ring A] [Algebra R A]

/-- An `R' ⊗_R A`-module `V` (an `R'`-module with a commuting `A`-action, both compatible with
`R`) *can be written in `R`* (is *defined over `R`*) if `V ≅ R' ⊗_R U` for some `A`-module `U`:
there is an `R'`-linear bijection `e : R' ⊗_R U ≃ V` with `e (r ⊗ a u) = a · e (r ⊗ u)`, i.e. an
isomorphism of `R' ⊗_R A`-modules. For `A = RG` and `V` free over `R'` this says that `V` has an
`R'`-basis in which every `g ∈ G` acts by a matrix with entries in `R`.
See more: webb-finite-group-rep-theory, §9.1, unnumbered.
Catalogue: rt-def-module-can-written-subring. -/
def IsDefinedOver (V : Type x) [AddCommGroup V] [Module R V] [Module R' V] [Module A V]
    [IsScalarTower R R' V] [IsScalarTower R A V] [SMulCommClass R' A V] : Prop :=
  ∃ (U : Type x) (_ : AddCommGroup U) (_ : Module R U) (_ : Module A U)
    (_ : IsScalarTower R A U) (e : TensorProduct R R' U ≃ₗ[R'] V),
    ∀ (a : A) (x : TensorProduct R R' U),
      e (LinearMap.lTensor R' (Algebra.lsmul R R U a) x) = a • e x

end Module

namespace Algebra

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

/-- A commutative `R`-algebra `S` is a *quasifinite domain* over `R` if there is a domain `R'`
containing `R` (the structure map `R → R'` is injective) and finite as an `R`-module, and a
nonzero `f ∈ R'` with `S ≅ R'[1/f]` as `R`-algebras (`S` is a finite localization of `R'`).
Such an `S` is a domain and contains `R` and `R'`. Example: `ℤ[1/N]` over `ℤ` (`N ≠ 0`).
See more: bezrukavnikov-mirkovic-noncommutative-springer, §5.1.4, unnumbered.
Catalogue: rt-def-quasifinite-domain-commutative-ring. -/
def IsQuasifiniteDomain : Prop :=
  ∃ (R' : Type v) (_ : CommRing R') (_ : IsDomain R') (_ : Algebra R R') (_ : Algebra R' S)
    (_ : IsScalarTower R R' S), Function.Injective (algebraMap R R') ∧ Module.Finite R R' ∧
      ∃ f : R', f ≠ 0 ∧ IsLocalization.Away f S

end Algebra
