import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.Lattice
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Order.JordanHolder
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs

open IsLocalRing

namespace CompositionSeries

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The `i`-th factor `sᵢ₊₁/sᵢ` of a composition series `s₀ ⋖ s₁ ⋖ ⋯ ⋖ s_r` of `R`-submodules of
`M` (the quotient of `sᵢ₊₁` by `sᵢ`, viewed inside `sᵢ₊₁`), as an object of `ModuleCat R`; it is a
simple `R`-module. For a series from `0` to `M` these are the Jordan–Hölder factors of `M`.
Original citation: Serre, Linear Representations of Finite Groups.
See more: Serre, On the mod p reduction of orthogonal representations, arXiv:1708.00046, §2.2; Etingof
et al., Introduction to representation theory, arXiv:0901.0827, Theorem 2.18; Ginzburg, Lectures on
Noncommutative Geometry, arXiv:math/0506603.
Catalogue: nt-def-reduction-mod-p-of-lattice-semisimplification. -/
def factor (s : CompositionSeries (Submodule R M)) (i : Fin s.length) : ModuleCat R :=
  ModuleCat.of R (↥(s i.succ) ⧸ (s i.castSucc).comap (s i.succ).subtype)

end CompositionSeries

namespace Representation

variable {E G V : Type*} [Field E] [Monoid G] [AddCommGroup V] [Module E V]
  {O : Type*} [CommRing O] [IsLocalRing O] [Algebra O E] [Module O V] [IsScalarTower O E V]

/-- The reduction modulo `𝔪` of a `G`-stable `O`-lattice `L` in the representation `ρ` of `G` on
the `E`-vector space `V`: the representation of `G` over the residue field `F = O/𝔪` on
`L ⊗_O F = L/𝔪L`, in which `g` acts by the map induced by the restriction of `ρ g` to `L`.
`L` is a lattice in Mathlib's sense (`Submodule.IsLattice`: finitely generated over `O`, spanning
`V` over `E`) and stable under `G` (`hL`).
Original citation: Serre, Linear Representations of Finite Groups.
See more: Serre, On the mod p reduction of orthogonal representations, arXiv:1708.00046, §2.2; Etingof
et al., Introduction to representation theory, arXiv:0901.0827, Theorem 2.18; Ginzburg, Lectures on
Noncommutative Geometry, arXiv:math/0506603.
Catalogue: nt-def-reduction-mod-p-of-lattice-semisimplification. -/
noncomputable def latticeReduction (ρ : Representation E G V) (L : Submodule O V) [L.IsLattice E]
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) :
    Representation (O ⧸ maximalIdeal O) G (L ⧸ (maximalIdeal O • ⊤ : Submodule O L)) where
  toFun g := (((ρ g).restrictScalars O).restrict (hL g)).reduceModIdeal (maximalIdeal O)
  map_one' := LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun y => by
    simp only [LinearMap.reduceModIdeal_apply, Module.End.one_apply]
    exact congrArg (Submodule.Quotient.mk (p := _))
      (Subtype.ext (show ρ 1 (y : V) = y by rw [map_one]; rfl))
  map_mul' g h := LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun y => by
    simp only [LinearMap.reduceModIdeal_apply, Module.End.mul_apply]
    exact congrArg (Submodule.Quotient.mk (p := _))
      (Subtype.ext (show ρ (g * h) (y : V) = ρ g (ρ h y) by rw [map_mul]; rfl))

/-- The semisimplification of the reduction `L ⊗_O F` of a `G`-stable `O`-lattice `L` in `ρ`:
for a composition series `0 = L₀ ⋖ L₁ ⋖ ⋯ ⋖ L_r = L/𝔪L` of the `F[G]`-module
`latticeReduction ρ L hL` (the argument `s`, with its two end conditions), the `F[G]`-module
`⊕ᵢ Lᵢ₊₁/Lᵢ` (a finite product) of its Jordan–Hölder factors `CompositionSeries.factor`. It is
semisimple, and up to isomorphism it depends neither on `s` (Jordan–Hölder) nor on `L`
(Brauer–Nesbitt, for `O` a discrete valuation ring with fraction field `E`); the multiplicity of
a simple `F[G]`-module `σ` in it is the Jordan–Hölder multiplicity of `σ` in `L/𝔪L`.
Original citation: Serre, Linear Representations of Finite Groups.
See more: Serre, On the mod p reduction of orthogonal representations, arXiv:1708.00046, §2.2; Etingof
et al., Introduction to representation theory, arXiv:0901.0827, Theorem 2.18; Ginzburg, Lectures on
Noncommutative Geometry, arXiv:math/0506603.
Catalogue: nt-def-reduction-mod-p-of-lattice-semisimplification. -/
abbrev semisimplifiedReduction (ρ : Representation E G V) (L : Submodule O V) [L.IsLattice E]
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (s : {s : CompositionSeries (Submodule (MonoidAlgebra (O ⧸ maximalIdeal O) G)
      (ρ.latticeReduction L hL).asModule) // s.head = ⊥ ∧ s.last = ⊤}) : Type _ :=
  Π i : Fin s.1.length, s.1.factor i

end Representation
