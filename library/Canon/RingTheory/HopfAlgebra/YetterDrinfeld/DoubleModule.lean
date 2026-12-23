import Canon.GroupCohomology.Cocycle3OnProd
import Canon.RingTheory.HopfAlgebra.YetterDrinfeld.Double
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Modules over the twisted quantum double of a finite group

* `TwistedQuantumDouble.RepObj ω hω`: a finite-dimensional module over `D^ω G`. The category that
  these modules form is constructed in `Canon.RingTheory.HopfAlgebra.YetterDrinfeld.DoubleRep`.
-/

universe u v

open groupCohomology

noncomputable section

namespace TwistedQuantumDouble

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]

/-- An object of the category of representations of `D^ω G`: a finite-dimensional vector space
with a linear action of `D^ω G` that respects the product and the unit.

Convention: `ω` is normalised (the paper's setting); a module is given by its linear action `ρ` with `ρ (x y) = ρ x ∘ ρ y` and `ρ 1 = id` for the product and unit of `TwistedQuantumDouble` (Rowell–Wang's formulas).

See more: mignard-schauenburg-modular-categories-are p.3
See more: rowell-wang-math-tqc p.35 -/
structure RepObj {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]
    (ω : G × G × G → kˣ) (hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)) where
  /-- The underlying vector space. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]
  [finite : Module.Finite k carrier]
  /-- The action. -/
  ρ : TwistedQuantumDouble k G ω →ₗ[k] Module.End k carrier
  /-- The action respects the product. -/
  map_mul : ∀ x y, ρ (mul ω x y) = ρ x * ρ y
  /-- The unit acts as the identity. -/
  map_unit : ρ (unit ω) = 1

namespace RepObj

variable {ω : G × G × G → kˣ} {hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)}

instance instAddCommGroupCarrier (X : RepObj ω hω) : AddCommGroup X.carrier := X.addCommGroup

instance instModuleCarrier (X : RepObj ω hω) : Module k X.carrier := X.module

instance instFiniteCarrier (X : RepObj ω hω) : Module.Finite k X.carrier := X.finite

instance instCoeSort : CoeSort (RepObj ω hω) (Type u) := ⟨carrier⟩

end RepObj

end TwistedQuantumDouble
