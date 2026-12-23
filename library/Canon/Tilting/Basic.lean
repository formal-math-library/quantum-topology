/-
Weyl filtrations of modules over the restricted quantum group at a value of the parameter.
-/
import Canon.Tilting.WeylModule
import Canon.RootSystem.Alcove
import Canon.Hopf.Representation
import Canon.QuantumGroup.IntegralFormHopf
import Canon.Lemmas.Tilting.Filtration

/-!
# Weyl filtrations, dual Weyl filtrations and tilting modules

Let `U` be the restricted quantum group of the root lattice datum of a Cartan datum `C`, at a
unit `ζ` of a commutative ring `B`.  A `U`-module has a Weyl filtration when it has a finite
chain of submodules whose successive quotients are Weyl modules of dominant highest weights.
When `B` is an algebra over the rational numbers, `U` is a Hopf algebra, the dual of a Weyl
module is a `U`-module through the antipode, a dual Weyl filtration is a finite chain whose
successive quotients are duals of Weyl modules of dominant highest weights, and a tilting module
is a module that has a filtration of each of the two kinds.

## Main definitions

* `Tilting.HasWeylFiltration C B ζ V`: the `U`-module `V` has a Weyl filtration.
* `Tilting.HasDualWeylFiltration C B ζ V`: the `U`-module `V` has a dual Weyl filtration.
* `Tilting.DualWeylModule C B ζ x`: the dual of the Weyl module of highest weight `x`.
* `Tilting.IsTilting C B ζ V`: the `U`-module `V` is a tilting module.
-/

namespace Tilting

open QuantumGroup

variable {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)

/-- A module `V` over the restricted quantum group at `ζ` has a *Weyl filtration* when there is
a finite chain of submodules `0 = V_0 ≤ V_1 ≤ ⋯ ≤ V_n = V` in which every quotient
`V_j / V_(j - 1)` is isomorphic, as a module over the restricted quantum group, to the Weyl
module at `ζ` of some dominant highest weight.

See more: sawin-roots-of-unity p.14 -/
def HasWeylFiltration (V : Type*) [AddCommGroup V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V] : Prop :=
  ∃ (n : ℕ) (F : Fin (n + 1) → Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V),
    F 0 = ⊥ ∧ F (Fin.last n) = ⊤ ∧ (∀ j : Fin n, F j.castSucc ≤ F j.succ) ∧
      ∀ j : Fin n, ∃ x : {x : I → ℤ // C.IsDominant x},
        Nonempty ((F j.succ ⧸ (F j.castSucc).submoduleOf (F j.succ))
          ≃ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] WeylModule C B ζ x.1)

variable [Algebra ℚ B]

/-- The dual of the Weyl module of highest weight `x` at `ζ`: the `B`-linear functionals on the
Weyl module `W` of highest weight `x`, on which an element `u` of the restricted quantum group
sends a functional `φ` to `w ↦ φ (S u • w)`, where `S` is the antipode. -/
def DualWeylModule (x : I → ℤ) : Type _ :=
  Module.Dual B (WeylModule C B ζ x)

namespace DualWeylModule

variable (x : I → ℤ)

noncomputable instance instAddCommGroup : AddCommGroup (DualWeylModule C B ζ x) := by
  delta DualWeylModule; infer_instance

noncomputable instance instModuleBase : Module B (DualWeylModule C B ζ x) := by
  delta DualWeylModule; infer_instance

noncomputable instance instModule :
    Module (RestrictedUq (RootDatum.rootLattice C) B ζ) (DualWeylModule C B ζ x) :=
  Module.compHom (Module.Dual B (WeylModule C B ζ x))
    (Hopf.dualRep (WeylModule.action C B ζ x)).toRingHom

instance instIsScalarTower :
    IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) (DualWeylModule C B ζ x) :=
  ⟨fun b u (φ : Module.Dual B (WeylModule C B ζ x)) =>
    show (Hopf.dualRep (WeylModule.action C B ζ x) (b • u)) φ =
      b • (Hopf.dualRep (WeylModule.action C B ζ x) u) φ by
    rw [map_smul, LinearMap.smul_apply]⟩

end DualWeylModule

/-- A module `V` over the restricted quantum group at `ζ` has a *dual Weyl filtration* when
there is a finite chain of submodules `0 = V_0 ≤ V_1 ≤ ⋯ ≤ V_n = V` in which every quotient
`V_j / V_(j - 1)` is isomorphic, as a module over the restricted quantum group, to the dual of
the Weyl module at `ζ` of some dominant highest weight.  The dual of a Weyl module `W` consists
of the `B`-linear functionals on `W`, on which `u` sends `φ` to `w ↦ φ (S u • w)`, for the
antipode `S`.

See more: sawin-roots-of-unity p.15
Convention: the dual of a Weyl module is made a left module with the antipode `S`, not with its inverse; `B` is an algebra over the rational numbers, as the Hopf algebra structure of the restricted quantum group requires. -/
def HasDualWeylFiltration (V : Type*) [AddCommGroup V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V] : Prop :=
  ∃ (n : ℕ) (F : Fin (n + 1) → Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V),
    F 0 = ⊥ ∧ F (Fin.last n) = ⊤ ∧ (∀ j : Fin n, F j.castSucc ≤ F j.succ) ∧
      ∀ j : Fin n, ∃ x : {x : I → ℤ // C.IsDominant x},
        Nonempty ((F j.succ ⧸ (F j.castSucc).submoduleOf (F j.succ))
          ≃ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] DualWeylModule C B ζ x.1)

/-- A module over the restricted quantum group at `ζ` is a *tilting module* when it has both a
Weyl filtration and a dual Weyl filtration.

See more: sawin-roots-of-unity p.16 -/
def IsTilting (V : Type*) [AddCommGroup V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V] : Prop :=
  HasWeylFiltration C B ζ V ∧ HasDualWeylFiltration C B ζ V

end Tilting
