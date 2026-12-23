/-
Tilting modules over the restricted quantum group, by their two filtrations.
-/
import Canon.Tilting.WeylFiltration
import Canon.Lemmas.QuantumGroup.RestrictedAntipodeHom

/-!
# Tilting modules

Let `U` be the restricted quantum group of the root lattice datum of a Cartan datum `C` at a unit
`ζ` of a commutative ring `B`: Lusztig's divided-power form of the quantum group, over `B`.  A
`U`-module is a tilting module when it has a Weyl filtration and a dual Weyl filtration: two
finite chains of submodules from `0` to the module, the first with Weyl modules of dominant
highest weights as successive quotients and the second with the duals of such Weyl modules.  The
dual of a module consists of its `B`-linear maps to `B`, and `U` acts on it through the antipode.

## Main definitions

* `Tilting.IsTiltingModule C B ζ V`: the `U`-module `V` is a tilting module.
* `Tilting.IsTiltingModule.DualWeyl C B ζ x`: the dual of the Weyl module of highest weight `x`.
-/

namespace Tilting

open QuantumGroup

variable {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The dual `(W^x)^*` of the Weyl module `W^x` of highest weight `x` at `ζ`: the `B`-linear
maps from `W^x` to `B`, on which an element `u` of the restricted quantum group sends a map `φ`
to the map `w ↦ φ (S u • w)`, where `S` is the antipode of the restricted quantum group. -/
def IsTiltingModule.DualWeyl (x : I → ℤ) : Type _ :=
  Module.Dual B (WeylModule C B ζ x)

namespace IsTiltingModule.DualWeyl

variable (x : I → ℤ)

noncomputable instance instAddCommGroup : AddCommGroup (DualWeyl C B ζ x) := by
  delta DualWeyl; infer_instance

noncomputable instance instModuleBase : Module B (DualWeyl C B ζ x) := by
  delta DualWeyl; infer_instance

noncomputable instance instFunLike : FunLike (DualWeyl C B ζ x) (WeylModule C B ζ x) B := by
  delta DualWeyl; infer_instance

noncomputable instance instModule :
    Module (RestrictedUq (RootDatum.rootLattice C) B ζ) (DualWeyl C B ζ x) :=
  Module.compHom (Module.Dual B (WeylModule C B ζ x))
    (RestrictedUq.contragredient (WeylModule.action C B ζ x)).toRingHom

end IsTiltingModule.DualWeyl

/-- A module `V` over the restricted quantum group at `ζ` is a *tilting module* when it has a
Weyl filtration and a dual Weyl filtration.  The first is a chain of submodules
`0 = V_0 ≤ V_1 ≤ ⋯ ≤ V_n = V`, for some natural number `n`, in which every quotient
`V_i / V_(i - 1)` is isomorphic to the Weyl module of some dominant highest weight; the second is
a chain of the same kind, possibly of another length, in which every quotient is isomorphic to
the dual of such a Weyl module, the module of its `B`-linear maps to `B` on which `u` sends `φ`
to `w ↦ φ (S u • w)` for the antipode `S`.  The weights may vary along the chains.

See more: sawin-roots-of-unity p.16
See more: sawin-roots-of-unity p.14
See more: sawin-roots-of-unity p.15
See more: sawin-roots-of-unity p.16
Convention: the quantum group is Lusztig's divided-power form over any commutative ring `B` at a unit `ζ`: the generic one for the rational functions in `q`, the restricted integral form for the Laurent polynomials, a restricted specialisation for a cyclotomic field; the source's completed versions `U†`, which contain all functions on the weight lattice, are not covered; the dual is a left module by `S`, not `S⁻¹`. -/
def IsTiltingModule (V : Type*) [AddCommGroup V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V] : Prop :=
  (∃ (n : ℕ) (F : Fin (n + 1) → Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V),
      IsWeylFiltration C B ζ F) ∧
    ∃ (m : ℕ) (G : Fin (m + 1) → Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V),
      G 0 = ⊥ ∧ G (Fin.last m) = ⊤ ∧ (∀ j : Fin m, G j.castSucc ≤ G j.succ) ∧
        ∀ j : Fin m, ∃ x : I → ℤ, C.IsDominant x ∧
          Nonempty ((G j.succ ⧸ (G j.castSucc).submoduleOf (G j.succ))
            ≃ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] IsTiltingModule.DualWeyl C B ζ x)

end Tilting
