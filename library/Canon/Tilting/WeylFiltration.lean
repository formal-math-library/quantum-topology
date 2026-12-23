/-
Weyl filtrations of modules over the restricted quantum group, as chains of submodules.
-/
import Canon.Tilting.WeylModule
import Canon.RootSystem.Alcove

/-!
# Weyl filtrations as chains of submodules

Let `U` be the restricted quantum group of the root lattice datum of a Cartan datum `C` at a unit
`ζ` of a commutative ring `B`: Lusztig's divided-power form of the quantum group, over `B`.  A
Weyl filtration of a `U`-module `V` is a finite chain of `U`-submodules that starts at `0`, ends
at `V`, and whose successive quotients are Weyl modules of dominant highest weights.

## Main definitions

* `Tilting.IsWeylFiltration C B ζ F`: the chain `F 0, …, F n` of submodules of a `U`-module is a
  Weyl filtration of the module.
-/

namespace Tilting

open QuantumGroup

variable {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)

/-- A finite chain `F 0, F 1, …, F n` of submodules of a module `V` over the restricted quantum
group at `ζ` is a *Weyl filtration* of `V` when `F 0 = 0`, `F n = V`, each `F (j - 1)` lies in
`F j`, and each quotient `F j / F (j - 1)`, for `1 ≤ j ≤ n`, is isomorphic, as a module over the
restricted quantum group, to the Weyl module at `ζ` of some dominant highest weight, which may
depend on `j`.  The number `n ≥ 0` of steps is part of the chain.

See more: ganev-jordan-safronov p.20
Convention: the Lie algebra is given by its Cartan datum `C`; the ring `R` of the source is `B`, with the unit `ζ` as the value of the parameter, and Lusztig's divided-power form over `R` is the restricted quantum group of the root lattice datum at `ζ`; weights are in fundamental weight coordinates. -/
def IsWeylFiltration {V : Type*} [AddCommGroup V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V] {n : ℕ}
    (F : Fin (n + 1) → Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V) : Prop :=
  F 0 = ⊥ ∧ F (Fin.last n) = ⊤ ∧ (∀ j : Fin n, F j.castSucc ≤ F j.succ) ∧
    ∀ j : Fin n, ∃ x : I → ℤ, C.IsDominant x ∧
      Nonempty ((F j.succ ⧸ (F j.castSucc).submoduleOf (F j.succ))
        ≃ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] WeylModule C B ζ x)

end Tilting
