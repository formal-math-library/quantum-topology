/-
Good filtrations of modules over the restricted quantum group.
-/
import Canon.QuantumGroup.RestrictedDualWeyl
import Canon.RootSystem.Alcove
import Mathlib.Data.ENat.Basic

/-!
# Good filtrations

Let `U` be the restricted quantum group of the root lattice datum of a Cartan datum `C` at a unit
`ζ` of a commutative ring `B`: Lusztig's divided-power form of the quantum group, over `B`.  A
good filtration, or dual Weyl filtration, of a `U`-module `V` is an increasing chain of
`U`-submodules that starts at `0`, exhausts `V`, and whose successive quotients are dual Weyl
modules `∇(x)` of dominant highest weights `x`.  The chain has finitely many steps and ends at
`V`, or it has one step for every natural number and its union is `V`.

## Main definitions

* `Tilting.IsGoodFiltration C B ζ n F`: the chain `F 0 ≤ F 1 ≤ ⋯` of submodules of a `U`-module
  is a good filtration of the module with `n` steps, where `n` is a natural number or `⊤`.
-/

namespace Tilting

open QuantumGroup

variable {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)

/-- A chain `F 0, F 1, F 2, …` of submodules of a module `V` over the restricted quantum group
at `ζ` is a *good filtration* of `V` with `n` steps, also called a dual Weyl filtration, when
`F 0 = 0`, each `F i` lies in `F (i + 1)`, the union of the `F i` is `V`, and each quotient
`F (i + 1) / F i` with `i < n` is isomorphic, as a module over the restricted quantum group, to
the dual Weyl module `∇(x)` at `ζ` of some dominant weight `x`, which may depend on `i`.  The
number `n` of steps is a natural number or `⊤`.  For a natural number `n` the chain is
`F 0, …, F n` and `F n = V`; it is continued by `F i = V` for `i > n`.  For `n = ⊤` the chain
has a member for every natural number, and all its quotients are dual Weyl modules.

See more: ganev-jordan-safronov p.20
See more: ganev-jordan-safronov p.20
Convention: the Lie algebra is given by its Cartan datum `C`; the ring `R` is any commutative ring `B`, with a unit `ζ` as the parameter; Lusztig's form over `R` is the restricted quantum group of the root lattice datum at `ζ`; a chain indexed by `0, …, n` is continued by the whole module from `n` on. -/
def IsGoodFiltration {V : Type*} [AddCommGroup V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V] (n : ℕ∞)
    (F : ℕ → Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V) : Prop :=
  F 0 = ⊥ ∧ (∀ i, F i ≤ F (i + 1)) ∧ ⨆ i, F i = ⊤ ∧ (∀ i : ℕ, n ≤ i → F i = ⊤) ∧
    ∀ i : ℕ, (i : ℕ∞) < n → ∃ x : I → ℤ, C.IsDominant x ∧
      Nonempty ((F (i + 1) ⧸ (F i).submoduleOf (F (i + 1)))
        ≃ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] RestrictedUq.DualWeylModule C B ζ x)

end Tilting
