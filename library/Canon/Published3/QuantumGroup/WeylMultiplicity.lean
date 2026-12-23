/-
The multiplicity of a Weyl module in a Weyl filtration.
-/
import Canon.Tilting.WeylFiltration

/-!
# Multiplicities in Weyl filtrations

A Weyl filtration of a module over the restricted quantum group is a finite chain of submodules
whose successive quotients are Weyl modules. How often a given Weyl module occurs among them does
not depend on the filtration.

* `Published3.QuantumGroup.weylMultiplicity F x`: the number of quotients of the chain `F` which are
  isomorphic to the Weyl module of highest weight `x`.
-/

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

/-- The **multiplicity** `(V : Δ(x))` of the Weyl module `Δ(x)` of highest weight `x` in a module
`V` over the restricted quantum group at a unit `ζ`, read off from a Weyl filtration
`0 = F 0 ≤ F 1 ≤ ⋯ ≤ F n = V`: the number of the steps `j` for which the quotient of `F j` by
`F (j - 1)` is isomorphic to `Δ(x)`.

See more: standard notion (Andersen, Stroppel and Tubbenhauer, Cellular structures using U_q-tilting modules,
arXiv:1503.00224, Section 2B, Corollary 2.3; Andersen, Tensor products of quantized tilting modules;
Fiebig, Quantum tilting modules over local rings, arXiv:2207.14516; Riche, Lectures on modular
representation theory of reductive algebraic groups)
Convention: the filtration is an argument; for a Cartan datum of finite type and a finite-dimensional module of type one over a field all Weyl filtrations give the same number. -/
def weylMultiplicity {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ} {V : Type*}
    [AddCommGroup V] [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V] {n : ℕ}
    (F : Fin (n + 1) → Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V) (x : I → ℤ) : ℕ :=
  {j : Fin n | Nonempty ((F j.succ ⧸ (F j.castSucc).submoduleOf (F j.succ))
    ≃ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] Tilting.WeylModule C B ζ x)}.ncard

end Published3.QuantumGroup

end
