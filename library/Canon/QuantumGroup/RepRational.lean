/-
The category of representations of a connected reductive group over the rational form of its
quantum group.
-/
import Canon.QuantumGroup.ReductiveRationalForm
import Canon.QuantumGroup.WeightModule
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.RingTheory.Finiteness.Defs

/-!
# The category `Rep_K(G)`

Let `G` be a connected reductive group, given by its root datum with weight lattice `Λ`
(`QuantumGroup.ReductiveDatum`), let `K = k(t)` be the field of rational functions in one
variable over a field `k`, and let `U_K` be the Drinfeld–Jimbo rational form of the quantum group
of `G` (`QuantumGroup.ReductiveDatum.rationalForm`), with its generators `E_i`, `F_i` and `K_μ`,
`μ` a coweight.  A vector `v` of a module over `U_K` has weight `x`, an element of `Λ`, when
`K_μ v = t ^ ⟨x, μ⟩ v` for every coweight `μ`.

## Main definitions

* `QuantumGroup.ReductiveDatum.RepRational G k`: the category `Rep_K(G)` of the modules over
  `U_K` in which every vector lies in a finite-dimensional submodule and which are spanned by
  their vectors of weights in `Λ`, with all module homomorphisms.
* `QuantumGroup.ReductiveDatum.isRepRational G k`: the property of a module that defines it.
* `QuantumGroup.ReductiveDatum.rationalForm.weightSpace G k M x`: the space of the vectors of
  weight `x` in a module `M` over `U_K`.
-/

universe v

open CategoryTheory ModuleCat

noncomputable section

namespace QuantumGroup

namespace ReductiveDatum

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (k : Type*) [Field k]

/-- A module over the presented algebra `Uq` over `k(t)`, at the variable `t`, of the lattice
data of `G` is a module over the rational form `U_K` of the quantum group of `G`, which is that
algebra. -/
instance rationalForm.instModule {V : Type*} [AddCommGroup V]
    [h : Module (Uq (RatFunc k) (genericParameter k) G.latticeDatum) V] :
    Module (G.rationalForm k) V :=
  h

/-- The weight space of a weight `x` of `G` in a module `M` over the rational form `U_K` of the
quantum group of `G`: the subspace, over `K = k(t)`, of the vectors `v` with
`K_μ v = t ^ ⟨x, μ⟩ v` for every coweight `μ`, where `⟨x, μ⟩ = μ x`.  It is the weight space of
`M`, a module over the presented algebra `Uq` that `U_K` is, at the weight `μ ↦ μ x`. -/
def rationalForm.weightSpace (M : ModuleCat.{v} (G.rationalForm k)) (x : Λ) :
    Submodule (RatFunc k) M :=
  letI : Module (Uq (RatFunc k) (genericParameter k) G.latticeDatum) M := M.isModule
  haveI : IsScalarTower (RatFunc k) (Uq (RatFunc k) (genericParameter k) G.latticeDatum) M :=
    isScalarTower_of_algebra_moduleCat M
  QuantumGroup.weightSpace (genericParameter k) G.latticeDatum M (AddMonoidHom.eval x)

/-- The modules over the rational form `U_K` of the quantum group of `G` that belong to
`Rep_K(G)`: a module `M` has the property when

* it is locally finite-dimensional: every vector of `M` lies in a submodule of `M` that is
  finite-dimensional over `K = k(t)`;
* its weights belong to the weight lattice of `G`: `M` is the sum of its weight spaces at the
  elements `x` of `Λ`, that is, `M` is spanned by vectors `v` with `K_μ v = t ^ ⟨x, μ⟩ v` for
  every coweight `μ`, for some `x` in `Λ`. -/
def isRepRational : ObjectProperty (ModuleCat.{v} (G.rationalForm k)) := fun M =>
  (∀ m : M, ∃ N : Submodule (G.rationalForm k) M,
      m ∈ N ∧ Module.Finite (RatFunc k) (N.restrictScalars (RatFunc k))) ∧
    ⨆ x : Λ, rationalForm.weightSpace G k M x = ⊤

/-- The category `Rep_K(G)` of a connected reductive group `G`, given by its root datum with
weight lattice `Λ`, over the field `K = k(t)` of rational functions in one variable `t`.  Its
objects are the modules `M` over the Drinfeld–Jimbo rational form `U_K` of the quantum group of
`G`, on types of a given universe, such that

* `M` is locally finite-dimensional: every vector of `M` lies in a submodule of `M` that is
  finite-dimensional over `K`;
* the weights of `M` for the torus part of `U_K`, spanned by the elements `K_μ`, lie in `Λ`:
  `M` is the sum of its weight spaces at the elements `x` of `Λ`, where a vector `v` has weight
  `x` when `K_μ v = t ^ ⟨x, μ⟩ v` for every coweight `μ`, an additive map `Λ → ℤ`, and
  `⟨x, μ⟩ = μ x`.

Its morphisms are all the homomorphisms of modules over `U_K`: it is a full subcategory of the
category of modules over `U_K`.

See more: ganev-jordan-safronov p.7
See more: ganev-jordan-safronov p.6
See more: ganev-jordan-safronov p.7
Convention: the source's sentence defines five categories at once, one for each of five algebras; this is the first, `Rep_K(G)`, over any field `k` where the source has the complex numbers; the weights belong to the weight lattice when the module is the sum of its weight spaces at the weights in `Λ`. -/
abbrev RepRational : Type _ :=
  (isRepRational.{v} G k).FullSubcategory

end ReductiveDatum

end QuantumGroup

end
