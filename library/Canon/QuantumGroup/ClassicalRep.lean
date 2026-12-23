/-
The category of representations of a connected reductive group, as modules over the enveloping
algebra of its Lie algebra.
-/
import Canon.QuantumGroup.QuantumFrobenius
import Canon.Lemmas.QuantumGroup.QuantumFrobenius
import Canon.Lemmas.Hopf.Representation
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The category `Rep(G)` by the enveloping algebra

Let `G` be a connected reductive group, given by its root datum with weight lattice `Λ`, and let
`U(𝔤)` be the enveloping algebra of its Lie algebra over a field `k` of characteristic zero.  A
vector of a `U(𝔤)`-module has weight `x ∈ Λ` when every element `h_μ` of the Cartan subalgebra,
`μ` a coweight, multiplies it by the integer `⟨x, μ⟩ = μ x`.  The category `Rep(G)` consists of
the modules that are locally finite-dimensional and spanned by such weight vectors, with all
the equivariant linear maps.

## Main definitions

* `QuantumGroup.ClassicalRep G k`: the objects of `Rep(G)`.
* `QuantumGroup.ClassicalRep.weightSpace`: the weight spaces.
* `QuantumGroup.ClassicalRep.category`: the category `Rep(G)`.
-/

universe u

open CategoryTheory

noncomputable section

namespace QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]

namespace ReductiveDatum.envelopingAlgebra

variable (G : ReductiveDatum I Λ) (k : Type*) [Field k] [CharZero k]

/-- The weight space of a weight `x` for a representation `ρ` of the enveloping algebra of the
Lie algebra of `G`: the vectors that every `h_μ` multiplies by `μ x`. -/
def weightSpace {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : G.envelopingAlgebra k →ₐ[k] Module.End k V) (x : Λ) : Submodule k V :=
  ⨅ μ : Λ →+ ℤ, Module.End.eigenspace (ρ (ι G k (lieAlgebra.h G k μ))) (μ x : k)

variable {G k} in
/-- A vector has weight `x` when each `h_μ` multiplies it by `μ x`. -/
theorem mem_weightSpace {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : G.envelopingAlgebra k →ₐ[k] Module.End k V} {x : Λ} {v : V} :
    v ∈ weightSpace G k ρ x ↔
      ∀ μ : Λ →+ ℤ, ρ (ι G k (lieAlgebra.h G k μ)) v = (μ x : k) • v := by
  simp [weightSpace, Submodule.mem_iInf]

end ReductiveDatum.envelopingAlgebra

open ReductiveDatum ReductiveDatum.envelopingAlgebra

/-- An object of the category `Rep(G)` of the connected reductive group with root datum `G`, over
a field `k` of characteristic zero: a module `V` over the enveloping algebra `U(𝔤)` of the Lie
algebra of `G`, given by the action `ρ`, which is

* locally finite-dimensional: every vector lies in a finite-dimensional submodule;
* the sum of its weight spaces at the elements `x` of the weight lattice `Λ`, a vector of weight
  `x` being one that each `h_μ` of the Cartan subalgebra multiplies by `⟨x, μ⟩ = μ x`.

See more: ganev-jordan-safronov p.7
Convention: this is the fifth of the five categories of the cited passage, over any field of characteristic zero where the source has the complex numbers; weights lie in the weight lattice when the module is the sum of its weight spaces at the elements of `Λ`; the module lies in the universe of `k`. -/
structure ClassicalRep (G : ReductiveDatum I Λ) (k : Type u) [Field k] [CharZero k] where
  /-- The underlying vector space. -/
  V : Type u
  [addCommGroup : AddCommGroup V]
  [module : Module k V]
  /-- The action of the enveloping algebra. -/
  ρ : G.envelopingAlgebra k →ₐ[k] Module.End k V
  /-- Every vector lies in a finite-dimensional subspace that is stable under `U(𝔤)`. -/
  locallyFinite : ∀ v : V, ∃ N : Submodule k V,
    v ∈ N ∧ Module.Finite k N ∧ ∀ a, ∀ w ∈ N, ρ a w ∈ N
  /-- The weight spaces span the module. -/
  iSup_weightSpace : ⨆ x : Λ, weightSpace G k ρ x = ⊤

namespace ClassicalRep

variable {G : ReductiveDatum I Λ} {k : Type u} [Field k] [CharZero k]

instance instAddCommGroup (V : ClassicalRep G k) : AddCommGroup V.V :=
  V.addCommGroup

instance instModule (V : ClassicalRep G k) : Module k V.V :=
  V.module

/-- The weight space of weight `x` of an object of `Rep(G)`. -/
abbrev weight (V : ClassicalRep G k) (x : Λ) : Submodule k V.V :=
  weightSpace G k V.ρ x

/-- The category `Rep(G)` of the connected reductive group with root datum `G`: the morphisms
are all the linear maps that commute with the action of `U(𝔤)`, composed as maps.

See more: ganev-jordan-safronov p.7
Convention: the category on the objects `QuantumGroup.ClassicalRep`; morphisms of modules are all the equivariant linear maps. -/
instance category : Category.{u} (ClassicalRep G k) where
  Hom V W := {f : V.V →ₗ[k] W.V // Hopf.IsRepHom V.ρ W.ρ f}
  id V := ⟨LinearMap.id, Hopf.IsRepHom.id V.ρ⟩
  comp f g := ⟨g.1 ∘ₗ f.1, g.2.comp f.2⟩

/-- Two morphisms with the same linear map are equal. -/
theorem hom_ext {V W : ClassicalRep G k} {f g : V ⟶ W} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

/-- The linear map under a composite is the composite of the linear maps. -/
theorem comp_val {V W Z : ClassicalRep G k} (f : V ⟶ W) (g : W ⟶ Z) :
    (f ≫ g).1 = g.1 ∘ₗ f.1 :=
  rfl

/-- The linear map under the identity morphism is the identity. -/
theorem id_val (V : ClassicalRep G k) : (𝟙 V : V ⟶ V).1 = LinearMap.id :=
  rfl

/-- A morphism carries weight vectors to vectors of the same weight. -/
theorem hom_mem_weight {V W : ClassicalRep G k} (f : V ⟶ W) {x : Λ} {v : V.V}
    (hv : v ∈ V.weight x) : f.1 v ∈ W.weight x :=
  mem_weightSpace.2 fun μ => by
    rw [← f.2.apply, mem_weightSpace.1 hv μ, map_smul]

end ClassicalRep

end QuantumGroup

end
