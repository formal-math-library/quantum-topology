/-
Squared norms of simple objects and the categorical dimension of a multifusion category.
-/
import Canon.TensorCat.Component
import Canon.TensorCat.Pivotal
import Canon.TensorCat.Simples
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Trace

/-!
# The categorical dimension of a multifusion category

In a multifusion category `C` over an algebraically closed field `k` the unit object is a
direct sum of simple objects `𝟙ᵢ`, which need not be one object only, and every simple object
`X` lies in one component `𝟙ᵢ ⊗ C ⊗ 𝟙ⱼ`.  For an isomorphism `ψ : X ≅ Xᘁᘁ` the quantum trace
of `ψ` is a scalar multiple of the identity of `𝟙ᵢ`, the quantum trace of the dual of `ψ⁻¹` is
a scalar multiple of the identity of `𝟙ⱼ`, and the product of the two scalars is the same for
all `ψ`.

* `TensorCat.multifusionSquaredNorm k X`: the squared norm `|X|²`, that product of scalars.
* `TensorCat.categoricalDim k C p q`: the sum of the squared norms over the isomorphism
  classes of the simple objects of the component subcategory cut out by two endomorphisms
  `p`, `q` of the unit object.  With `p` and `q` left out, all classes are taken and this is
  the categorical dimension `dim C`; for the idempotents of two simple summands `𝟙ᵢ`, `𝟙ⱼ`
  of the unit object it is `dim Cᵢⱼ`.

No decomposition of the unit object is chosen.  The endomorphisms of the unit object are the
sum of the lines `End 𝟙ᵢ = k • id`, and composition with a scalar multiple `a • id` of the
identity of `𝟙ᵢ`, seen as an endomorphism of the unit object, is the multiplication by `a` on
the line `End 𝟙ᵢ` and zero on the other lines: the scalar `a` is the trace of this linear
map.  This is how the two quantum traces are read as scalars.

The duals are Mathlib's right duals `Xᘁ`, the duals `X*` of Etingof, Gelaki, Nikshych and
Ostrik: the evaluation is `Xᘁ ⊗ X ⟶ 𝟙` and the coevaluation is `𝟙 ⟶ X ⊗ Xᘁ`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]

/-- The product of the two scalars of an isomorphism `ψ : X ≅ Xᘁᘁ`: the scalar of the quantum
trace of `ψ`, the loop `𝟙 ⟶ X ⊗ Xᘁ ⟶ Xᘁᘁ ⊗ Xᘁ ⟶ 𝟙`, times the scalar of the quantum trace of
the dual `Xᘁ ⟶ Xᘁᘁᘁ` of `ψ⁻¹`.  Both loops are endomorphisms of the unit object; the scalar
of an endomorphism `f` of the unit object is the trace of the linear map `g ↦ g ≫ f` of the
space of endomorphisms of the unit object, which is `0` by Mathlib's convention when this
space has no finite basis. -/
noncomputable def multifusionSquaredNormOf {X : C} (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) : k :=
  LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C) (Linear.rightComp k (𝟙_ C) (quantumTraceB ψ.hom)) *
    LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C) (Linear.rightComp k (𝟙_ C) (quantumTraceB (ψ.invᘁ)))

open Classical in
/-- The squared norm `|X|²` of a simple object `X` of a multifusion category: the product
`Tr(ψ) · Tr((ψ⁻¹)*)` of the quantum trace of an isomorphism `ψ : X ≅ Xᘁᘁ` and of the quantum
trace of the dual of its inverse, each read as a scalar, which is the same for all `ψ`.

See more: standard textbooks
See more: egno-tensor-categories p.196
Convention: the value is `0` if `X` is not isomorphic to its double dual, the product depends on the isomorphism, or `End(𝟙)` has no finite basis; a multifusion category over an algebraically closed field excludes this for simple `X`. A trace `a • id` in `End(𝟙ᵢ)` is read as `a`, the trace of composing with it.
-/
noncomputable def multifusionSquaredNorm (X : C) : k :=
  if h : ∃ c : k,
      Set.range (fun ψ : X ≅ ((Xᘁ : C)ᘁ : C) => multifusionSquaredNormOf k ψ) = {c} then
    h.choose
  else 0

variable (C) in
/-- The categorical dimension of a multifusion category `C`, and of its component
subcategories: the sum of the squared norms `|X|²` of the simple objects `X`, one in each
isomorphism class, of the component subcategory `TensorCat.componentSubcategory p q` cut out
by two endomorphisms `p`, `q` of the unit object.  With `p` and `q` left out they are the
identity, every object lies in the component, and the sum over all the classes of simple
objects is `dim C`.  For the idempotents `pᵢ`, `pⱼ` of two simple summands `𝟙ᵢ`, `𝟙ⱼ` of the
unit object the component is `Cᵢⱼ = 𝟙ᵢ ⊗ C ⊗ 𝟙ⱼ` and the sum is `dim Cᵢⱼ`.

See more: egno-tensor-categories p.196
See more: egno-tensor-categories p.196
Convention: the value is `0` if infinitely many classes of the component have a squared norm that is not `0`, which a multifusion category excludes. `p`, `q` default to the identity of the unit object, giving `dim C`; `categoricalDim k C pᵢ pⱼ` is `dim Cᵢⱼ`. -/
noncomputable def categoricalDim (p q : 𝟙_ C ⟶ 𝟙_ C := 𝟙 (𝟙_ C)) : k :=
  ∑ᶠ a ∈ {a : SimpleClass C | componentSubcategory p q a.out}, multifusionSquaredNorm k a.out

end TensorCat
