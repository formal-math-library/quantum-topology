/-
The category of weight modules of the restricted unrolled quantum group of `sl(2)`, with its
tensor product and its duals.
-/
import Canon.QuantumGroup.UnrolledTensor

/-!
# The category `𝒞` of weight modules of the unrolled quantum group of `sl(2)`

Let `r` be a positive integer and `q = exp (π i / r)`.  The weight modules of the unrolled quantum
group `U_q^H sl(2)` on which `E ^ r` and `F ^ r` act as zero, that is, the weight modules of the
restricted unrolled quantum group, are the objects of a `ℂ`-linear tensor category with duals.
This file names that category with all of its structure in one place.

## Main definitions

* `QuantumGroup.UnrolledSl2.WeightModuleCat r`: the category `𝒞`, a preadditive, `ℂ`-linear,
  monoidal category with right duals, as the tuple of its type of objects and its structures.
* `QuantumGroup.UnrolledSl2.WeightModuleCat.Obj r`: the type of its objects, which carries the
  structures as instances.
* `QuantumGroup.UnrolledSl2.WeightModuleCat.forget`: the functor to the category of all
  finite-dimensional representations of the algebra: the representation under an object, and
  the linear map under a morphism.
-/

open CategoryTheory MonoidalCategory

namespace QuantumGroup

namespace UnrolledSl2

noncomputable section

/-- The category `𝒞` of weight modules of the restricted unrolled quantum group of `sl(2)` at
`q = exp (π i / r)`, a `ℂ`-linear tensor category with duals: the type of its objects together
with its morphisms and their composition, the sums and complex multiples of its morphisms, its
tensor structure and its right duals.

* The algebra is `U_q^H sl(2)`, `UnrolledSl2 ℂ (rootQ r)`, with generators `E`, `F`, `K`, `K⁻¹`,
  `H` and its Hopf algebra structure; the restricted algebra is its quotient by `E ^ r` and
  `F ^ r`.
* An object is a weight module (`isWeightModule r`): a finite-dimensional module on which
  `E ^ r` and `F ^ r` act as zero, which is the sum of the eigenspaces of `H`, and on which `K`
  acts as `q ^ H`, that is, by `exp (π i μ / r)` on the vectors of `H`-eigenvalue `μ`.
* A morphism is a linear map commuting with the action; morphisms are added and multiplied by
  complex numbers as linear maps.
* The tensor product of `V` and `W` is `V ⊗ W` over `ℂ`, on which the algebra acts through the
  coproduct; the unit object is `ℂ`, on which it acts through the counit.
* The dual of `V` is the dual space `V*` with `(x • f) v = f (S x • v)` for the antipode `S`,
  and the duality morphisms are `b_V : ℂ → V ⊗ V*`, `1 ↦ ∑ vᵢ ⊗ vᵢ*` for a basis `vᵢ` of `V`
  with dual basis `vᵢ*`, and `d_V : V* ⊗ V → ℂ`, `f ⊗ w ↦ f w`.

See more: costantino-geer-patureau-surgery-non-semisimple p.44
Convention: a module over the restricted algebra is taken in the form of a module over `U_q^H sl(2)` on which `E ^ r` and `F ^ r` act as zero. The source takes `r ≥ 2`; `r = 1` is admitted, where `q = -1` and `E`, `F` act as zero on every object. -/
@[reducible] def WeightModuleCat (r : ℕ) [NeZero r] :
    (C : Type 1) × (_ : Category.{0} C) × (_ : Preadditive C) × (_ : Linear ℂ C) ×
      (_ : MonoidalCategory C) × RightRigidCategory C :=
  ⟨WeightModuleB r, inferInstance, inferInstance, inferInstance, inferInstance,
    WeightModuleB.instRightRigidCategory⟩

namespace WeightModuleCat

/-- The type of the objects of the category `𝒞` of weight modules. -/
def Obj (r : ℕ) [NeZero r] : Type 1 :=
  (WeightModuleCat r).1

variable {r : ℕ} [NeZero r]

instance instCategory : Category.{0} (Obj r) :=
  (WeightModuleCat r).2.1

instance instPreadditive : Preadditive (Obj r) :=
  (WeightModuleCat r).2.2.1

instance instLinear : Linear ℂ (Obj r) :=
  (WeightModuleCat r).2.2.2.1

instance instMonoidalCategory : MonoidalCategory (Obj r) :=
  (WeightModuleCat r).2.2.2.2.1

instance instRightRigidCategory : RightRigidCategory (Obj r) :=
  (WeightModuleCat r).2.2.2.2.2

variable (r) in
/-- The forgetful functor from the category of weight modules to the category of all
finite-dimensional representations of the unrolled quantum group: an object goes to its
representation and a morphism to its linear map. -/
def forget : Obj r ⥤ Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r)) :=
  ObjectProperty.ι (isWeightModule r)

end WeightModuleCat

end

end UnrolledSl2

end QuantumGroup
