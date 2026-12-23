/-
The semisimplified category of tilting modules: tilting modules modulo negligible morphisms.
-/
import Canon.TensorCat.NegligibleIdeal
import Canon.TensorCat.QuotientMonoidal
import Canon.Tilting.RibbonStructure

/-!
# The semisimplified category of tilting modules

Let `U` be the restricted quantum group of the root lattice datum of a Cartan datum `C` of
finite type, at a unit `ζ` of a field `k`: Lusztig's form with divided powers, specialised at `ζ`.
Its tilting modules form a full subcategory `T` of the finite-dimensional representations.  It
contains the trivial representation and is closed under tensor products and duals
(`Tilting.IsRibbonStructure.isMonoidal`, `Tilting.IsRibbonStructure.fact_rightDual`), so it is a
pivotal monoidal category, the double dual being identified through `K_{2ρ}`, and has a quantum
trace.  A morphism `f : X ⟶ Y` of `T` is negligible when the quantum trace of `f ≫ g` is zero for
every `g : Y ⟶ X`, and the quotient of `T` by the tensor ideal of negligible morphisms is the
semisimplified category of tilting modules.

## Main definitions

* `Tilting.semisimplification C ζ`: the quotient of the tilting modules by the negligible
  morphisms, a linear monoidal category over `k`.
* `Tilting.semisimplification.negligible C ζ`: the tensor ideal of negligible morphisms of
  tilting modules.
* `Tilting.semisimplification.functor C ζ`: the functor from the tilting modules to the
  quotient, the identity on objects, which sends a morphism to its class.

## The field

The characteristic of `k` is arbitrary.  Over every field the quantum group has the Hopf algebra
structure `QuantumGroup.RestrictedUq.hopfAlgebraOfIsFiniteType`, which in characteristic zero is
equal to the instance `QuantumGroup.RestrictedUq.instHopfAlgebra`.  So the definitions take the
Hopf algebra structure `H` as an argument, with the equation that says what it is.
-/

universe v u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

-- The scalars of a representation are those of the Hopf algebra structure.
attribute [local instance 2000] Bialgebra.toAlgebra

variable {I : Type v} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] (ζ : kˣ)
  [Fact C.IsFiniteType] [H : HopfAlgebra k (RestrictedUq (RootDatum.rootLattice C) k ζ)]
  [hH : Fact (H = RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k ζ Fact.out)]

/-- The class of tilting modules, as an argument of the monoidal structure and the duals of the
category of tilting modules. -/
instance semisimplification.fact_tiltingModules :
    Fact (IsRibbonStructure.tiltingModules C ζ = IsRibbonStructure.tiltingModules C ζ) :=
  ⟨rfl⟩

/-- The duals of the category of tilting modules: the dual of a tilting module is the space of
its linear functionals, on which the quantum group acts through the antipode. -/
@[instance_reducible]
noncomputable def semisimplification.rightRigidCategory :
    RightRigidCategory (IsRibbonStructure.tiltingModules C ζ).FullSubcategory :=
  (IsRibbonStructure.tiltingModules C ζ).rightRigidFullSubcategory
    IsRibbonStructure.fact_rightDual.out

attribute [local instance] semisimplification.rightRigidCategory

/-- The pivotal structure of the category of tilting modules: `K_{2ρ}` identifies a tilting module
with its double dual. -/
@[instance_reducible]
noncomputable def semisimplification.pivotalCategory :
    PivotalCategoryB (IsRibbonStructure.tiltingModules C ζ).FullSubcategory :=
  letI := Hopf.FDRep.pivotalCategory
    (FurtherTheory.isPivotalElem_K_twoRho_of_eq (C := C) Fact.out hH.out)
  (IsRibbonStructure.tiltingModules C ζ).pivotalFullSubcategory
    IsRibbonStructure.fact_rightDual.out

attribute [local instance] semisimplification.pivotalCategory

/-- The tensor ideal of negligible morphisms of the category of tilting modules of the
restricted quantum group at `ζ`, for its pivotal structure given by `K_{2ρ}`. -/
noncomputable def semisimplification.negligible :
    TensorIdeal k (IsRibbonStructure.tiltingModules C ζ).FullSubcategory :=
  TensorIdeal.negligible k (IsRibbonStructure.tiltingModules C ζ).FullSubcategory

/-- The semisimplified category of tilting modules of the quantum group of the Cartan datum `C`
at the parameter `ζ`: the quotient of the category of tilting modules of the restricted quantum
group at `ζ`, Lusztig's form with divided powers, by its negligible morphisms, a linear monoidal
category over `k`.  Its objects are the tilting modules, the finite-dimensional representations
of type 1 that have a Weyl filtration and whose dual has a Weyl filtration.  Its morphisms from `X`
to `Y` are the homomorphisms from `X` to `Y` modulo the negligible ones; composites, sums, scalar
multiples and tensor products of classes are the classes of those of representatives, and the tensor
product of objects and the unit object are those of representations.  A homomorphism
`f : X ⟶ Y` is negligible when the trace of `f ≫ g` is zero for every `g : Y ⟶ X`, the trace
being that of the pivotal structure of the tilting modules, in which `K_{2ρ}` identifies a
module with its double dual.  The tilting modules contain the trivial module and are closed
under tensor products and duals, and the negligible homomorphisms form a tensor ideal as soon as
the tilting modules form a spherical category, as they do over every algebraically closed field.

See more: egno-tensor-categories p.252
See more: egno-tensor-categories p.253
Convention: the group is given by its Cartan datum `C` of finite type, so it is semisimple and simply connected, and reductive groups whose centre contains a torus are not covered; `k` is any field, not only an algebraically closed one, and `ζ` any unit, not only a root of unity; the trace is the left trace, and where the negligible morphisms form no tensor ideal the zero ideal is divided out. -/
noncomputable def semisimplification : LinearMonoidalCat.{u, u, max (u + 1) v} k :=
  (semisimplification.negligible C ζ).Quotient

/-- The functor from the tilting modules to their semisimplified category: the identity on
objects, and on homomorphisms the passage to classes modulo negligible morphisms. -/
noncomputable def semisimplification.functor :
    (IsRibbonStructure.tiltingModules C ζ).FullSubcategory ⥤ semisimplification C ζ :=
  (semisimplification.negligible C ζ).quotientFunctor

end Tilting
