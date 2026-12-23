/-
The category of tilting modules of the restricted quantum group at a value of the parameter.
-/
import Canon.Tilting.Basic
import Canon.Hopf.FDRep.Pivotal
import Canon.QuantumGroup.IntegralFormHopf
import Canon.QuantumGroup.RootLattice
import Canon.QuantumGroup.RestrictedWeight
import Canon.QuantumInvariant.WeightForm
import Canon.Lemmas.TensorCat.FullSubcategory
import Canon.Lemmas.Tilting.PivotalElement

/-!
# The category of tilting modules

Let `U` be the restricted quantum group of the root lattice datum of a Cartan datum `C`, at a
unit `ζ` of a field `k` of characteristic zero.  Its finite-dimensional representations form the
monoidal category `Hopf.FDRep k U`, with duals.  The tilting modules are the objects of type 1
that have both a Weyl filtration and a dual Weyl filtration; the category of tilting modules is
the full subcategory `(Tilting.isTilting C ζ).FullSubcategory` on them.

## Main definitions

* `Tilting.isTilting C ζ`: the property of being a tilting module.
* `Tilting.IsIndecomposableTilting C ζ x M`: `M` is an indecomposable tilting module of highest
  weight `x`.
* `QuantumGroup.RestrictedUq.pivotalCategory`: the pivotal structure that the element `K_{2ρ}`
  gives on a class of finite-dimensional representations closed under tensor products and
  duals, for a Cartan datum of finite type.
* `QuantumGroup.RestrictedUq.rigidCategory`: the duals on both sides of such a class, the left
  dual of a representation being its dual representation paired with it through `K_{2ρ}`.

The monoidal structure of the full subcategory is Mathlib's, and needs the tilting modules to
contain the unit and to be closed under tensor products (`ObjectProperty.IsMonoidal`).  The
duals need them to be closed under duals.  Under these two facts, which are instance arguments,
the category of tilting modules has the duals of the representations, the pivotal structure of
`K_{2ρ}`, and with it left duals, so that it is a rigid category.
-/

universe u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- The tilting modules among the finite-dimensional representations of the restricted quantum
group at `ζ`: the representations of type 1 whose underlying module has both a Weyl filtration
and a dual Weyl filtration.

See more: sawin-roots-of-unity p.16
Convention: the representation is required to be of type 1, a sum of weight spaces, the standing assumption on modules in the theory of tilting modules; the source's form of the quantum group has the weight decomposition of its modules built in. -/
def isTilting : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) :=
  fun M =>
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
      Module.compHom M.V M.ρ.toRingHom
    RestrictedUq.IsTypeOne M.ρ ∧ IsTilting C k ζ M.V

/-- The finite-dimensional representation `M` is an indecomposable tilting module of highest
weight `x`, a module `T(x)`: it is a tilting module, it is not zero and its only idempotent
endomorphisms are `0` and the identity, `x` is a weight of `M`, and every weight `y` of `M` is
`x` minus a sum of simple roots.

See more: sawin-roots-of-unity p.18
Convention: the source's maximal vector of weight `x` is read as a vector of highest weight `x`: every weight of the module is `x` minus a sum of simple roots, as in its next corollary (the indecomposable tilting module of highest weight `x`); indecomposable: not zero, no idempotents but `0` and `1`. -/
def IsIndecomposableTilting (x : I → ℤ)
    (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) : Prop :=
  isTilting C ζ M ∧ (Nontrivial M.V ∧ ∀ e : M ⟶ M, e ≫ e = e → e = 0 ∨ e = 𝟙 M) ∧
    RestrictedUq.weightSpace M.ρ x ≠ ⊥ ∧
    ∀ y : I → ℤ, RestrictedUq.weightSpace M.ρ y ≠ ⊥ →
      x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot)

end Tilting

namespace QuantumGroup

namespace RestrictedUq

open CategoryTheory MonoidalCategory

variable {I : Type*} (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)
  (P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))) [P.IsMonoidal]

/-- The right duals of a category of finite-dimensional representations of the restricted
quantum group, such as the category of tilting modules: on the full subcategory on a class `P`
of representations that contains the trivial representation, the tensor product of any two of
its members and the dual of each of its members, the right dual of a member `V` of `P` is its
dual representation `V*`, the space of linear functionals on `V` on which the quantum group
acts through the antipode, and the coevaluation and the evaluation of `V` are those of the
representations.  The instance has low priority: for a Cartan datum of finite type these right
duals are found as the right duals of the rigid structure `rigidCategory` below. -/
noncomputable instance (priority := low) rightRigidCategory [hP : Fact (∀ M, P M → P Mᘁ)] :
    RightRigidCategory P.FullSubcategory where
  rightDual X :=
    { rightDual := ⟨(X.obj)ᘁ, hP.out X.obj X.property⟩
      exact :=
        { coevaluation' := ObjectProperty.homMk (η_ X.obj (X.obj)ᘁ)
          evaluation' := ObjectProperty.homMk (ε_ X.obj (X.obj)ᘁ)
          coevaluation_evaluation' := by
            ext
            exact ExactPairing.coevaluation_evaluation X.obj (X.obj)ᘁ
          evaluation_coevaluation' := by
            ext
            exact ExactPairing.evaluation_coevaluation X.obj (X.obj)ᘁ } }

variable [Fintype I]

/-- The pivotal structure that `K_{2ρ}` gives on all finite-dimensional representations of the
restricted quantum group of a Cartan datum of finite type: the isomorphism from a
representation `M` to its double dual sends `m` to the evaluation at `K_{2ρ} m`. -/
noncomputable instance pivotalCategory.fdRep [Fact C.IsFiniteType] :
    PivotalCategoryB (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) :=
  Hopf.FDRep.pivotalCategory
    (isPivotalElem_K_twoRho C ζ Fact.out :
      Hopf.IsPivotalElem k (K (RootDatum.rootLattice C) k ζ C.twoRho))

/-- The pivotal structure that the element `K_{2ρ}` gives on finite-dimensional representations
of the restricted quantum group of a Cartan datum of finite type, at a unit `ζ` of a field of
characteristic zero: on the full subcategory on a class `P` of representations that contains the
trivial representation, the tensor product of any two of its members and the dual of each of
its members.  The dual of a representation is the space of linear functionals on it, a left
module through the antipode, and the isomorphism from a representation `M` in `P` to its double
dual sends `m` to the evaluation at `K_{2ρ} m`, for `2ρ` the sum of the positive roots.

See more: sawin-roots-of-unity p.15
See more: barrett-westbury-pl-invariants p.27
Convention: given on any class of finite-dimensional representations closed under tensor products and duals (instance arguments), such as the class of all of them; the source takes the finite sums of weight spaces of finite rank, such a class, on which its `q^{2ρ}` is the action of `K_{2ρ}`. -/
noncomputable instance pivotalCategory [Fact C.IsFiniteType] [hP : Fact (∀ M, P M → P Mᘁ)] :
    PivotalCategoryB P.FullSubcategory :=
  P.pivotalFullSubcategory hP.out

/-- The duals on both sides of a category of finite-dimensional representations of the
restricted quantum group of a Cartan datum of finite type, such as the category of tilting
modules, which make it a rigid category: on the full subcategory on a class `P` of
representations that contains the trivial representation, the tensor product of any two of its
members and the dual of each of its members.  The right dual of a member `V` of `P` is its dual
representation `V*`, with the coevaluation and the evaluation of the representations.  The left
dual of `V` is the same representation `V*`; its coevaluation and its evaluation are those of
`V*` and its own dual `V**`, carried to `V` along the isomorphism from `V` to `V**` that sends
`m` to the evaluation at `K_{2ρ} m`, so that the evaluation `V ⊗ V* ⟶ 𝟙` sends `m ⊗ φ` to
`φ (K_{2ρ} m)`.

See more: sawin-roots-of-unity p.15
Convention: the source lets the quantum group act on the functionals through the antipode or through its inverse, two isomorphic modules between which it does not distinguish; both duals are here the first, and the left dual is paired with `V` through `K_{2ρ}`, the source's isomorphism of `V` and `V**`. -/
noncomputable instance rigidCategory [Fact C.IsFiniteType] [Fact (∀ M, P M → P Mᘁ)] :
    RigidCategory P.FullSubcategory where
  toRightRigidCategory := rightRigidCategory C ζ P
  leftDual X :=
    { leftDual := Xᘁ
      exact := exactPairingCongrRight (PivotalCategoryB.pivotalIso X) }

end RestrictedUq

end QuantumGroup
