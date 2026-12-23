import Canon.DerivedGeometry.DG.ConstantForms
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.QCoh
import Canon.InfinityCat.DerivedCategory
import Canon.InfinityCat.EquivalentOver
import Canon.InfinityCat.Localization
import Canon.InfinityCat.SymmetricMonoidal
import Canon.SatakeTheory.ActionTuple

/-!
# Linear functors on derived infinity-categories of modules

Complexes of modules over a commutative ring `k` act on complexes of left modules over a
`k`-algebra `A`, and on quasi-coherent sheaves on a prestack over `k`.  A functor from the derived
infinity-category of `A` to these sheaves is linear over `k` if it extends to the operator category
of the first action and keeps the tensor products.

## Main definitions

* `SatakeTheory.IsGroundLinear E`: the functor `E` is linear over `k`.
-/

universe u

open CategoryTheory Simplicial InfinityCat DerivedGeometry

namespace SatakeTheory

variable {k : Type u} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

open Prestack in
/-- Let `A` be an algebra over a ring `k` that contains `ℚ`, and `Y` a prestack over `k`.  A functor
`E` from the derived infinity-category of left `A`-modules to the quasi-coherent sheaves on `Y` is
*`k`-linear* if it is a functor of module categories over the complexes of `k`-modules.  These act
on complexes of `A`-modules by the tensor product over `k`, and on sheaves by the tensor product
with their pullback to `Y`, as a complex of `k`-modules is a sheaf on the point.

Such a functor is a map `Λ` from the operator category of the first action to the tuples of sheaves
on `Y` that keeps tensor products and inverts the quasi-isomorphisms.  On complexes of `k`-modules
it is the pullback of `V`, which takes a complex to the sheaf on the point with this value at the
ground ring.  On the fibrant complexes of `A`-modules, the objects of the derived
infinity-category, it is `E`.

See more: standard textbooks
Convention: the linear structure is asked to exist and is no part of the data. -/
def IsGroundLinear [Algebra ℚ k] {Y : Prestack k}
    (E : derivedInfinityCategory (ModuleCat.{u} A) ⟶ (QCoh Y : SSet.{u + 1})) : Prop :=
  let ground : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
    ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩
  ∃ (V : nerve (SemifreeOperators (groundAlgebra k)) ⟶ (QCohTensor (point k) : SSet.{u + 1}))
    (Λ : nerve (ActionTuple k A) ⟶ (QCohTensor Y : SSet.{u + 1})),
    AreNaturallyEquivalentOver (modProj (algebraVertex ground))
      (V ≫ evaluation (point k)
        ⟨((toAnimated k).app _ (algebraVertex ground), algebraVertex ground), rfl⟩)
      (constantForms ground) ∧
    IsSymMonFunctor (ActionTuple.toNFin k A) (qcohProj Y) Λ ∧
    AreNaturallyEquivalentOver (qcohProj Y) (nerveMap (ActionTuple.ofComplexes k A) ≫ Λ)
      (V ≫ pullback (toPoint Y)) ∧
    (∀ ⦃K L : ChainComplex (ModuleCat.{u} A) ℤ⦄ (f : K ⟶ L), QuasiIso f →
      InvertsEdge Λ (ComposableArrows.mk₁ ((ActionTuple.single k A).map f))) ∧
    AreNaturallyEquivalentOver (qcohProj Y)
      (nerveMap ((IsFibrantComplex (ModuleCat.{u} A)).ι ⋙ ActionTuple.single k A) ≫ Λ)
      (derivedOfFibrant (ModuleCat.{u} A) ≫ E ≫ (QCoh Y).ι)

end SatakeTheory
