import Canon.DerivedGeometry.ClassifyingMap
import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.LanglandsStatement.AdjointQuotient
import Canon.Lemmas.FurtherTheorems.PerfectStacks.PerfectPullback
import Canon.Lemmas.FurtherTheorems.PerfectStacks.Rigid
import Mathlib.CategoryTheory.Monoidal.End

/-!
# Actions of perfect complexes on the Steinberg variety

Let `B → G` and `B → T` be homomorphisms of affine group schemes. In the source `G` is the Langlands
dual group, `B` a Borel subgroup and `T` its quotient torus. The quotient of the Steinberg variety
by `G` is the fibre product of `𝔟/B` with itself over `𝔤/G`. It has two maps to `pt/T`, one for each
Borel subgroup, and a map to `pt/G`. The perfect complexes on a stack over this quotient act on a
category such that those pulled back from `pt/T` and `pt/G` act by given functors.

## Main definitions

* `ComplementaryLemmas.PerfectAction.Stackification.steinberg`: the quotient of the Steinberg variety.
* `ComplementaryLemmas.PerfectAction.DPerf`: the perfect complexes on a prestack.
* `CategoryTheory.PerfectSteinbergAction`: the actions.
-/

universe v w u
noncomputable section
open CategoryTheory DerivedGeometry InfinityCat InfinityCat.Operators LanglandsStatement
open FurtherTheorems.PerfectStacks

namespace ComplementaryLemmas.PerfectAction
variable {k : Type u} [CommRing k] {H A T : Type u} [CommRing H] [HopfAlgebra k H] [CommRing A]
  [HopfAlgebra k A] [CommRing T] [HopfAlgebra k T]

/-- The map `𝔟 → 𝔤` of Lie algebras of a homomorphism `i` from `B` to `G`, on points.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §1.2.2, p. 4.
Catalogue: rt-con-monoidal-action-d-perf-d-d-perf-d-i0i. -/
def lieMap (i : H →ₐc[k] A) (R : CommAlgCat.{u} k) (x : (pointReduction k A R).ker) :
    (pointReduction k H R).ker :=
  ⟨pointsPrecomp i (.of k (DualNumber R)) x.1, MonoidHom.mem_ker.2 <|
    (congrArg (pointsPrecomp i R) (MonoidHom.mem_ker.1 x.2)).trans (map_one _)⟩

/-- The map of Lie algebras commutes with the adjoint actions. -/
theorem lieMap_conjugateByConstant (i : H →ₐc[k] A) (R : CommAlgCat.{u} k)
    (g : HopfAlgebra.Points k A R) (x : (pointReduction k A R).ker) :
    lieMap i R (conjugateByConstant k A R g x) =
      conjugateByConstant k H R (pointsPrecomp i R g) (lieMap i R x) :=
  Subtype.ext ((map_mul _ _ _).trans (congrArg₂ _ (map_mul _ _ _) (map_inv _ _)))

/-- The map of Lie algebras commutes with change of algebra. -/
theorem map_lieMap (i : H →ₐc[k] A) {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (x : (lieAlgebraFunctor k A).obj R) :
    (lieAlgebraFunctor k H).map f (lieMap i R x) = lieMap i S ((lieAlgebraFunctor k A).map f x) :=
  Subtype.ext rfl

/-- The map of Lie algebras carries morphisms of points of `𝔟/B` to morphisms of points of `𝔤/G`. -/
theorem act_lieMap (i : H →ₐc[k] A) {a b : ActedFunctor.QuotientPoint (adjointActedFunctor k A)}
    (f : a ⟶ b) :
    (adjointActedFunctor k H).act b.base (pointsPrecomp i b.base f.elem)
      ((adjointActedFunctor k H).space.map f.base (lieMap i a.base a.point)) =
        lieMap i b.base b.point :=
  (congrArg (conjugateByConstant k H b.base _) (map_lieMap i f.base a.point)).trans <|
    (lieMap_conjugateByConstant i _ _ _).symm.trans (congrArg (lieMap i b.base) f.act_map)

/-- The map `𝔟/B → 𝔤/G` of quotients by the adjoint actions of a homomorphism `B → G`. For a
Borel subgroup this is the quotient by `G` of the projection of the Grothendieck resolution.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §1.2.2, p. 5.
Catalogue: rt-con-monoidal-action-d-perf-d-d-perf-d-i0i. -/
def adjointMap (i : H →ₐc[k] A) :
    (adjointQuotient k A).toBasedCategory ⥤ᵇ (adjointQuotient k H).toBasedCategory where
  obj a := ⟨a.base, lieMap i a.base a.point⟩
  map {_ b} f := ⟨f.base, pointsPrecomp i b.base f.elem, act_lieMap i f⟩
  map_id a := ActedFunctor.QuotientPoint.Hom.ext rfl (map_one (pointsPrecomp i a.base))
  map_comp {_ _ c} _ g := ActedFunctor.QuotientPoint.Hom.ext rfl
    (map_mul (pointsPrecomp i c.base) g.elem _)
  w := rfl

variable (k H) in
/-- The map `𝔤/G → pt/G`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §4.4.1, p. 28.
Catalogue: rt-con-monoidal-action-d-perf-d-d-perf-d-i0i. -/
def adjointToPoint : (adjointQuotient k H).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.classifying (affineGroupFunctor k H)).toBasedCategory :=
  ClassicalPrestack.quotientMap
    { toNatTrans := { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit }
      equivariant := fun _ _ _ => rfl }

variable (k) in
/-- A functorial stackification. Every functor of points over `k` has a map to a derived
stack, natural and universal among maps to derived stacks. So any two choices are equivalent.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §4.4, p. 28.
Catalogue: rt-con-monoidal-action-d-perf-d-d-perf-d-i0i. -/
structure Stackification where
  /-- The derived stack. -/
  functor : Over (animatedAlgebras k) ⥤ Prestack k
  /-- The map to the derived stack. -/
  unit : 𝟭 _ ⟶ functor ⋙ ObjectProperty.ι _
  /-- The map is universal among maps to derived stacks. -/
  isUniversalMapTo (U : Over (animatedAlgebras k)) :
    SSet.IsUniversalMapTo IsDerivedStack (unit.app U)

namespace Stackification
variable (S : Stackification k) (i : H →ₐc[k] A) (p : T →ₐc[k] A)

variable (H) in
/-- The classifying stack `pt/G`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §4.4.1, p. 28.
Catalogue: rt-con-monoidal-action-d-perf-d-d-perf-d-i0i. -/
abbrev classifying : Prestack k := S.functor.obj (classifyingPoints k H)

/-- The projection of the Grothendieck resolution, modulo `G`: the map `𝔟/B → 𝔤/G`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §1.2.2, p. 5.
Catalogue: rt-con-monoidal-action-d-perf-d-d-perf-d-i0i. -/
abbrev springer : S.functor.obj (adjointQuotient k A).animatedPoints ⟶
    S.functor.obj (adjointQuotient k H).animatedPoints :=
  S.functor.map (ClassicalPrestack.animatedPointsMap (adjointMap i))

/-- The quotient `St/G` of the Steinberg variety, the fibre product of `𝔟/B` with itself
over `𝔤/G`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §1.2.2, p. 5.
Catalogue: rt-con-monoidal-action-d-perf-d-d-perf-d-i0i. -/
abbrev steinberg : Prestack k := Prestack.fibreProduct (S.springer i) (S.springer i)

/-- The map `𝔟/B → pt/T`. Characters of `T` pull back to the line bundles `O(λ)`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §4.4.1, p. 28.
Catalogue: rt-con-monoidal-action-d-perf-d-d-perf-d-i0i. -/
abbrev toTorus : S.functor.obj (adjointQuotient k A).animatedPoints ⟶ S.classifying T :=
  S.functor.map (ClassicalPrestack.animatedPointsMap (adjointToPoint k A) ≫ classifyingPointsMap p)

variable (H) in
/-- The map `𝔤/G → pt/G`. It pulls representations of `G` back.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §4.4.1, p. 28.
Catalogue: rt-con-monoidal-action-d-perf-d-d-perf-d-i0i. -/
abbrev toGroup : S.functor.obj (adjointQuotient k H).animatedPoints ⟶ S.classifying H :=
  S.functor.map (ClassicalPrestack.animatedPointsMap (adjointToPoint k H))
end Stackification

/-- The category `D_perf(Y)` of perfect complexes on a stack `Y`, the homotopy category of
the infinity-category of perfect complexes, which is symmetric monoidal under the tensor product.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §4.4, p. 28.
Catalogue: rt-con-monoidal-action-d-perf-d-d-perf-d-i0i. -/
abbrev DPerf (Y : Prestack k) : Type (u + 1) :=
  Colours (isOperatorCategory_homotopyIndex (perfMonoidal Y))

/-- The pullback of perfect complexes, a monoidal functor.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §4.4, p. 28.
Catalogue: rt-con-monoidal-action-d-perf-d-d-perf-d-i0i. -/
abbrev DPerf.pullback {X Y : Prestack k} (f : X ⟶ Y) : DPerf Y ⥤ DPerf X :=
  colourFunctor _ _ (ofSymMon (C := perfMonoidal Y) (D := perfMonoidal X)
    (isSymMonFunctor_perfPullback f))
end ComplementaryLemmas.PerfectAction

namespace CategoryTheory
open ComplementaryLemmas.PerfectAction DerivedGeometry.Prestack

attribute [local instance] endofunctorMonoidalCategory

variable {k : Type u} [CommRing k] {H A T : Type u} [CommRing H] [HopfAlgebra k H] [CommRing A]
  [HopfAlgebra k A] [CommRing T] [HopfAlgebra k T]

/-- An action of the perfect complexes on a stack `Y` over `St/G`, the quotient of the Steinberg
variety, on a category `D`. The representations of `T` act through the two projections by the
functors `J^l` and `J^r`, convolution with Wakimoto sheaves, so `O(λ, μ)` acts by `J^l_λ ∘ J^r_μ`.
The representations of `G` act by the central functors `Z`. All these isomorphisms respect tensor
products.

The source has two cases: `Y` is the quotient by `G` of the completion of `St` and `D = D̂`, or
`Y = St'/G` and `D = D_{I₀I}`. Here the homomorphisms from `B` to `G` and `T`, the map from `Y` to
`St/G`, the category `D` and the monoidal functors `J^l`, `J^r` and `Z` are given. Exactness and the
monodromy endomorphisms are left out.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §4.4–4.4.2, p. 28.
Catalogue: rt-con-monoidal-action-d-perf-d-d-perf-d-i0i. -/
structure PerfectSteinbergAction (S : Stackification k) (i : H →ₐc[k] A) (p : T →ₐc[k] A)
    {Y : Prestack k} (y : Y ⟶ S.steinberg i) (D : Type w) [Category.{v} D]
    (wakimotoLeft wakimotoRight : DPerf (S.classifying T) ⥤ D ⥤ D) [wakimotoLeft.Monoidal]
    [wakimotoRight.Monoidal] (central : DPerf (S.classifying H) ⥤ D ⥤ D) [central.Monoidal] where
  /-- The action, a functor to the endofunctors of `D`. -/
  action : DPerf Y ⥤ D ⥤ D
  /-- The tensor product acts by composition. -/
  [monoidal : action.Monoidal]
  /-- Representations of `T`, pulled back along the first projection, act by `J^l`. -/
  leftIso : DPerf.pullback (y ≫ fibreProduct.fst _ _ ≫ S.toTorus p) ⋙ action ≅ wakimotoLeft
  /-- This respects tensor products. -/
  isMonoidal_leftIso : NatTrans.IsMonoidal leftIso.hom
  /-- Representations of `T`, pulled back along the second projection, act by `J^r`. -/
  rightIso : DPerf.pullback (y ≫ fibreProduct.snd _ _ ≫ S.toTorus p) ⋙ action ≅ wakimotoRight
  /-- This respects tensor products. -/
  isMonoidal_rightIso : NatTrans.IsMonoidal rightIso.hom
  /-- Pullbacks of representations of `G` act by the central functors. -/
  centralIso : DPerf.pullback (y ≫ fibreProduct.fst _ _ ≫ S.springer i ≫ S.toGroup H) ⋙ action ≅
    central
  /-- This respects tensor products. -/
  isMonoidal_centralIso : NatTrans.IsMonoidal centralIso.hom
end CategoryTheory
