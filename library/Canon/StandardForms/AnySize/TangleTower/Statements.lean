import Canon.HigherCat.Adjoints
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.KMonoidal
import Canon.StandardForms.AnySize.TangleTower
import Canon.Tangle.Higher.BordColimit

/-!
# The tangle hypothesis implies the cobordism hypothesis, for targets of any size

Monoidal functors out of the framed tangles of all codimensions determine the symmetric monoidal
functors out of framed bordisms, so that the tangle hypothesis in dimension `k` gives the framed
cobordism hypothesis in dimension `k`.  The targets lie in any universe, to which the small tangles
and bordisms are lifted.
-/

universe w

open CategoryTheory HigherBord HigherCat HigherTangle CobordismLurie

namespace StandardForms.AnySize

/-- **The tangle hypothesis implies the cobordism hypothesis, for targets of any size**: Lurie's
observation after Example 4.4.5, for every `k ≥ 0` and for targets in an arbitrary universe.

The framed bordisms are the direct limit of the framed tangle categories: the map from the
colimit of the stabilisation sequence is a weak homotopy equivalence at every level.  No target
occurs here, and all these spaces are small.

For every symmetric monoidal `(∞, k)`-category `C`, given as a symmetric monoidal complete
`k`-fold Segal space and regarded as `E_m`-monoidal for every `m`, restriction to tangles is an
equivalence from the symmetric monoidal functors out of framed bordisms to the homotopy limit of
the tower of monoidal functors out of framed tangles: a weak homotopy equivalence at every level.

So the tangle hypothesis in dimension `k` implies the framed cobordism hypothesis in dimension
`k`, both for targets of the same universe.  The former is used only in positive codimension, so
it is assumed only there: it is the assertion that, for every `m ≥ 1`, that is every ambient
dimension `m + k > k`, and every `E_m`-monoidal `(∞, k)`-category with duals, given by its
delooping `X` with its base object `x`, the monoidal functors out of the tangles in `ℝ^m × ℝ^k`
form an `∞`-groupoid and evaluation at the point is a weak equivalence from it to the space of
objects of the `E_m`-monoidal category, the level `(1, …, 1, 0, …, 0)` of `X` with `m` ones.  The
latter is the same assertion for symmetric monoidal `(∞, k)`-categories with duals and framed
bordisms.

Catalogue: qt-thm-w-std-anysize-towerlimit-and-tangle-implies-cobordism

See more: lurie-classification-tft-cobordism-hypothesis p.106
See more: lurie-classification-tft-cobordism-hypothesis p.105

Convention: (∞,k)-categories are complete k-fold Segal spaces, E_m-monoidal ones their based m-fold deloopings; duals: adjoints in the delooping from m-morphisms up, k = 0 too; equivalences levelwise; C^~ the objects; tangles, bordisms uncompleted, lifted; m = n - k, premise only for n > k, so less assumed. -/
theorem towerLimit_and_tangle_implies_cobordism (k : ℕ) :
    (∀ K, IsWeakEquivalence ((Tang.colimitToBord k).app K)) ∧
    (∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{w} k, IsSymmetricMonoidalComplete C →
      ∀ K, IsWeakEquivalence ((liftedToTowerLimit k C).app K)) ∧
    ((∀ (m : ℕ) (X : NUpleSimplicialSpace.{w} (m + k)), 0 < m → IsKMonoidal m 0 X →
        AdmitsAdjoints m X → HasAdjoints X → ∀ x : X.Obj,
          IsEssentiallyConstant (liftedMonoidalFun m k (pointedDiagram X x)) ∧
            IsWeakEquivalence (liftedMonoidalFun.evalPoint m k (pointedDiagram X x))) →
      ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{w} k, IsSymmetricMonoidalComplete C → HasDuals C →
        IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} (PBordFrGamma k k)) C) ∧
          IsWeakEquivalence (liftedEvalPoint k C)) :=
  sorry

end StandardForms.AnySize
