import Canon.CobordismLow.DimensionOne
import Canon.CobordismLurie.AnyUniverse
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence

/-!
# The framed cobordism hypothesis in dimension one, for targets of any size

A symmetric monoidal `(∞, 1)`-category is presented by a symmetric monoidal complete Segal space
whose levels lie in an arbitrary universe.  The framed bordisms, which are small, are lifted to
that universe level by level.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLurie CobordismLow

namespace StandardForms.AnySize

/-- **The framed cobordism hypothesis in dimension one, for targets of any size.** For every
symmetric monoidal `(∞, 1)`-category `C`, of whatever universe, the symmetric monoidal functors
from the lifted `1`-framed bordisms to `C` form an `∞`-groupoid; the value of such a functor at
the positively framed point has a dual in the homotopy category of `C`; and evaluation at that
point is a weak homotopy equivalence from the space of these functors onto the union of the
components of dualizable objects in the space of objects of `C`.

Catalogue: qt-thm-w-std-anysize-dimension-one

See more: harpaz-cobordism-hypothesis-dimension-1 p.3
Convention: a symmetric monoidal (∞,1)-category is a symmetric monoidal complete Segal space in any universe, to which the small bordisms are lifted; bordisms are not completed, which does not change the functors into complete C; being an ∞-groupoid is essential constancy. -/
theorem cobordism_hypothesis_dimension_one
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1) (hC : IsSymmetricMonoidalComplete C) :
    IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 1 1)) C) ∧
      (∀ Z : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 1 1)) C).Obj,
        IsDualizable hC.1 ((liftedEvalPoint 1 C).app (op ⦋0⦌) Z)) ∧
      ∃ φ : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 1 1)) C).core ⟶
          (dualizableCore hC : SSet.{w}),
        φ ≫ (dualizableCore hC).ι = liftedEvalPoint 1 C ∧ IsWeakEquivalence φ :=
  sorry

end StandardForms.AnySize
