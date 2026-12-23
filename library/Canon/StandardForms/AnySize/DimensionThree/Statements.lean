import Canon.CobordismLurie.AnyUniverse
import Canon.HigherCat.DualizableCore
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence

/-!
# The framed cobordism hypothesis in dimension three, for targets of any size

A symmetric monoidal `(∞, 3)`-category is presented by a symmetric monoidal complete three-fold
Segal space whose levels lie in an arbitrary universe, to which the framed bordisms are lifted.
This is `StandardForms.AnySize.cobordism_hypothesis_framed` with the dimension set to three.
-/

universe w

open CategoryTheory HigherCat HigherBord CobordismLurie

namespace StandardForms.AnySize

/-- **The framed cobordism hypothesis in dimension three, for targets of any size.** Let `C` be a
symmetric monoidal `(∞, 3)`-category, of whatever universe. The symmetric monoidal functors from
the lifted `3`-framed bordisms to `C` form an `∞`-groupoid, and evaluation at the point with its
standard framing takes values in the fully dualizable objects and is a weak homotopy equivalence
from the space of these functors onto the space of fully dualizable objects of `C`. If `C` has
duals, so that every object has a dual and every morphism of dimension one or two a left and a
right adjoint, evaluation is a weak homotopy equivalence onto the whole space of objects of `C`.

Catalogue: qt-thm-w-std-anysize-cobordism-hypothesis-dimension-three

See more: lurie-classification-tft-cobordism-hypothesis p.43
See more: lurie-classification-tft-cobordism-hypothesis p.44
Convention: the framed statement at n = 3: C is a symmetric monoidal complete 3-fold Segal space in any universe, to which the small bordisms are lifted; bordisms as in Calaque–Scheimbauer, not completed (same functors into complete C); the components of fully dualizable objects form one simplicial subset. -/
theorem cobordism_hypothesis_dimension_three
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3) (hC : IsSymmetricMonoidalComplete C) :
    (IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 3 3)) C) ∧
      ∃ φ : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 3 3)) C).core ⟶
          (fullyDualizableCore C hC : SSet.{w}),
        φ ≫ (fullyDualizableCore C hC).ι = liftedEvalPoint 3 C ∧ IsWeakEquivalence φ) ∧
    (HasDuals C →
      IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 3 3)) C) ∧
        IsWeakEquivalence (liftedEvalPoint 3 C)) :=
  sorry

end StandardForms.AnySize
