import Canon.CobordismLurie.AnyUniverse
import Canon.HigherCat.DualizableCore
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence

/-!
# The framed cobordism hypothesis in dimension two, for targets of any size

A symmetric monoidal `(∞, 2)`-category is presented by a symmetric monoidal complete two-fold
Segal space whose levels lie in an arbitrary universe, to which the framed bordisms are lifted.
-/

universe w

open CategoryTheory HigherCat HigherBord CobordismLurie

namespace StandardForms.AnySize

/-- **The framed cobordism hypothesis in dimension two, for targets of any size.** Let `C` be a
symmetric monoidal `(∞, 2)`-category, of whatever universe. The symmetric monoidal functors from
the lifted `2`-framed bordisms to `C` form an `∞`-groupoid, and evaluation at the framed point
takes values in the fully dualizable objects and is a weak homotopy equivalence from the space of
these functors onto the space of fully dualizable objects. If `C` has duals, evaluation is a weak
homotopy equivalence onto the whole space of objects of `C`.

Catalogue: qt-thm-w-std-anysize-dimension-two

See more: lurie-classification-tft-cobordism-hypothesis p.43
See more: lurie-classification-tft-cobordism-hypothesis p.44
Convention: C is a symmetric monoidal complete 2-fold Segal space in any universe, to which the small bordisms are lifted; bordisms as in Calaque–Scheimbauer, not completed (same functors into complete C); the components of fully dualizable objects are the full simplicial subset on them. -/
theorem cobordism_hypothesis_dimension_two
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2) (hC : IsSymmetricMonoidalComplete C) :
    (IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 2 2)) C) ∧
      ∃ φ : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 2 2)) C).core ⟶
          (fullyDualizableCore C hC : SSet.{w}),
        φ ≫ (fullyDualizableCore C hC).ι = liftedEvalPoint 2 C ∧ IsWeakEquivalence φ) ∧
    (HasDuals C →
      IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 2 2)) C) ∧
        IsWeakEquivalence (liftedEvalPoint 2 C)) :=
  sorry

end StandardForms.AnySize
