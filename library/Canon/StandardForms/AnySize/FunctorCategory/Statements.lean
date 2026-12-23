import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismLurie.InvertibleMorphisms
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.NFold
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The functor category out of the bordisms, for targets of any size

A symmetric monoidal `(∞, n)`-category is presented by a symmetric monoidal complete `n`-fold
Segal space whose levels lie in an arbitrary universe, to which the bordisms are lifted level by
level. The base space and the bundle of a tangential structure stay small.
-/

universe w

open CategoryTheory HigherCat HigherBord CobordismLurie

namespace StandardForms.AnySize

/-- **The functor category out of the bordisms is a complete Segal space, for targets of any
size.** Let `C` be a symmetric monoidal `(∞, n)`-category, of whatever universe. The functor
category from the lifted framed bordisms to `C` is a complete n-fold Segal space that is
essentially constant and in which all morphisms of every positive dimension are invertible. The
same holds, when `C` has duals, for the functor category from the lifted bordisms with an
`(X, ζ)`-structure, for a small CW complex `X` and a vector bundle `ζ` of rank `n` on it.

Catalogue: qt-thm-w-std-anysize-functor-category-complete

See more: lurie-classification-tft-cobordism-hypothesis p.43
See more: lurie-classification-tft-cobordism-hypothesis p.44
Convention: C is a symmetric monoidal complete n-fold Segal space in any universe, to which the small bordisms are lifted; these are Calaque–Scheimbauer's, not completed; the source writes Bord_n for the completion, which has the same functors into a complete C; no inner product on ζ is asked. -/
theorem functor_category_complete (n : ℕ) :
    (∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n, IsSymmetricMonoidalComplete C →
      IsCompleteNFoldSegal (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C) ∧
        IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C) ∧
        HasInvertibleMorphisms (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C)) ∧
    ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n, IsSymmetricMonoidalComplete C → HasDuals C →
      ∀ {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
        (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
        [∀ x, TopologicalSpace (E x)]
        [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
        [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E],
        IsCompleteNFoldSegal
            (symmMonoidalFun
              (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C) ∧
          IsEssentiallyConstant
            (symmMonoidalFun
              (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C) ∧
          HasInvertibleMorphisms
            (symmMonoidalFun
              (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C) :=
  sorry

end StandardForms.AnySize
