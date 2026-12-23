import Canon.Bordism.Higher.Framed
import Canon.Bordism.Higher.Structured
import Canon.CobordismLurie.Completion
import Canon.CobordismLurie.FunctorMaps
import Canon.HigherCat.GammaComplete
import Canon.StandardForms.AnySize.GammaMap
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# Completing the bordisms does not change the functor category, for targets of any size

The bordisms and their completions are small; a complete target may lie in any universe, to which
both are lifted, with the map between them. Functors into such a target do not see the completion,
at every level of the functor category.
-/

universe w

open CategoryTheory Bundle HigherCat HigherBord CobordismLurie

namespace StandardForms.AnySize

/-- **Completing the bordisms does not change the functor category, for targets of any size.** Let
`n ≥ 1` and let `A` be the uncompleted `Γ`-object of framed bordisms (first claim), or of
`(X, E)`-bordisms for a CW complex `X` with a vector bundle `E` of rank `n` (second claim). There
are a `Γ`-object `B` and a map `k : A ⟶ B` exhibiting it as a completion of `A`; and for every such
`B` and `k`, `B` is a symmetric monoidal `(∞, n)`-category and, for every symmetric monoidal
`(∞, n)`-category `C` of whatever universe, composition with the lift of `k` to that universe is a
weak homotopy equivalence `Fun⊗(B, C) ⟶ Fun⊗(A, C)` at every level.

Catalogue: qt-thm-w-std-anysize-completion-functor-category

See more: lurie-classification-tft-cobordism-hypothesis p.37
See more: lurie-classification-tft-cobordism-hypothesis p.36
Convention: symmetric monoidal (∞,n)-categories are symmetric monoidal complete n-fold Segal spaces; the bordisms and their completions are small and are lifted to the universe of C, level by level; the bundle carries no inner product and its model fibre is the standard n-dimensional space. -/
theorem completion_functor_category (n : ℕ) (hn : 1 ≤ n) :
    ((∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : PBordFrGamma n n ⟶ B),
        IsCompletionOfGamma k) ∧
      ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : PBordFrGamma n n ⟶ B),
        IsCompletionOfGamma k →
          IsSymmetricMonoidalComplete B ∧
            ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n, IsSymmetricMonoidalComplete C →
              ∀ K, IsWeakEquivalence ((funPrecomp (liftGammaMap.{w} k) C).app K)) ∧
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
      (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
      [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
      [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E],
      (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
          (k : PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n ⟶ B), IsCompletionOfGamma k) ∧
        ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
          (k : PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n ⟶ B), IsCompletionOfGamma k →
            IsSymmetricMonoidalComplete B ∧
              ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n, IsSymmetricMonoidalComplete C →
                ∀ K, IsWeakEquivalence ((funPrecomp (liftGammaMap.{w} k) C).app K) :=
  sorry

end StandardForms.AnySize
