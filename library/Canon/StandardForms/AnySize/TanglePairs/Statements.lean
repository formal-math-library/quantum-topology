import Canon.HigherCat.Adjoints
import Canon.StandardForms.AnySize.TanglePairs

/-!
# The tangle hypothesis for all functors, for targets of any size

The functors from the delooped framed tangles to an `(∞, m + k)`-category with adjoints are
classified by their value at the distinguished object and by their value at the point, an `m`-fold
endomorphism of the first one.  The target lies in any universe, to which the small tangles are
lifted.
-/

universe w

open CategoryTheory HigherCat HigherTangle FurtherTheorems.TangleHypothesis

namespace StandardForms.AnySize

/-- **The tangle hypothesis for all functors out of the delooped tangles, for targets of any size**
(Lurie, Theorem 4.4.7).

Let `0 ≤ k ≤ n`, write `n = m + k`, and let `C` be an `(∞, n)`-category with adjoints, in an
arbitrary universe.  The framed `k`-dimensional tangles in `ℝ^m × ℝ^k` are small, and their `m`-fold
delooping `B^m Tang_{k,n}` is lifted to this universe level by level.  Consider the
`(∞, n)`-category of all functors from it to `C`.

* It is an `∞`-groupoid if `C` is one.
* It classifies the pairs `(1, η)` of an object `1` of `C` and an object `η` of `Ω^m C`, for every
  `C`.  The map that evaluates a functor `Z` at the distinguished object of `B^m Tang_{k,n}`, and
  `Ω^m Z` at the point `{0}` of `ℝ^m`, is a weak homotopy equivalence from the space of objects of
  the category of functors to the space of pairs.

The first part is false for every other `C`: the constant functors make `C` a retract of the
`(∞, n)`-category of all functors.

Catalogue: qt-thm-w-std-anysize-all-tangle-functors

See more: lurie-classification-tft-cobordism-hypothesis p.107

Convention: that Fun is an ∞-groupoid is stated under the hypothesis that C is one; without it this is false, as Fun contains C as the constant functors, a retract; the objects of Fun classify the pairs for every C; m = n - k; the tangles are lifted, not completed, the functors to a complete C being the same. -/
theorem all_tangle_functors (m k : ℕ)
    (C : NUpleSimplicialSpace.{w} (m + k)) (hC : IsCompleteNFoldSegal C) (hA : HasAdjoints C) :
    (IsEssentiallyConstant C →
        IsEssentiallyConstant (functorCategory (Tang 0 m k ⋙ SSet.uliftFunctor.{w, 0}) C)) ∧
      IsWeakEquivalence (liftedEvPair m k C) :=
  sorry

end StandardForms.AnySize
