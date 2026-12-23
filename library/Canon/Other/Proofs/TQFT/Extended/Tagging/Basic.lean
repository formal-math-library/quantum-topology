import Canon.Other.Proofs.TQFT.Extended.SubmanifoldChart

/-!
# Taggings

A tagging of `V` in `V'` is a pair of smooth maps of `V` into disjoint open sets of `V'`, each with
a smooth left inverse.

## Main definitions

* `SignedSubmanifold.Tagging V V'`: two tags with disjoint open targets.
-/

open Set

noncomputable section

namespace Canon.SignedSubmanifold

/-- A tagging of `V` in `V'`: two maps of `V` into disjoint open sets of `V'`, each smooth with a
smooth left inverse.

-/
structure Tagging (V V' : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
    [NormedSpace ℝ V'] where
  /-- The tag of the first summand. -/
  left : Retractable V V'
  /-- The tag of the second summand. -/
  right : Retractable V V'
  source_left : left.source = univ
  source_right : right.source = univ
  disjoint : Disjoint left.target right.target

end Canon.SignedSubmanifold
