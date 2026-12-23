/-
Trivial links of Euclidean 3-space.
-/
import Canon.Knot.Standard

/-!
# Trivial links

A link is trivial if it can be moved to a union of disjoint circles in one plane.

## Main definition

* `Published3.IsUnlink L`: the link `L` of `ℝ³` is trivial.
-/

open scoped Manifold

namespace Published3

/-- A link in `ℝ³` is *trivial*, or an *unlink*, if it is isotopic to a union of disjoint circles
in one plane.  All such unions with `n` circles are isotopic to each other; the one that the
definition names is `Knot.trivialLink n`.

See more: ldh-homfly-polynomial-links p.6
See more: cdm-vassiliev-book p.20
Convention: the components are numbered and oriented as those of `Knot.trivialLink n`, which makes no difference, as a trivial link stays trivial when its components are renumbered or reversed; the link without components is trivial. -/
def IsUnlink {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  L.IsotopicB (Knot.trivialLink n)

end Published3
