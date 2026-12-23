/-
Trefoil knots made of six straight sticks.
-/
import Canon.Knot.Ambient
import Canon.Knot.Polygonal
import Canon.Knot.Standard

/-!
# Stick trefoils

Six straight sticks, glued end to end, are enough to build a trefoil knot in space.

## Main definitions

* `Published3.IsStickTrefoil v`: the closed hexagon with the vertices `v 0, …, v 5` is a trefoil.
-/

namespace Published3

/-- The six points `v 0, …, v 5` of `ℝ³` are the successive vertices of a **stick trefoil**: the
closed hexagon with these vertices passes through no point twice, and some homeomorphism of `ℝ³`
carries it to the trefoil knot.

Original citation: Adams, The Knot Book.
See more: Calvo, Geometric knot spaces and polygonal isotopy, arXiv:math/9904037, Section 1, Theorem
1(ii)
Convention: the sticks are the segments between successive vertices and that from `v 5` to `v 0`; the homeomorphism may reverse the orientation of `ℝ³`, so that both trefoils, left-handed and right-handed, are admitted. -/
def IsStickTrefoil (v : Fin 6 → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Set.InjOn (Knot.polygonPath v) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) ∧
    Knot.CoarseEquivalent (Knot.polygonPath v '' (Set.univ ×ˢ Set.Ico (0 : ℝ) 1))
      Knot.leftTrefoil.carrier

end Published3
