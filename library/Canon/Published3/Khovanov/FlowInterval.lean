/-
The intervals of the Khovanov flow category over the faces of the cube of smoothings.
-/
import Canon.Khovanov.Basic
import Canon.Khovanov.Ladybug

/-!
# Intervals of the Khovanov flow category

The Khovanov flow category of a link diagram has the Khovanov generators as its objects.  Over a
two-dimensional face of the cube of smoothings its spaces of morphisms are disjoint unions of
intervals.  The ends of the intervals are chains of three generators, which run along one of the
two sides of the face.

## Main definition

* `Published3.IsFlowInterval D s a b w x y z`: the chain through `x` on one side of the face and
  the chain through `y` on the other side are the two ends of one interval.
-/

namespace Published3

open Diagram KhovanovB

/-- The chains `w ≺ x ≺ z` and `w ≺ y ≺ z` of Khovanov generators are **the two ends of one
interval** of the space of morphisms from `z` to `w` in the Khovanov flow category.

The generator `w` is a labelling of the circles of the state `s`; `x` and `y` label the circles of
the states in which the smoothing at the crossing `a`, or at the crossing `b`, is changed, and `z`
lies over the state in which both are changed.  In a chain every generator occurs in the Khovanov
differential of the one before it.  When the crossings form a ladybug configuration there can be
two chains on each side; then `x` and `y` have to give equal labels to every two circles that the
ladybug matching matches.

See more: lipshitz-sarkar-khovanov-homotopy-type p.41
See more: lipshitz-sarkar-khovanov-homotopy-type p.42
Convention: the resolution configuration is cut out of the diagram code by s and the crossings a, b, so circles away from them are allowed; the ladybug matching is the one made with the right pair. -/
def IsFlowInterval (D : PD) (s : D.State) (a b : D.Crossing) (w : D.Circle s → Bool)
    (x : D.Circle (Function.update s a true) → Bool)
    (y : D.Circle (Function.update s b true) → Bool) (z : EnhancedState D) : Prop :=
  a ≠ b ∧
    (differentialCoeff D ⟨_, x⟩ ⟨s, w⟩ ≠ 0 ∧ differentialCoeff D z ⟨_, x⟩ ≠ 0) ∧
    (differentialCoeff D ⟨_, y⟩ ⟨s, w⟩ ≠ 0 ∧ differentialCoeff D z ⟨_, y⟩ ≠ 0) ∧
    (IsLadybug D s a b → ∀ Z₁ Z₂, LadybugMatched D s a b Z₁ Z₂ → x Z₁ = y Z₂)

end Published3
