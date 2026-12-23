/-
The isomorphism between the Khovanov chain groups of two codes of one link diagram.
-/
import Canon.Khovanov.Basic
import Canon.Lemmas.Diagram.Iso
import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Change of the order of the crossings in the Khovanov complex

The signs of the edges of the cube of smoothings depend on the order of the crossings, so two
codes of one diagram have different Khovanov differentials.  They are related by an isomorphism of
complexes that keeps every enhanced state up to a sign, the sign of the permutation by which the
two orders of its `1`-smoothed crossings differ.  This file defines that map for a relabelling of
codes (`Diagram.PD.IsIsoVia`).  That it is an isomorphism of complexes is proved in
`Canon.Lemmas.Links.Khovanov.Relabelling`.

## Main definition

* `Published.Khovanov.relabelChains R h`: the map between the chain groups.
-/

namespace Published.Khovanov

open Diagram KhovanovB

universe u

variable {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}

/-- The enhanced state of `D'` that a relabelling from `D` to `D'` makes of an enhanced state `x`
of `D`: the crossing `e c` is smoothed as `x` smooths `c`, the circle through the image of a dart
`d` has the label of the circle through `d`, and every component without crossings keeps its
label. -/
def mapState (h : D.IsIsoVia D' e r) (x : EnhancedState D) : EnhancedState D' where
  state c := x.state (e.symm c)
  label
    | .inl d => x.label (D.dartCircle x.state (h.dartEquiv.symm d.1))
    | .inr l => x.label (D.loopCircle x.state (Fin.cast h.loops_eq.symm l))

/-- The sign of the permutation by which the orders of the `1`-smoothed crossings of a state `s`
in `D` and in `D'` differ, for a bijection `e` of the crossings: `-1` to the number of pairs of
`1`-smoothed crossings that `e` puts in the opposite order. -/
def orderSign (e : D.Crossing ≃ D'.Crossing) (s : D.State) : ℤ :=
  (-1) ^ (Finset.univ.filter fun p : D.Crossing × D.Crossing =>
    p.1 < p.2 ∧ s p.1 = true ∧ s p.2 = true ∧ e p.2 < e p.1).card

/-- The natural map between the chain groups of the Khovanov brackets of two codes `D` and `D'` of
one diagram, for a relabelling from `D` to `D'`.  It sends an enhanced state `x` of `D` to `ε x'`,
where `x'` is the enhanced state of `D'` that corresponds to `x`, and `ε` is the sign of the
permutation by which the orders of the `1`-smoothed crossings of `x` in `D` and in `D'` differ.  So
the coefficient of `x'` in the image of a chain `f` is `ε` times the coefficient of `x` in `f`.

See more: aps-categorification-kauffman-bracket p.13
Convention: the order of the crossings is part of the code of a diagram, so two orders of the crossings are two codes that differ by a relabelling; the negative markers of an enhanced state are its 1-smoothings. -/
def relabelChains (R : Type u) [CommRing R] (h : D.IsIsoVia D' e r) :
    (EnhancedState D → R) →ₗ[R] (EnhancedState D' → R) where
  toFun f x' := (orderSign e (mapState h.symm x').state : R) * f (mapState h.symm x')
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

end Published.Khovanov
