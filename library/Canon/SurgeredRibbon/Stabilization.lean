/-
Balanced stabilization of extended surgered ribbon graphs, after Walker, On Witten's 3-manifold
invariants.
-/
import Canon.SurgeredRibbon.Basic
import Canon.SurgeredRibbon.RoundBand

/-!
# Balanced stabilization of extended surgered ribbon graphs

A balanced stabilization inserts into an extended surgered ribbon graph two new surgery ribbons
whose cores are unknots, which form an unlink split from everything else, one with framing `1`
and the other with framing `-1`.  A balanced destabilization removes such a pair.

In a suitable representative the two new ribbons are round: they are the round ribbons
`RibbonGraphB.roundBand` with framing numbers `1` and `-1`, inside two disjoint closed cubes that
meet neither the graph nor the other surgery ribbons.

## Main definitions

* `RibbonGraphB.ESRG.IsBalancedStabilization.OfRep`: two round ribbons with framing numbers
  `1` and `-1` inserted into a ribbon diagram with surgery ribbons.
* `RibbonGraphB.ESRG.IsBalancedStabilization`: balanced stabilization and destabilization of
  extended surgered ribbon graphs.
-/

open CategoryTheory MonoidalCategory Set

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {P : Set C}

/-- The ribbon diagram with surgery ribbons `R'` is obtained from `R` by inserting two round
surgery ribbons with framing numbers `1` and `-1`, split from each other and from `R`.

The two diagrams have the same graph. There are two closed cubes inside the open cube, with
centres `q`, `q'` and half sides `ρ`, `ρ'` (the closed balls of the maximum norm), which have no
point in common and contain no point of the graph and no point of a surgery ribbon of `R`, such
that the surgery ribbons of `R'` are those of `R`, the round ribbon of centre `q` and radius `ρ`
with framing number `1`, and the round ribbon of centre `q'` and radius `ρ'` with framing
number `-1`. Each of the two round ribbons lies in its cube. -/
def ESRG.IsBalancedStabilization.OfRep (R R' : ESRG.Rep P A B) : Prop :=
  R'.graph = R.graph ∧ ∃ (q q' : ℝ × ℝ × ℝ) (ρ ρ' : ℝ), 0 < ρ ∧ 0 < ρ' ∧
    Metric.closedBall q ρ ⊆ openCube ∧ Metric.closedBall q' ρ' ⊆ openCube ∧
    Disjoint (Metric.closedBall q ρ) (Metric.closedBall q' ρ') ∧
    Disjoint (Metric.closedBall q ρ ∪ Metric.closedBall q' ρ')
      (R.graph.support ∪ (fun z => z.1) '' R.ribbons) ∧
    R'.ribbons = R.ribbons ∪ roundBand q ρ 1 ∪ roundBand q' ρ' (-1)

/-- The extended surgered ribbon graph `t'` is a balanced stabilization of the extended surgered
ribbon graph `t`, and `t` is a balanced destabilization of `t'`: `t'` is `t` with two new
surgery ribbons inserted, whose cores are unknots that form a two-component unlink, split from
all the other components of `t`, one of them with framing `1` and the other with
framing `-1`.

Some ribbon diagram with surgery ribbons that represents `t'` is obtained from one that
represents `t` by inserting two round surgery ribbons with framing numbers `1` and `-1`, in two
disjoint closed cubes that meet neither the graph nor the surgery ribbons of the latter, as in
`RibbonGraphB.ESRG.IsBalancedStabilization.OfRep`.

See more: standard textbooks
Convention: one relation for both operations, `t'` a stabilization of `t` and `t` a destabilization of `t'`; in some representative the two new ribbons are round circles in planes of constant first coordinate, in disjoint cubes missing the rest, with framings turning once in the positive and negative sense. -/
def ESRG.IsBalancedStabilization (t t' : ESRG P A B) : Prop :=
  ∃ R R' : ESRG.Rep P A B, ESRG.IsBalancedStabilization.OfRep R R' ∧
    @Eq (ESRG P A B) (Quot.mk _ R) t ∧ @Eq (ESRG P A B) (Quot.mk _ R') t'

end RibbonGraphB
