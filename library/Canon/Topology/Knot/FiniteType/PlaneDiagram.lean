import Canon.Topology.Knot.Khovanov.Diagram

/-!
# Finite type invariants given on plane diagrams

A knot invariant with values in an abelian group is of finite type of degree at most `n` when
its alternating sum over the `2 ^ (n + 1)` ways of switching `n + 1` crossings of a knot diagram
vanishes, for every diagram and every choice of the crossings.

## Main definitions

* `Khovanov.PlaneDiagram.IsSwitchAt`: one diagram is another with some crossings switched.
* `Khovanov.PlaneDiagram.IsFiniteType`: a function on plane diagrams is a finite type
  (Vassiliev) invariant of degree at most `n`.
-/

namespace Khovanov.PlaneDiagram

/-- `D'` is `D` with the crossings lying over the points of `X` switched: the two diagrams have
the same number of components and the same projection to the plane, with the same
parametrisations, and at each crossing of `D`, over the plane point `x`, the over and under
branches are exchanged when `x ∈ X` and kept when `x ∉ X`. Points of `X` that are not crossings
of `D` play no part. -/
def IsSwitchAt (D : PlaneDiagram) (X : Set (ℝ × ℝ)) (D' : PlaneDiagram) : Prop :=
  ∃ h : D.n = D'.n, (∀ i t, (D'.toFun (Fin.cast h i) t).1 = (D.toFun i t).1) ∧
    ∀ i p j q, (D.toFun i p).1 = (D.toFun j q).1 → D.toFun i p ≠ D.toFun j q →
      ((D'.toFun (Fin.cast h j) q).2 < (D'.toFun (Fin.cast h i) p).2 ↔
        ((D.toFun j q).2 < (D.toFun i p).2 ↔ (D.toFun i p).1 ∉ X))

/-- The function `ν`, given on plane diagrams with values in the abelian group `G`, is a
*finite type (Vassiliev) invariant of degree `≤ n`*. First, `ν` is a function of the isotopy type
of the knot that a diagram presents: on diagrams with one component it is unchanged by isotopies
of diagrams and by Reidemeister moves. Second, for every knot diagram `D`, every set `S` of
`n + 1` crossings of `D`, and diagrams `E σ`, one for each subset `σ` of `S`, where `E σ` is `D`
with exactly the crossings in `σ` switched, the alternating sum `∑_{σ ⊆ S} (-1)^{|σ|} ν (E σ)`
vanishes.

See more: goussarov-polyak-viro-virtual p.8
Convention: a knot diagram is a plane diagram with one component, and nothing is asked of `ν` on diagrams with another number of components; the `n + 1` crossing points are distinct and are given as a finite set `S`, and the tuples `σ ∈ {0, 1}^{n+1}` of the source are the subsets of `S`; a function on isotopy types of knots is given as a function on diagrams that takes equal values on diagrams related by a diagram isotopy or a Reidemeister move. -/
def IsFiniteType {G : Type*} [AddCommGroup G] (ν : PlaneDiagram → G) (n : ℕ) : Prop :=
  (∀ D D' : PlaneDiagram, D.n = 1 → D.Isotopic D' → ν D = ν D') ∧
  (∀ D D' : PlaneDiagram, D.n = 1 → D.ReidemeisterMove D' → ν D = ν D') ∧
  ∀ (D : PlaneDiagram) (S : Finset (ℝ × ℝ)) (E : Finset (ℝ × ℝ) → PlaneDiagram), D.n = 1 →
    (↑S : Set (ℝ × ℝ)) ⊆ D.crossings → S.card = n + 1 →
      (∀ σ ∈ S.powerset, D.IsSwitchAt ↑σ (E σ)) →
        ∑ σ ∈ S.powerset, ((-1 : ℤ) ^ σ.card) • ν (E σ) = 0

end Khovanov.PlaneDiagram
