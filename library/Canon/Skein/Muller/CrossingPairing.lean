/-
The crossing pairing of two curves of a marked surface, after Muller.
-/
import Canon.Skein.Muller.QuantumBracelet

/-!
# The crossing pairing of two curves

Two arcs of a marked surface that do not cross may still share marked end points, and there
their classes in the skein algebra of Muller do not commute.  The defect is measured by an
integer, the pairing `Λ` of the two curves: every pair of an end of the first curve and an end
of the second curve at one marked point counts `1` if the end of the first curve lies clockwise
to the end of the second, and `-1` if the end of the second curve lies clockwise to the end of
the first.  For two such arcs `x` and `y` the classes satisfy `x * y = q ^ Λ • (y * x)`.

Curves are given by parametrisations over `[0, 1]`, as for the quantum bracelets
(`Skein.MullerSkein.IsQuantumBracelet`).  The order of two ends around a point extends the
comparison `Skein.MullerSkein.IsQuantumBracelet.IsClockwiseAt` used there, which is meant for
curves with interiors in the interior of the surface, to ends that run along the boundary in
opposite directions, as two neighbouring boundary arcs do.

## Main definitions

* `Skein.MullerSkein.crossingPairing.IsClockwiseEnd o p a b`: the end `a` lies clockwise to the
  end `b` at the point `p`.
* `Skein.MullerSkein.crossingPairing.endSign o p a b`: the sign of a pair of ends at the point
  `p`.
* `Skein.MullerSkein.crossingPairing o P x y`: the crossing pairing `Λ` of the curves `x` and
  `y` of the surface with the marked points `P`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.MullerSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] (o : Manifold.Orientation I S) (P : Set S)

/-- Of two curves `a` and `b` that leave the point `p` at the parameter `0`, the end `a` lies
*clockwise to* the end `b` at `p`: on every small circle round `p` of the chart at `p`, for the
vectors `u` and `u'` from `p` to the point of `a` and to the point of `b`, either `(u, u')` is a
positively oriented basis, or `u'` is opposite to `u` and the surface, in the chart, lies on the
side of their common line to which `u` turns counterclockwise: some point `z` of the image of the
model makes a positively oriented basis `(u, z - p)`, and none a positively oriented basis
`(u', z - p)`.

The second alternative is only possible at a boundary point.  It orders two ends that run along
the boundary in opposite directions, as do the ends of two neighbouring boundary arcs. -/
def crossingPairing.IsClockwiseEnd (p : S) (a b : ℝ → S) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Set.Ioo 0 ε, ∀ s' ∈ Set.Ioo 0 ε,
    ‖extChartAt I p (a s) - extChartAt I p p‖ =
        ‖extChartAt I p (b s') - extChartAt I p p‖ →
      IsQuantumBracelet.IsPositivePair (o.toFun p) (extChartAt I p (a s) - extChartAt I p p)
          (extChartAt I p (b s') - extChartAt I p p) ∨
        (extChartAt I p (b s') - extChartAt I p p = -(extChartAt I p (a s) - extChartAt I p p) ∧
          (∃ z ∈ Set.range I, IsQuantumBracelet.IsPositivePair (o.toFun p)
            (extChartAt I p (a s) - extChartAt I p p) (z - extChartAt I p p)) ∧
          ∀ z ∈ Set.range I, ¬ IsQuantumBracelet.IsPositivePair (o.toFun p)
            (extChartAt I p (b s') - extChartAt I p p) (z - extChartAt I p p))

open Classical in
/-- The *sign of a pair of ends* at the point `p` of the oriented surface, for two curves `a`
and `b` that leave `p` at the parameter `0`: it is `1` if `a` lies clockwise to `b` at `p`, and
`-1` if `b` lies clockwise to `a`.  In the remaining case it is `0`; this is the case of a
curve and itself, and it does not arise for two curves that meet only at `p` and leave it with
a non-zero velocity. -/
def crossingPairing.endSign (p : S) (a b : ℝ → S) : ℤ :=
  if crossingPairing.IsClockwiseEnd o p a b then 1
  else if crossingPairing.IsClockwiseEnd o p b a then -1 else 0

open Classical in
/-- The *crossing pairing* `Λ` of two curves `x` and `y` of the oriented surface `S` with the
marked points `P`, both parametrised over `[0, 1]`: the sum, over the ends of `x` and the ends
of `y`, of the signs of the pairs of ends,

`Λ = ∑ c (a, b)`, the sum over the ends `a` of `x` and the ends `b` of `y`,

where `c (a, b) = 1` if the two ends are at one point and `a` lies clockwise to `b` there,
`c (a, b) = -1` if they are at one point and `b` lies clockwise to `a`, and `c (a, b) = 0` if
they are at different points or are the same end.  The ends of a curve are its two germs at the
end points `x 0` and `x 1` that are marked points: the curve run from its start, and the curve
run backwards from its end.  So an arc between marked points has two ends, and a loop, which
passes through no marked point, has none: the pairing with a loop is `0`.

For two arcs `x` and `y` that meet only at marked points, the classes in the skein algebra of
Muller satisfy `x * y = q ^ Λ • (y * x)`.

See more: standard textbooks
Convention: P is the marked set; an end is a parameter 0 or 1 sent into P: loops, which avoid P, have none and give 0; counterclockwise is positive; clockwise is read on small chart circles at the common point; for maps outside the source's domain (simple multicurves on oriented surfaces) values are defaults. -/
def crossingPairing (x y : ℝ → S) : ℤ :=
  ∑ i : Bool, ∑ j : Bool,
    if IsQuantumBracelet.endGerm x i 0 ∈ P ∧
        IsQuantumBracelet.endGerm x i 0 = IsQuantumBracelet.endGerm y j 0 then
      crossingPairing.endSign o (IsQuantumBracelet.endGerm x i 0)
        (IsQuantumBracelet.endGerm x i) (IsQuantumBracelet.endGerm y j)
    else 0

end Skein.MullerSkein
