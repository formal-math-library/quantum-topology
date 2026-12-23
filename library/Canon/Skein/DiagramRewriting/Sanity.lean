/-
Tests for the rewriting relation on stated diagrams.
-/
import Canon.Skein.DiagramRewriting
import Canon.Lemmas.Skein.BigonCrossingDiagram
import Canon.Lemmas.Skein.DiagramRewritingExamples
import Canon.Lemmas.Skein.DiagramRewritingSound
import Canon.Lemmas.Skein.ExchangeArcDiagramIsotopy

/-!
# Tests for the rewriting relation on stated diagrams

The rules of the rewriting relation (`Skein.PositiveDiagram.Step`) are applied to diagrams of the
half-plane, of the torus and of the bigon; the relation `→` on the free module
(`Skein.PositiveDiagram.Step.Rewrites`), its reflexive and transitive closure
(`Skein.PositiveDiagram.Step.Descends`) and the equivalence relation that it generates
(`Skein.PositiveDiagram.Equivalent`) are computed on the multiples of these diagrams, and all
four are shown to hold in the stated skein module.

## Main statements

* `step_returnDiagram`, `step_returnDiagram_same`, `step_exchangeDiagram`,
  `step_roundLoopDiagram`, `step_torusCrossingDiagram`: each of the five rules applies to a
  diagram.
* `step_bigonCrossDiagram`, `step_bigonCrossDiagram_smoothings`,
  `step_bigonCrossDiagram_degree`: the crossing rule on two arcs of the bigon with stated ends,
  what its two smoothings are, and that it lowers Lê's degree by two.
* `step_exchangeDiagram_pos_neg`, `step_exchangeLoopDiagram`: a rule applies to a diagram that
  is isotopic to a standard picture without being one.
* `returnDiagram_picture`, `exchangeDiagram_picture`, `roundLoopDiagram_picture`,
  `torusCrossingDiagram_picture`: the points and the ends of the diagrams of these examples.
* `step_returnDiagram_iff`, `step_returnDiagram_same_iff`, `step_roundLoopDiagram_iff`,
  `step_exchangeDiagram_coeff`: over a ring with `3 = 0`, for `r² = -1`, the coefficients of
  the rules are the only possible ones; `exists_ring_step_returnDiagram_iff`: the field with
  nine elements is such a ring.
* `not_step_returnDiagram_zero`, `not_step_empty`, `step_congr_of_isotopic`: the states matter;
  no rule applies to the empty diagram; a rule applies to a diagram up to isotopy.
* `isotopic_refl`, `isotopic_symm`, `isotopicB_of_isotopic`, `mk_eq_mk_empty_iff`,
  `mk_exchangeLoopDiagram_eq`, `mk_returnDiagram_ne`: isotopy of diagrams and their classes.
* `step_crossing_chirality`, `step_crossing_isSkeinTriple`: which of the two smoothings of the
  crossing rule is the `A`-smoothing; the picture of the crossing rule is a skein triple of
  stated tangles.
* `step_sound`, `rewrites_sound`, `descends_sound`, `equivalent_sound`: the four relations hold
  in the stated skein module.
* `rewrites_single_add`, `rewrites_iff_erase`, `rewrites_single_iff`, `not_rewrites_zero`: the
  relation `→` replaces one term with non-zero coefficient and keeps the others.
* `descends_iff_exists_chain`, `descends_le`, `descends_exchangeDiagram`,
  `descends_single_empty_iff`, `descends_iff_eq_of_forall_not_step`: descendants are the ends
  of finite chains; an element to which no rule applies has no descendant but itself.
* `equivalent_iff_eqvGen_rewrites`, `equivalent_iff_forall_equivalence`,
  `equivalent_of_common_descendant`, `equivalent_exchangeDiagram`,
  `equivalent_zero_returnDiagram_same`, `not_equivalent_empty_zero`: the equivalence relation.
* `equivalent_returnDiagram_neg_pos`: Lê's value `-q^(-5/2)` of the trivial arc with the states
  `-`, `+`, by the exchange rule, the loop rule and the arc rule.
-/

namespace Skein.DiagramRewritingSanity

open scoped Manifold ContDiff

open Set Skein.PositiveDiagram

/-! ### The five rules on diagrams of the half-plane, of the torus and of the bigon -/

section Rules

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **The trivial arc rule.**  In the half-plane the standard trivial arc with the state `+` on
its higher and the state `-` on its lower end goes to `r⁻¹` times the empty diagram. -/
theorem step_returnDiagram :
    Step halfPlaneOrientation R r (Class.mk (returnDiagram 1 (-1)))
      (Finsupp.single (Class.mk (PositiveDiagram.empty halfPlaneOrientation))
        ((r⁻¹ : Rˣ) : R)) :=
  Step.arc (D := PositiveDiagram.empty halfPlaneOrientation) (D' := returnDiagram 1 (-1))
    (isDiagramArcUnion_returnTangle 1 (-1))

/-- **The trivial arc rule for equal states.**  In the half-plane the standard trivial arc with
the same state on both ends goes to `0`. -/
theorem step_returnDiagram_same (μ : ℤˣ) :
    Step halfPlaneOrientation R r (Class.mk (returnDiagram μ μ)) 0 :=
  Step.arcSame (D := PositiveDiagram.empty halfPlaneOrientation) (D' := returnDiagram μ μ) μ
    (isDiagramArcUnion_returnTangle μ μ)

/-- **The exchange rule.**  In the half-plane the exchange arc with the state `-` on its higher
and the state `+` on its lower end goes to `r⁴` times the same arc with the two states
exchanged plus `r⁻¹` times the exchange loop. -/
theorem step_exchangeDiagram :
    Step halfPlaneOrientation R r (Class.mk (exchangeDiagram (-1) 1))
      (Finsupp.single (Class.mk (exchangeDiagram 1 (-1))) ((r : R) ^ 4) +
        Finsupp.single (Class.mk exchangeLoopDiagram) ((r⁻¹ : Rˣ) : R)) :=
  Step.exchange (D₁ := exchangeDiagram (-1) 1) (D₂ := exchangeDiagram 1 (-1))
    (D₃ := exchangeLoopDiagram) (isDiagramExchange_exchangeArc (-1) 1)

/-- **The trivial loop rule.**  In the half-plane the round loop goes to `-(r⁴ + r⁻⁴)` times the
empty diagram. -/
theorem step_roundLoopDiagram :
    Step halfPlaneOrientation R r (Class.mk roundLoopDiagram)
      (Finsupp.single (Class.mk (PositiveDiagram.empty halfPlaneOrientation))
        (-((r : R) ^ 4 + ((r⁻¹ : Rˣ) : R) ^ 4))) :=
  Step.loop (D := PositiveDiagram.empty halfPlaneOrientation) (D' := roundLoopDiagram)
    isDiagramLoopUnion_roundLoop

/-- The trivial loop rule applies to the exchange loop as well, which is isotopic to the round
loop: a rule applies to a class of diagrams. -/
theorem step_exchangeLoopDiagram :
    Step halfPlaneOrientation R r (Class.mk exchangeLoopDiagram)
      (Finsupp.single (Class.mk (PositiveDiagram.empty halfPlaneOrientation))
        (-((r : R) ^ 4 + ((r⁻¹ : Rˣ) : R) ^ 4))) := by
  rw [mk_exchangeLoopDiagram]
  exact step_roundLoopDiagram R r

/-- **A rule applies to a diagram that is only isotopic to a standard picture.**  In the
half-plane the exchange arc with the states `+`, `-` is not the standard trivial arc: the two
are different sets of points.  But they are isotopic as diagrams, so they have the same class,
and the exchange arc goes to `r⁻¹` times the empty diagram. -/
theorem step_exchangeDiagram_pos_neg :
    (exchangeDiagram 1 (-1)).1.1.1 ≠ (returnDiagram 1 (-1)).1.1.1 ∧
      Class.mk (exchangeDiagram 1 (-1)) = Class.mk (returnDiagram 1 (-1)) ∧
      Step halfPlaneOrientation R r (Class.mk (exchangeDiagram 1 (-1)))
        (Finsupp.single (Class.mk (PositiveDiagram.empty halfPlaneOrientation))
          ((r⁻¹ : Rˣ) : R)) := by
  refine ⟨exchangeArc_bands_ne_returnTangle_bands _ _ _ _, mk_exchangeDiagram 1 (-1), ?_⟩
  rw [mk_exchangeDiagram]
  exact step_returnDiagram R r

/-- **The crossing rule.**  On the torus the crossing tangle goes to `r²` times its
`A`-smoothing plus `r⁻²` times its `B`-smoothing. -/
theorem step_torusCrossingDiagram :
    Step Surface.torusOrientation R r (Class.mk torusCrossingDiagram)
      (Finsupp.single (Class.mk torusASmoothingDiagram) ((r : R) ^ 2) +
        Finsupp.single (Class.mk torusBSmoothingDiagram) (((r⁻¹ : Rˣ) : R) ^ 2)) :=
  Step.crossing (Dp := torusCrossingDiagram) (DA := torusASmoothingDiagram)
    (DB := torusBSmoothingDiagram) isDiagramCrossing_torus

/-- **The crossing rule on two arcs.**  In the bigon `[0, 1] × ℝ` the diagram
`Bigon.crossDiagram σ` consists of two arcs that join the two edges and cross, one above the
other, with any states `σ` on their four ends.  The lower arc ends over the points `(0, 8)` and
`(1, -8)` at the height `-1` and the upper arc over `(0, -8)` and `(1, 8)` at the height `1`, so
that the heights of the ends increase down the left edge and up the right edge, in the direction
of the boundary.  The crossing rule takes this diagram to `r²` times the diagram
`Bigon.zeroDiagram σ` plus `r⁻²` times the diagram `Bigon.inftyDiagram σ`, its two smoothings,
which consist of two arcs each (`step_bigonCrossDiagram_smoothings`). -/
theorem step_bigonCrossDiagram (σ : Fin 2 → Bool → ℤˣ) :
    Step Bigon.orientation R r (Class.mk (Bigon.crossDiagram σ))
        (Finsupp.single (Class.mk (Bigon.zeroDiagram σ)) ((r : R) ^ 2) +
          Finsupp.single (Class.mk (Bigon.inftyDiagram σ)) (((r⁻¹ : Rˣ) : R) ^ 2)) ∧
      ∀ l q, q ∈ (Bigon.crossDiagram σ).1.1.2 l ↔
        (σ 0 false = l ∧ (q.1.1 : ℝ) = 0 ∧ q.1.2 = 8 ∧ |q.2 - -1| ≤ 1 / 4) ∨
        (σ 0 true = l ∧ (q.1.1 : ℝ) = 1 ∧ q.1.2 = -8 ∧ |q.2 - -1| ≤ 1 / 4) ∨
        (σ 1 false = l ∧ (q.1.1 : ℝ) = 0 ∧ q.1.2 = -8 ∧ |q.2 - 1| ≤ 1 / 4) ∨
        (σ 1 true = l ∧ (q.1.1 : ℝ) = 1 ∧ q.1.2 = 8 ∧ |q.2 - 1| ≤ 1 / 4) :=
  ⟨Step.crossing (Dp := Bigon.crossDiagram σ) (DA := Bigon.zeroDiagram σ)
      (DB := Bigon.inftyDiagram σ) (Bigon.isDiagramCrossing_crossTangle σ),
    Bigon.mem_crossDiagram_ends σ⟩

/-- **The two smoothings of a crossing of two arcs.**  In the crossing of two arcs of the bigon,
the two arcs pass over one point of the strip, at the heights `1` and `-1`.  The diagram that
the crossing rule weights by `r²` has no point over the middle line `x = 1/2` of the strip: each
of its two arcs returns to the edge it starts from.  The diagram weighted by `r⁻²` has no point
over the line `y = 0`: its two arcs run across the strip, one below and one above this line.
The three diagrams have the same ends with the same states. -/
theorem step_bigonCrossDiagram_smoothings (σ : Fin 2 → Bool → ℤˣ) :
    Step Bigon.orientation R r (Class.mk (Bigon.crossDiagram σ))
        (Finsupp.single (Class.mk (Bigon.zeroDiagram σ)) ((r : R) ^ 2) +
          Finsupp.single (Class.mk (Bigon.inftyDiagram σ)) (((r⁻¹ : Rˣ) : R) ^ 2)) ∧
      (Bigon.zeroDiagram σ).1.1.2 = (Bigon.crossDiagram σ).1.1.2 ∧
      (Bigon.inftyDiagram σ).1.1.2 = (Bigon.crossDiagram σ).1.1.2 ∧
      (∃ z, (z, (1 : ℝ)) ∈ (Bigon.crossDiagram σ).1.1.1 ∧
        (z, (0 : ℝ)) ∉ (Bigon.crossDiagram σ).1.1.1 ∧
        (z, (-1 : ℝ)) ∈ (Bigon.crossDiagram σ).1.1.1) ∧
      (∀ q ∈ (Bigon.zeroDiagram σ).1.1.1, (q.1.1 : ℝ) ≠ 1 / 2) ∧
      ∀ q ∈ (Bigon.inftyDiagram σ).1.1.1, q.1.2 ≠ 0 :=
  ⟨(step_bigonCrossDiagram R r σ).1, Bigon.zeroDiagram_ends σ, Bigon.inftyDiagram_ends σ,
    Bigon.exists_mem_crossDiagram σ, fun _ => Bigon.fst_ne_half_of_mem_zeroDiagram σ,
    fun _ => Bigon.snd_ne_zero_of_mem_inftyDiagram σ⟩

/-- **The crossing rule lowers the degree.**  For the crossing of two arcs of the bigon, each of
the two diagrams on the right-hand side of the crossing rule has degree two less than the
crossing: the double point is gone, and the components, the boundary points and the decreasing
pairs of states are the same.  The degree is Lê's: twice the number of double points, plus the
numbers of components, of boundary points and of decreasing pairs. -/
theorem step_bigonCrossDiagram_degree (σ : Fin 2 → Bool → ℤˣ) :
    Step Bigon.orientation R r (Class.mk (Bigon.crossDiagram σ))
        (Finsupp.single (Class.mk (Bigon.zeroDiagram σ)) ((r : R) ^ 2) +
          Finsupp.single (Class.mk (Bigon.inftyDiagram σ)) (((r⁻¹ : Rˣ) : R) ^ 2)) ∧
      (Bigon.crossDiagram σ).degree = (Bigon.zeroDiagram σ).degree + 2 ∧
      (Bigon.crossDiagram σ).degree = (Bigon.inftyDiagram σ).degree + 2 :=
  ⟨(step_bigonCrossDiagram R r σ).1, Bigon.degree_crossDiagram σ⟩

/-! ### What the diagrams of the examples are -/

/-- **The standard trivial arc.**  The diagram `returnDiagram μ ν` of the half-plane `x₀ ≥ 0` is
the vertical band of the points at heights within `1/4` of `(1 - x₁) / 2` over the parabola
`4 x₀ = 1 - x₁²`.  Its ends lie over the boundary points `(0, -1)`, at the heights around `1`
with the state `μ`, and `(0, 1)`, at the heights around `0` with the state `ν`.  The empty
diagram has no point and no end.  With equal states the arc goes to zero. -/
theorem returnDiagram_picture (μ ν : ℤˣ) :
    (returnDiagram μ ν).1.1.1 =
        {p | 4 * p.1.1 0 = 1 - p.1.1 1 ^ 2 ∧ |p.2 - (1 - p.1.1 1) / 2| ≤ 1 / 4} ∧
      (∀ l p, p ∈ (returnDiagram μ ν).1.1.2 l ↔
        (p.1.1 0 = 0 ∧ p.1.1 1 = -1 ∧ |p.2 - 1| ≤ 1 / 4) ∧ μ = l ∨
          (p.1.1 0 = 0 ∧ p.1.1 1 = 1 ∧ |p.2| ≤ 1 / 4) ∧ ν = l) ∧
      (PositiveDiagram.empty halfPlaneOrientation).1.1.1 = ∅ ∧
      (∀ l, (PositiveDiagram.empty halfPlaneOrientation).1.1.2 l = ∅) ∧
      Step halfPlaneOrientation R r (Class.mk (returnDiagram μ μ)) 0 :=
  ⟨returnTangle_bands μ ν, fun l p => mem_returnTangle_ends μ ν l p, rfl, fun _ => rfl,
    step_returnDiagram_same R r μ⟩

/-- **The exchange arc and the exchange loop.**  Over the standard half-disc `[0, 3] × [-3, 3]`
of the half-plane the diagram `exchangeDiagram μ ν` is the two standard strands and the diagram
`exchangeLoopDiagram` is the standard cap; away from the cylinder over the half-disc the two
diagrams coincide.  The ends of the arc lie over the boundary points `(0, -1)`, at the heights
around `1` with the state `μ`, and `(0, 1)`, at the heights around `0` with the state `ν`; the
loop has no end.  The exchange rule takes the arc with the states `-`, `+` to the arc with the
states `+`, `-` and the loop. -/
theorem exchangeDiagram_picture (μ ν : ℤˣ) :
    (exchangeDiagram μ ν).1.1.1 ∩ Prod.fst ⁻¹' standardHalfDisc =
        endStrands ∩ standardHalfBall ∧
      exchangeLoopDiagram.1.1.1 ∩ Prod.fst ⁻¹' standardHalfDisc = endCap ∩ standardHalfBall ∧
      (exchangeDiagram μ ν).1.1.1 \ Prod.fst ⁻¹' standardHalfDisc =
        exchangeLoopDiagram.1.1.1 \ Prod.fst ⁻¹' standardHalfDisc ∧
      (∀ l p, p ∈ (exchangeDiagram μ ν).1.1.2 l ↔
        (p.1.1 0 = 0 ∧ p.1.1 1 = -1 ∧ |p.2 - 1| ≤ 1 / 4) ∧ μ = l ∨
          (p.1.1 0 = 0 ∧ p.1.1 1 = 1 ∧ |p.2| ≤ 1 / 4) ∧ ν = l) ∧
      (∀ l, exchangeLoopDiagram.1.1.2 l = ∅) ∧
      Step halfPlaneOrientation R r (Class.mk (exchangeDiagram (-1) 1))
        (Finsupp.single (Class.mk (exchangeDiagram 1 (-1))) ((r : R) ^ 4) +
          Finsupp.single (Class.mk exchangeLoopDiagram) ((r⁻¹ : Rˣ) : R)) :=
  ⟨exchangeArc_bands_inter_cylinder μ ν, exchangeLoop_bands_inter_cylinder,
    exchangeArc_bands_diff_cylinder μ ν, fun l p => mem_exchangeArc_ends μ ν l p, fun _ => rfl,
    step_exchangeDiagram R r⟩

/-- **The round loop.**  The diagram `roundLoopDiagram` of the half-plane is the vertical ribbon
of the points at heights `|h| ≤ 1/2` over the closed curve of the points `(exp u, v)` with
`u² + v² = 9/4`, which does not meet the boundary; it has no end.  The trivial loop rule applies
to it. -/
theorem roundLoopDiagram_picture :
    roundLoopDiagram.1.1.1 = {q | ∃ u v : ℝ, u * u + v * v = 9 / 4 ∧ q.1.1 0 = Real.exp u ∧
        q.1.1 1 = v ∧ |q.2| ≤ 1 / 2} ∧
      (∀ l, roundLoopDiagram.1.1.2 l = ∅) ∧
      Step halfPlaneOrientation R r (Class.mk roundLoopDiagram)
        (Finsupp.single (Class.mk (PositiveDiagram.empty halfPlaneOrientation))
          (-((r : R) ^ 4 + ((r⁻¹ : Rˣ) : R) ^ 4))) :=
  ⟨roundLoopDiagram_bands, fun _ => rfl, step_roundLoopDiagram R r⟩

/-- The chart of the thickened torus about its base point: the point `(x, y, z)` of `ℝ³` goes
to the point at height `z / 8` over `(exp (2πi x / 8), exp (2πi y / 8))`. -/
noncomputable def torusChart (p : EuclideanSpace ℝ (Fin 3)) : (Circle × Circle) × ℝ :=
  ((Circle.exp (2 * Real.pi * (p 0 / 8)), Circle.exp (2 * Real.pi * (p 1 / 8))), p 2 / 8)

/-- The cylinder of the thickened torus over the image of the square `|x|, |y| ≤ 3` under the
map `(x, y) ↦ (exp (2πi x / 8), exp (2πi y / 8))`, which is injective on this square. -/
def torusCylinder : Set ((Circle × Circle) × ℝ) :=
  {q | ∃ x y : ℝ, |x| ≤ 3 ∧ |y| ≤ 3 ∧
    q.1 = (Circle.exp (2 * Real.pi * (x / 8)), Circle.exp (2 * Real.pi * (y / 8)))}

/-- The cylinder is the cylinder over the image of the standard disc under the chart of the
torus. -/
theorem torusCylinder_eq :
    torusCylinder = Prod.fst ⁻¹' (RibbonGrid.torusDisc '' {x | ∀ k, |x k| ≤ 3}) := by
  ext q
  constructor
  · rintro ⟨x, y, hx, hy, e⟩
    refine ⟨!₂[x, y], fun k => ?_, e.symm⟩
    fin_cases k
    · exact hx
    · exact hy
  · rintro ⟨x, hx, e⟩
    exact ⟨x 0, x 1, hx 0, hx 1, e.symm⟩

/-- **The crossing tangle of the torus and its two smoothings.**  Seen through the chart
`(x, y, z) ↦ (exp (2πi x / 8), exp (2πi y / 8), z / 8)`, over the square `|x|, |y| ≤ 3` the
diagram `torusCrossingDiagram` is the standard crossing of two ribbons, the diagram
`torusASmoothingDiagram` its `A`-smoothing and the diagram `torusBSmoothingDiagram` its
`B`-smoothing; away from the cylinder over the square the three diagrams coincide.  The crossing
rule takes the first to `r²` times the second plus `r⁻²` times the third. -/
theorem torusCrossingDiagram_picture :
    torusCrossingDiagram.1.1.1 ∩ torusCylinder = torusChart '' (ribbonCrossing ∩ standardBall) ∧
      torusASmoothingDiagram.1.1.1 ∩ torusCylinder =
        torusChart '' (ribbonASmoothing ∩ standardBall) ∧
      torusBSmoothingDiagram.1.1.1 ∩ torusCylinder =
        torusChart '' (ribbonBSmoothing ∩ standardBall) ∧
      torusCrossingDiagram.1.1.1 \ torusCylinder = torusASmoothingDiagram.1.1.1 \ torusCylinder ∧
      torusCrossingDiagram.1.1.1 \ torusCylinder = torusBSmoothingDiagram.1.1.1 \ torusCylinder ∧
      Step Surface.torusOrientation R r (Class.mk torusCrossingDiagram)
        (Finsupp.single (Class.mk torusASmoothingDiagram) ((r : R) ^ 2) +
          Finsupp.single (Class.mk torusBSmoothingDiagram) (((r⁻¹ : Rˣ) : R) ^ 2)) := by
  rw [torusCylinder_eq]
  exact ⟨RibbonGrid.plus_torusCover_inter_cylinder ℤˣ,
    RibbonGrid.zero_torusCover_inter_cylinder ℤˣ, RibbonGrid.infty_torusCover_inter_cylinder ℤˣ,
    RibbonGrid.plus_diff_zero_torusCover_cylinder ℤˣ,
    RibbonGrid.plus_diff_infty_torusCover_cylinder ℤˣ, step_torusCrossingDiagram R r⟩

/-- **The chirality of the crossing rule.**  On the torus the crossing tangle goes to `r²` times
its `A`-smoothing plus `r⁻²` times its `B`-smoothing, and the three are the images of the
standard pictures.  In the standard crossing the upper ribbon runs over the first coordinate
axis, at the height `1` over the origin, and the lower ribbon over the second coordinate axis,
at the height `-1` over the origin.  The standard `A`-smoothing lies over the quadrants
`x y ≤ 0` and passes over the point `(1/2, -1/2)`; the standard `B`-smoothing lies over the
quadrants `x y ≥ 0` and passes over the point `(1/2, 1/2)`.  So the smoothing with the
coefficient `r²` joins each end of the upper strand to the end of the lower strand that comes
next clockwise, seen from above. -/
theorem step_crossing_chirality :
    Step Surface.torusOrientation R r (Class.mk torusCrossingDiagram)
        (Finsupp.single (Class.mk torusASmoothingDiagram) ((r : R) ^ 2) +
          Finsupp.single (Class.mk torusBSmoothingDiagram) (((r⁻¹ : Rˣ) : R) ^ 2)) ∧
      (∀ t s : ℝ, overRibbon (t, s) 0 = t ∧ overRibbon (t, s) 1 = 0 ∧
        overRibbon (0, s) 2 = 1 + s / 4) ∧
      (∀ t s : ℝ, underRibbon (t, s) 0 = 0 ∧ underRibbon (t, s) 1 = t ∧
        underRibbon (0, s) 2 = -1 + s / 4) ∧
      (∀ p ∈ ribbonASmoothing, p 0 * p 1 ≤ 0) ∧
      (!₂[1 / 2, -1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∈ ribbonASmoothing ∧
      (∀ p ∈ ribbonBSmoothing, 0 ≤ p 0 * p 1) ∧
      (!₂[1 / 2, 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∈ ribbonBSmoothing := by
  have h0 : smoothAbs 0 = 1 := by
    unfold smoothAbs
    rw [Real.smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  have hsq : ∀ a b : ℝ, |a| ≤ |b| → a * a ≤ b * b := fun a b hab => by
    rw [← abs_mul_abs_self a, ← abs_mul_abs_self b]
    exact mul_self_le_mul_self (abs_nonneg a) hab
  refine ⟨step_torusCrossingDiagram R r, fun t s => ⟨rfl, rfl, ?_⟩, fun t s => ⟨rfl, rfl, ?_⟩,
    fun p hp => ?_, ⟨by simp, ?_⟩, fun p hp => ?_, ⟨by simp, ?_⟩⟩
  · simp [overRibbon, hill_zero]
  · simp [underRibbon, hill_zero]
  · have h1 := hsq _ _ ((abs_le_smoothAbs (p 0 + p 1)).trans_eq hp.2.symm)
    nlinarith
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [h0]
  · have h1 := hsq _ _ ((abs_le_smoothAbs (p 1 - p 0)).trans_eq hp.2.symm)
    nlinarith
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [h0]

variable {R r}

/-- **The coefficient of the trivial arc rule is forced.**  Over a ring with `3 = 0`, for
`r² = -1`, the standard trivial arc with the states `+`, `-` goes to `c` times the empty
diagram only for `c = r⁻¹`. -/
theorem step_returnDiagram_iff (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) (c : R) :
    Step halfPlaneOrientation R r (Class.mk (returnDiagram 1 (-1)))
        (Finsupp.single (Class.mk (PositiveDiagram.empty halfPlaneOrientation)) c) ↔
      c = ((r⁻¹ : Rˣ) : R) := by
  constructor
  · intro h
    have h1 := h.toSkein_eq
    rw [toSkein_single, one_smul, toSkein_single_empty] at h1
    exact (StatedSkein.eq_of_smul_mk_eq_smul_mk h3 hr _ (fun _ => rfl)
      ((StatedSkein.mk_returnTangle_pos_neg R r).symm.trans h1)).symm
  · rintro rfl
    exact step_returnDiagram R r

/-- **The ring of these tests exists.**  The field with nine elements is a non-trivial
commutative ring with `3 = 0` that has a unit `r` with `r² = -1`; over it the standard trivial
arc with the states `+`, `-` goes to `r⁻¹` times the empty diagram and to no other multiple of
it.  So the tests over a ring with `3 = 0`, for `r² = -1`, are not empty. -/
theorem exists_ring_step_returnDiagram_iff :
    ∃ (R : Type) (_ : CommRing R) (r : Rˣ), Nontrivial R ∧ (3 : R) = 0 ∧ (r : R) ^ 2 = -1 ∧
      ∀ c : R, Step halfPlaneOrientation R r (Class.mk (returnDiagram 1 (-1)))
        (Finsupp.single (Class.mk (PositiveDiagram.empty halfPlaneOrientation)) c) ↔
          c = ((r⁻¹ : Rˣ) : R) :=
  ⟨F9, inferInstance, F9.i, inferInstance, F9.three_eq_zero, F9.i_sq,
    step_returnDiagram_iff F9.three_eq_zero F9.i_sq⟩

/-- **A trivial arc with equal states goes to zero only.**  Over a ring with `3 = 0`, for
`r² = -1`, the standard trivial arc with the same state on both ends goes to `c` times the
empty diagram only for `c = 0`. -/
theorem step_returnDiagram_same_iff (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) (μ : ℤˣ)
    (c : R) :
    Step halfPlaneOrientation R r (Class.mk (returnDiagram μ μ))
        (Finsupp.single (Class.mk (PositiveDiagram.empty halfPlaneOrientation)) c) ↔ c = 0 := by
  constructor
  · intro h
    have h1 := h.toSkein_eq
    rw [toSkein_single, one_smul, toSkein_single_empty] at h1
    have h2 : (0 : R) • StatedSkein.mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ) =
        c • StatedSkein.mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ) := by
      rw [zero_smul, ← h1]
      exact (StatedSkein.mk_returnTangle_eq_zero R r μ).symm
    exact (StatedSkein.eq_of_smul_mk_eq_smul_mk h3 hr _ (fun _ => rfl) h2).symm
  · rintro rfl
    rw [Finsupp.single_zero]
    exact step_returnDiagram_same R r μ

/-- **The states matter.**  Over a non-trivial ring with `3 = 0`, for `r² = -1`, the standard
trivial arc with the states `+`, `-` does not go to zero, as the arcs with equal states do. -/
theorem not_step_returnDiagram_zero [Nontrivial R] (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) :
    ¬ Step halfPlaneOrientation R r (Class.mk (returnDiagram 1 (-1))) 0 := by
  intro h
  rw [← Finsupp.single_zero (Class.mk (PositiveDiagram.empty halfPlaneOrientation)),
    step_returnDiagram_iff h3 hr] at h
  exact Units.ne_zero _ h.symm

/-- **The coefficient of the trivial loop rule is forced.**  Over a ring with `3 = 0`, for
`r² = -1`, the round loop goes to `c` times the empty diagram only for `c = -(r⁴ + r⁻⁴)`. -/
theorem step_roundLoopDiagram_iff (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) (c : R) :
    Step halfPlaneOrientation R r (Class.mk roundLoopDiagram)
        (Finsupp.single (Class.mk (PositiveDiagram.empty halfPlaneOrientation)) c) ↔
      c = -((r : R) ^ 4 + ((r⁻¹ : Rˣ) : R) ^ 4) := by
  constructor
  · intro h
    have h1 := h.toSkein_eq
    rw [toSkein_single, one_smul, toSkein_single_empty] at h1
    exact (StatedSkein.eq_of_smul_mk_eq_smul_mk h3 hr _ (fun _ => rfl)
      ((StatedSkein.mk_roundLoop R r).symm.trans h1)).symm
  · rintro rfl
    exact step_roundLoopDiagram R r

/-- **The coefficients of the exchange rule are tied to the states.**  Over a ring with
`3 = 0`, for `r² = -1`, if the exchange arc with the state `μ` on its higher and the state `ν`
on its lower end goes to `a` times the arc with the two states exchanged plus `b` times the
exchange loop, then `b = r⁻¹ (ν - μ) (1 + a)`; for `μ = -`, `ν = +` and `a = r⁴ = 1` this is
`b = r⁻¹`. -/
theorem step_exchangeDiagram_coeff (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) (μ ν : ℤˣ)
    (a b : R)
    (h : Step halfPlaneOrientation R r (Class.mk (exchangeDiagram μ ν))
      (Finsupp.single (Class.mk (exchangeDiagram ν μ)) a +
        Finsupp.single (Class.mk exchangeLoopDiagram) b)) :
    b = ((r⁻¹ : Rˣ) : R) * (((ν : ℤ) : R) - ((μ : ℤ) : R)) * (1 + a) := by
  have h1 := h.toSkein_eq
  rw [toSkein_single, one_smul, map_add, toSkein_single, toSkein_single] at h1
  exact StatedSkein.eq_of_mk_exchangeArc_eq h3 hr μ ν (exchangeLoop ℤˣ) (fun _ => rfl) h1

end Rules

/-! ### Isotopy of diagrams -/

section Isotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S}

/-- Every diagram is isotopic to itself. -/
theorem isotopic_refl (D : PositiveDiagram o) : D.Isotopic D :=
  Isotopic.refl D

/-- Isotopy of diagrams is symmetric. -/
theorem isotopic_symm {D D' : PositiveDiagram o} (h : D.Isotopic D') : D'.Isotopic D :=
  h.symm

/-- Isotopic diagrams have isotopic tangles. -/
theorem isotopicB_of_isotopic {D D' : PositiveDiagram o} (h : D.Isotopic D') :
    D.1.IsotopicB D'.1 :=
  h.isotopicB

/-- Only the empty diagram is in the class of the empty diagram. -/
theorem mk_eq_mk_empty_iff {D : PositiveDiagram o} :
    Class.mk D = Class.mk (PositiveDiagram.empty o) ↔ D.1.1.1 = ∅ :=
  Class.mk_eq_mk_empty_iff

/-- In the half-plane the exchange loop and the round loop are isotopic diagrams, so they have
the same class. -/
theorem mk_exchangeLoopDiagram_eq : Class.mk exchangeLoopDiagram = Class.mk roundLoopDiagram :=
  mk_exchangeLoopDiagram

/-- The class of a diagram remembers the states of its ends: in the half-plane the standard
trivial arc with the states `+`, `-` is not in the class of a standard trivial arc with equal
states. -/
theorem mk_returnDiagram_ne (μ : ℤˣ) :
    Class.mk (returnDiagram 1 (-1)) ≠ Class.mk (returnDiagram μ μ) := by
  intro h
  have h1 := (eq_or_eq_of_mk_returnDiagram_eq h 1).1 (Or.inl rfl)
  have h2 := (eq_or_eq_of_mk_returnDiagram_eq h (-1)).1 (Or.inr rfl)
  rw [or_self] at h1 h2
  rw [h1] at h2
  exact absurd h2 (by decide)

end Isotopy

/-! ### The rules on an arbitrary surface -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {r : Rˣ}

/-- **No rule applies to the empty diagram.** -/
theorem not_step_empty (x : Class o →₀ R) :
    ¬ Step o R r (Class.mk (PositiveDiagram.empty o)) x :=
  Skein.PositiveDiagram.not_step_empty x

/-- **A rule applies to a diagram up to isotopy.** -/
theorem step_congr_of_isotopic {D D' : PositiveDiagram o} (h : D.Isotopic D')
    (x : Class o →₀ R) : Step o R r (Class.mk D) x ↔ Step o R r (Class.mk D') x := by
  have e : Class.mk D = Class.mk D' := Quot.sound h
  rw [e]

section Sound

variable [FiniteDimensional ℝ E]

/-- **The crossing rule is the skein relation of stated tangles.**  Diagrams whose tangles
differ by the skein relation in a disc of the surface form a skein triple of stated tangles of
the thickened surface, and the diagram with the crossing goes to `r²` times the second diagram
plus `r⁻²` times the third. -/
theorem step_crossing_isSkeinTriple {Dp DA DB : PositiveDiagram o}
    (h : StatedTangle.IsDiagramCrossing o Dp.1 DA.1 DB.1) :
    StatedTangle.IsSkeinTriple o Dp.1 DA.1 DB.1 ∧
      Step o R r (Class.mk Dp) (Finsupp.single (Class.mk DA) ((r : R) ^ 2) +
        Finsupp.single (Class.mk DB) (((r⁻¹ : Rˣ) : R) ^ 2)) :=
  ⟨h.isSkeinTriple, Step.crossing h⟩

/-- **Every rule is a relation of the stated skein module.**  If `D → x`, then every function
`w` from the classes of diagrams to the stated skein module which sends the class of a diagram
to the class of its tangle takes the value `Σ cᵢ w(Dᵢ)` at `D`, for `x = Σ cᵢ Dᵢ`. -/
theorem step_sound {D : Class o} {x : Class o →₀ R} (h : Step o R r D x)
    (w : Class o → StatedSkein o R r)
    (hw : ∀ D₀ : PositiveDiagram o, w (Class.mk D₀) = StatedSkein.mk o R r D₀.1) :
    w D = Finsupp.linearCombination R w x := by
  rw [linearCombination_eq_toSkein hw, ← h.toSkein_eq]
  obtain ⟨D₀, rfl⟩ := Quot.exists_rep D
  exact (hw D₀).trans ((toSkein_single R r D₀ 1).trans (one_smul R _)).symm

/-- **The relation `→` holds in the stated skein module.** -/
theorem rewrites_sound {x y : Class o →₀ R} (h : Step.Rewrites o R r x y)
    (w : Class o → StatedSkein o R r)
    (hw : ∀ D₀ : PositiveDiagram o, w (Class.mk D₀) = StatedSkein.mk o R r D₀.1) :
    Finsupp.linearCombination R w x = Finsupp.linearCombination R w y := by
  rw [linearCombination_eq_toSkein hw]
  exact h.toSkein_eq

/-- **An element and its descendants have the same image in the stated skein module.** -/
theorem descends_sound {x y : Class o →₀ R} (h : Step.Descends o R r x y)
    (w : Class o → StatedSkein o R r)
    (hw : ∀ D₀ : PositiveDiagram o, w (Class.mk D₀) = StatedSkein.mk o R r D₀.1) :
    Finsupp.linearCombination R w x = Finsupp.linearCombination R w y := by
  rw [linearCombination_eq_toSkein hw]
  exact h.toSkein_eq

/-- **Equivalent elements have the same image in the stated skein module**: the map from the
free module on the classes of diagrams to the stated skein module factors through the quotient
by `∼`. -/
theorem equivalent_sound {x y : Class o →₀ R} (h : Equivalent o R r x y)
    (w : Class o → StatedSkein o R r)
    (hw : ∀ D₀ : PositiveDiagram o, w (Class.mk D₀) = StatedSkein.mk o R r D₀.1) :
    Finsupp.linearCombination R w x = Finsupp.linearCombination R w y := by
  rw [linearCombination_eq_toSkein hw]
  exact h.toSkein_eq

end Sound

/-! ### The relation `→` on the free module -/

/-- **One term is replaced and the others are kept.**  If `D → x` and `a ≠ 0`, and `D` does not
occur in `z`, then `a D + z → a x + z`. -/
theorem rewrites_single_add {D : Class o} {x z : Class o →₀ R} {a : R} (h : Step o R r D x)
    (ha : a ≠ 0) (hz : z D = 0) :
    Step.Rewrites o R r (Finsupp.single D a + z) (a • x + z) := by
  have e : (Finsupp.single D a + z) D = a := by
    rw [Finsupp.add_apply, Finsupp.single_eq_same, hz, add_zero]
  refine ⟨D, x, h, ?_, ?_⟩
  · rw [Finsupp.mem_support_iff, e]
    exact ha
  · rw [e]
    abel

/-- **The relation `→` in terms of the expansion in the basis**: `x → y` exactly when some class
`D` with a non-zero coefficient `c` in `x` and some `x'` with `D → x'` are such that `y` is the
sum of the other terms of `x` and of `c x'`. -/
theorem rewrites_iff_erase (x y : Class o →₀ R) :
    Step.Rewrites o R r x y ↔
      ∃ D x', Step o R r D x' ∧ x D ≠ 0 ∧ y = Finsupp.erase D x + x D • x' := by
  have e : ∀ D, Finsupp.erase D x = x - Finsupp.single D (x D) := fun D => by
    rw [eq_sub_iff_add_eq, add_comm, Finsupp.single_add_erase]
  constructor
  · rintro ⟨D, x', h, hD, rfl⟩
    exact ⟨D, x', h, Finsupp.mem_support_iff.1 hD, by rw [e]⟩
  · rintro ⟨D, x', h, hD, rfl⟩
    exact ⟨D, x', h, Finsupp.mem_support_iff.2 hD, by rw [e]⟩

/-- **The relation `→` on the multiples of one class**: `c D → y` exactly when `c ≠ 0` and
`y = c x` for some `x` with `D → x`. -/
theorem rewrites_single_iff {D : Class o} {c : R} {y : Class o →₀ R} :
    Step.Rewrites o R r (Finsupp.single D c) y ↔ c ≠ 0 ∧ ∃ x, Step o R r D x ∧ y = c • x :=
  Skein.PositiveDiagram.rewrites_single_iff

/-- **Nothing is rewritten in the zero element.** -/
theorem not_rewrites_zero (y : Class o →₀ R) : ¬ Step.Rewrites o R r 0 y :=
  Skein.PositiveDiagram.not_rewrites_zero y

/-- **A multiple of the empty diagram is not rewritten.** -/
theorem not_rewrites_single_empty (c : R) (y : Class o →₀ R) :
    ¬ Step.Rewrites o R r (Finsupp.single (Class.mk (PositiveDiagram.empty o)) c) y :=
  Skein.PositiveDiagram.not_rewrites_single_empty c y

/-! ### Descendants -/

/-- The relation `→⋆` is reflexive. -/
theorem descends_refl (x : Class o →₀ R) : Step.Descends o R r x x :=
  Relation.ReflTransGen.refl

/-- The relation `→⋆` contains `→`. -/
theorem descends_of_rewrites {x y : Class o →₀ R} (h : Step.Rewrites o R r x y) :
    Step.Descends o R r x y :=
  Relation.ReflTransGen.single h

/-- The relation `→⋆` is transitive. -/
theorem descends_trans {x y z : Class o →₀ R} (h : Step.Descends o R r x y)
    (h' : Step.Descends o R r y z) : Step.Descends o R r x z :=
  Relation.ReflTransGen.trans h h'

/-- **Descendants are the ends of finite chains of rule applications.**  `x →⋆ y` exactly when
there are a number `k` and elements `z₀ = x`, `z₁`, …, `zₖ = y` such that, for all `i < k`, the
element `zᵢ₊₁` arises from `zᵢ` by replacing a class `D` with a non-zero coefficient by an
element `x'` with `D → x'`; for `k = 0` this is `x = y`. -/
theorem descends_iff_exists_chain (x y : Class o →₀ R) :
    Step.Descends o R r x y ↔ ∃ (k : ℕ) (z : ℕ → Class o →₀ R), z 0 = x ∧ z k = y ∧
      ∀ i < k, ∃ D x', Step o R r D x' ∧ z i D ≠ 0 ∧
        z (i + 1) = Finsupp.erase D (z i) + z i D • x' := by
  simp only [← rewrites_iff_erase]
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, fun _ => x, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | @tail b c _ hbc ih =>
      obtain ⟨k, z, h0, hk, hz⟩ := ih
      refine ⟨k + 1, Function.update z (k + 1) c, ?_, ?_, fun i hi => ?_⟩
      · rw [Function.update_of_ne (by omega), h0]
      · rw [Function.update_self]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hz i hi
        · rw [Function.update_of_ne (by omega), Function.update_self, hk]
          exact hbc
  · rintro ⟨k, z, rfl, rfl, hz⟩
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      exact Relation.ReflTransGen.tail (ih fun i hi => hz i (by omega)) (hz k (by omega))

/-- **The relation `→⋆` is the smallest reflexive and transitive relation containing `→`.** -/
theorem descends_le (ρ : (Class o →₀ R) → (Class o →₀ R) → Prop) (hrefl : ∀ x, ρ x x)
    (htrans : ∀ x y z, ρ x y → ρ y z → ρ x z) (hρ : ∀ x y, Step.Rewrites o R r x y → ρ x y)
    {x y : Class o →₀ R} (h : Step.Descends o R r x y) : ρ x y := by
  induction h with
  | refl => exact hrefl x
  | tail _ hbc ih => exact htrans _ _ _ ih (hρ _ _ hbc)

/-- **Zero has no descendant but itself.** -/
theorem descends_zero_iff (y : Class o →₀ R) : Step.Descends o R r 0 y ↔ y = 0 := by
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_head h with e | ⟨z, hz, -⟩
    · exact e.symm
    · exact absurd hz (Skein.PositiveDiagram.not_rewrites_zero z)
  · rintro rfl
    exact Relation.ReflTransGen.refl

/-- **A multiple of the empty diagram has no descendant but itself.** -/
theorem descends_single_empty_iff (c : R) (y : Class o →₀ R) :
    Step.Descends o R r (Finsupp.single (Class.mk (PositiveDiagram.empty o)) c) y ↔
      y = Finsupp.single (Class.mk (PositiveDiagram.empty o)) c :=
  Skein.PositiveDiagram.descends_single_empty_iff c y

/-- **An element none of whose diagrams is the left-hand side of a rule has no descendant but
itself.**  If no rule applies to any class of diagrams that occurs in `x`, then `x →⋆ y` exactly
when `y = x`; in particular `x →⋆ x`. -/
theorem descends_iff_eq_of_forall_not_step {x : Class o →₀ R}
    (hx : ∀ D ∈ x.support, ∀ z, ¬ Step o R r D z) (y : Class o →₀ R) :
    Step.Descends o R r x y ↔ y = x := by
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_head h with e | ⟨-, ⟨D, z, hstep, hD, -⟩, -⟩
    · exact e.symm
    · exact absurd hstep (hx D hD z)
  · rintro rfl
    exact Relation.ReflTransGen.refl

/-! ### The equivalence relation -/

/-- The relation `∼` is reflexive. -/
theorem equivalent_refl (x : Class o →₀ R) : Equivalent o R r x x :=
  Relation.EqvGen.refl x

/-- The relation `∼` is symmetric. -/
theorem equivalent_symm {x y : Class o →₀ R} (h : Equivalent o R r x y) :
    Equivalent o R r y x :=
  Relation.EqvGen.symm x y h

/-- The relation `∼` is transitive. -/
theorem equivalent_trans {x y z : Class o →₀ R} (h : Equivalent o R r x y)
    (h' : Equivalent o R r y z) : Equivalent o R r x z :=
  Relation.EqvGen.trans x y z h h'

/-- The relation `∼` contains `→⋆`, so it contains `→`. -/
theorem equivalent_of_descends {x y : Class o →₀ R} (h : Step.Descends o R r x y) :
    Equivalent o R r x y :=
  Relation.EqvGen.rel _ _ h

/-- **The relation `∼` is the equivalence relation generated by `→`**, as in the source: the
equivalence relation generated by `→⋆`, by which it is defined, is the one generated by `→`. -/
theorem equivalent_iff_eqvGen_rewrites (x y : Class o →₀ R) :
    Equivalent o R r x y ↔ Relation.EqvGen (Step.Rewrites o R r) x y := by
  constructor
  · intro h
    induction h with
    | rel _ _ h =>
      induction h with
      | refl => exact Relation.EqvGen.refl _
      | tail _ hbc ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hbc)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · intro h
    induction h with
    | rel _ _ h => exact Relation.EqvGen.rel _ _ (Relation.ReflTransGen.single h)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- **Two elements with a common descendant are equivalent.** -/
theorem equivalent_of_common_descendant {x y z : Class o →₀ R} (h : Step.Descends o R r x z)
    (h' : Step.Descends o R r y z) : Equivalent o R r x y :=
  equivalent_trans (equivalent_of_descends h) (equivalent_symm (equivalent_of_descends h'))

/-- **The relation `∼` is the smallest equivalence relation containing `→`**: two elements are
equivalent exactly when every equivalence relation that contains `→` relates them. -/
theorem equivalent_iff_forall_equivalence (x y : Class o →₀ R) :
    Equivalent o R r x y ↔
      ∀ ρ : (Class o →₀ R) → (Class o →₀ R) → Prop, Equivalence ρ →
        (∀ x y, Step.Rewrites o R r x y → ρ x y) → ρ x y := by
  constructor
  · intro h ρ hρ hsub
    induction h with
    | rel _ _ h => exact descends_le ρ hρ.refl (fun _ _ _ => hρ.trans) hsub h
    | refl _ => exact hρ.refl _
    | symm _ _ _ ih => exact hρ.symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact hρ.trans ih1 ih2
  · intro h
    exact h _ (Relation.EqvGen.is_equivalence _) fun _ _ h =>
      Relation.EqvGen.rel _ _ (Relation.ReflTransGen.single h)

end General

/-! ### Chains and equivalences of diagrams of the half-plane -/

section HalfPlane

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- **A term with non-zero coefficient is replaced, the other term is kept.**  In the half-plane,
for `a ≠ 0`, the sum of `a` times the standard trivial arc with the states `+`, `-` and of `b`
times the empty diagram is rewritten to `a r⁻¹ + b` times the empty diagram. -/
theorem rewrites_returnDiagram_add_empty {a : R} (ha : a ≠ 0) (b : R) :
    Step.Rewrites halfPlaneOrientation R r
      (Finsupp.single (Class.mk (returnDiagram 1 (-1))) a +
        Finsupp.single (Class.mk (PositiveDiagram.empty halfPlaneOrientation)) b)
      (Finsupp.single (Class.mk (PositiveDiagram.empty halfPlaneOrientation))
        (a * ((r⁻¹ : Rˣ) : R) + b)) := by
  have h := rewrites_single_add (step_returnDiagram R r) ha
    (z := Finsupp.single (Class.mk (PositiveDiagram.empty halfPlaneOrientation)) b)
    (Finsupp.single_eq_of_ne (mk_returnDiagram_ne_mk_empty 1 (-1)))
  rwa [Finsupp.smul_single, smul_eq_mul, ← Finsupp.single_add] at h

/-- **A chain of two steps.**  In the half-plane the exchange arc with the state `-` on its
higher and the state `+` on its lower end has the descendant `r⁴` times the arc with the two
states exchanged plus `-r⁻¹ (r⁴ + r⁻⁴)` times the empty diagram: first the states are exchanged,
then the loop is removed. -/
theorem descends_exchangeDiagram [Nontrivial R] :
    Step.Descends halfPlaneOrientation R r (Finsupp.single (Class.mk (exchangeDiagram (-1) 1)) 1)
      (Finsupp.single (Class.mk (exchangeDiagram 1 (-1))) ((r : R) ^ 4) +
        Finsupp.single (Class.mk (PositiveDiagram.empty halfPlaneOrientation))
          (((r⁻¹ : Rˣ) : R) * -((r : R) ^ 4 + ((r⁻¹ : Rˣ) : R) ^ 4))) := by
  have h1 : Step.Rewrites halfPlaneOrientation R r
      (Finsupp.single (Class.mk (exchangeDiagram (-1) 1)) 1)
      (Finsupp.single (Class.mk (exchangeDiagram 1 (-1))) ((r : R) ^ 4) +
        Finsupp.single (Class.mk exchangeLoopDiagram) ((r⁻¹ : Rˣ) : R)) :=
    (step_exchangeDiagram R r).rewrites_single
  have h2 := rewrites_single_add (step_roundLoopDiagram R r) (a := ((r⁻¹ : Rˣ) : R))
    (Units.ne_zero _) (z := Finsupp.single (Class.mk (exchangeDiagram 1 (-1))) ((r : R) ^ 4))
    (Finsupp.single_eq_of_ne (mk_exchangeDiagram_ne_mk_roundLoopDiagram 1 (-1)).symm)
  rw [Finsupp.smul_single, smul_eq_mul, ← mk_exchangeLoopDiagram] at h2
  refine Relation.ReflTransGen.tail (Relation.ReflTransGen.single h1) ?_
  rw [add_comm (Finsupp.single (Class.mk (exchangeDiagram 1 (-1))) _),
    add_comm (Finsupp.single (Class.mk (exchangeDiagram 1 (-1))) _)]
  exact h2

/-- **Two equivalent combinations of diagrams.**  In the half-plane the exchange arc with the
state `-` on its higher and the state `+` on its lower end is equivalent to `r⁴` times the arc
with the two states exchanged plus `-r⁻¹ (r⁴ + r⁻⁴)` times the empty diagram, which is its
descendant by a chain of two steps. -/
theorem equivalent_exchangeDiagram [Nontrivial R] :
    Equivalent halfPlaneOrientation R r (Finsupp.single (Class.mk (exchangeDiagram (-1) 1)) 1)
      (Finsupp.single (Class.mk (exchangeDiagram 1 (-1))) ((r : R) ^ 4) +
        Finsupp.single (Class.mk (PositiveDiagram.empty halfPlaneOrientation))
          (((r⁻¹ : Rˣ) : R) * -((r : R) ^ 4 + ((r⁻¹ : Rˣ) : R) ^ 4))) :=
  equivalent_of_descends descends_exchangeDiagram

/-- **The value of the trivial arc with the states `-`, `+`.**  In the half-plane the standard
trivial arc with the state `-` on its higher and the state `+` on its lower end has the
descendant `-r⁻⁵` times the empty diagram, so it is equivalent to it, over every ring and for
every `r`: the arc is isotopic to the exchange arc; its states are exchanged, the loop is
removed, and the arc with the states `+`, `-`, isotopic to the standard trivial arc, is
removed.  With `q = r²` this is `q² q^(-1/2) - q^(-1/2) (q² + q⁻²) = -q^(-5/2)`. -/
theorem equivalent_returnDiagram_neg_pos [Nontrivial R] :
    Step.Descends halfPlaneOrientation R r (Finsupp.single (Class.mk (returnDiagram (-1) 1)) 1)
        (Finsupp.single (Class.mk (PositiveDiagram.empty halfPlaneOrientation))
          (-((r⁻¹ : Rˣ) : R) ^ 5)) ∧
      Equivalent halfPlaneOrientation R r (Finsupp.single (Class.mk (returnDiagram (-1) 1)) 1)
        (Finsupp.single (Class.mk (PositiveDiagram.empty halfPlaneOrientation))
          (-((r⁻¹ : Rˣ) : R) ^ 5)) := by
  have h : Step.Descends halfPlaneOrientation R r
      (Finsupp.single (Class.mk (returnDiagram (-1) 1)) 1)
      (Finsupp.single (Class.mk (PositiveDiagram.empty halfPlaneOrientation))
        (-((r⁻¹ : Rˣ) : R) ^ 5)) := by
    rw [← mk_exchangeDiagram]
    refine Relation.ReflTransGen.tail descends_exchangeDiagram ?_
    have h4 : (r : R) ^ 4 ≠ 0 := by
      rw [← Units.val_pow_eq_pow_val]
      exact Units.ne_zero _
    have h3 := rewrites_single_add (step_returnDiagram R r) (a := (r : R) ^ 4) h4
      (z := Finsupp.single (Class.mk (PositiveDiagram.empty halfPlaneOrientation))
        (((r⁻¹ : Rˣ) : R) * -((r : R) ^ 4 + ((r⁻¹ : Rˣ) : R) ^ 4)))
      (Finsupp.single_eq_of_ne (mk_returnDiagram_ne_mk_empty 1 (-1)))
    rw [Finsupp.smul_single, smul_eq_mul, ← Finsupp.single_add, ← mk_exchangeDiagram] at h3
    have e : (r : R) ^ 4 * ((r⁻¹ : Rˣ) : R) +
        ((r⁻¹ : Rˣ) : R) * -((r : R) ^ 4 + ((r⁻¹ : Rˣ) : R) ^ 4) = -((r⁻¹ : Rˣ) : R) ^ 5 := by
      ring
    rwa [e] at h3
  exact ⟨h, equivalent_of_descends h⟩

/-- **The relation `→⋆` has a direction.**  The standard trivial arc with the states `+`, `-`
has the descendant `r⁻¹` times the empty diagram, but no multiple of the empty diagram has the
arc as a descendant. -/
theorem descends_returnDiagram [Nontrivial R] :
    Step.Descends halfPlaneOrientation R r (Finsupp.single (Class.mk (returnDiagram 1 (-1))) 1)
        (Finsupp.single (Class.mk (PositiveDiagram.empty halfPlaneOrientation))
          ((r⁻¹ : Rˣ) : R)) ∧
      ∀ c : R, ¬ Step.Descends halfPlaneOrientation R r
        (Finsupp.single (Class.mk (PositiveDiagram.empty halfPlaneOrientation)) c)
        (Finsupp.single (Class.mk (returnDiagram 1 (-1))) 1) := by
  refine ⟨Relation.ReflTransGen.single (step_returnDiagram R r).rewrites_single, fun c h => ?_⟩
  have e := congrArg
    (fun x : Class halfPlaneOrientation →₀ R => x (Class.mk (returnDiagram 1 (-1))))
    ((Skein.PositiveDiagram.descends_single_empty_iff c _).1 h)
  simp only [Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (mk_returnDiagram_ne_mk_empty 1 (-1))] at e
  exact one_ne_zero e

/-- **Equivalent elements need not be descendants of each other.**  In the half-plane the
standard trivial arc with the same state on both ends is equivalent to `0`, it has the
descendant `0`, and it is not a descendant of `0`. -/
theorem equivalent_zero_returnDiagram_same [Nontrivial R] (μ : ℤˣ) :
    Equivalent halfPlaneOrientation R r 0 (Finsupp.single (Class.mk (returnDiagram μ μ)) 1) ∧
      Step.Descends halfPlaneOrientation R r (Finsupp.single (Class.mk (returnDiagram μ μ)) 1) 0 ∧
      ¬ Step.Descends halfPlaneOrientation R r 0
        (Finsupp.single (Class.mk (returnDiagram μ μ)) 1) := by
  have h : Step.Rewrites halfPlaneOrientation R r (Finsupp.single (Class.mk (returnDiagram μ μ)) 1)
      0 := (step_returnDiagram_same R r μ).rewrites_single
  refine ⟨Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Relation.ReflTransGen.single h)),
    Relation.ReflTransGen.single h, fun h' => ?_⟩
  have e := congrArg (fun x : Class halfPlaneOrientation →₀ R => x (Class.mk (returnDiagram μ μ)))
    ((descends_zero_iff _).1 h')
  simp only [Finsupp.single_eq_same, Finsupp.zero_apply] at e
  exact one_ne_zero e

/-- **The empty diagram is not equivalent to zero** over a non-trivial ring with `3 = 0`, for
`r² = -1`: the relation `∼` does not relate everything. -/
theorem not_equivalent_empty_zero [Nontrivial R] (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) :
    ¬ Equivalent halfPlaneOrientation R r
      (Finsupp.single (Class.mk (PositiveDiagram.empty halfPlaneOrientation)) 1) 0 := by
  intro h
  have h1 := h.toSkein_eq
  rw [toSkein_single_empty, map_zero, one_smul] at h1
  exact StatedSkein.mk_ne_zero_of_ends_eq_empty h3 hr _ (fun _ => rfl) h1

end HalfPlane

end Skein.DiagramRewritingSanity
