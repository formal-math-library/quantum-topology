/-
Tests of the Jones slopes of a knot in 3-space.
-/
import Canon.Slope.KnotJonesSlope
import Canon.Slope.JonesSlope
import Canon.Knot.Standard
import Canon.Knot.FigureEight
import Canon.Diagram.Adequate
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.Knot.TwistKnotPlats
import Canon.Lemmas.LinkPoly.ColoredJonesInvariance
import Canon.Lemmas.Slope.AdequateSlopes
import Canon.Lemmas.Slope.ClusterSlopes

/-!
# Tests of the Jones slopes of a knot

The set `js_K` does not depend on the diagram from which the coloured Jones polynomials are
computed, every knot has a diagram, and isotopic knots have the same set.  Membership is spelled
out with `ε` and infinitely many indices.  The set is the set of halves of the Jones slopes
`Slope.jonesSlopes` of a diagram, which are taken with the factor `4` and the colour `n`.  For a
knot with a `B`-adequate diagram the only Jones slope is the number of positive crossings; the
values for the unknot, the two trefoils and the figure-eight knot follow.
-/

namespace Knot.KnotJonesSlope.Sanity

open Filter Topology Diagram LinkPoly
open scoped Manifold

variable {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-! ### The diagram -/

/-- Every knot in 3-space has a diagram, so the set `js_K` is computed from at least one
sequence. -/
theorem exists_isDiagramOf (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (D : PD) (o : D.Orientation), D.IsDiagramOf o K := by
  obtain ⟨P, hP⟩ := K.exists_isDiagramOf
  obtain ⟨D, o, hD⟩ := PD.exists_presents P
  exact ⟨D, o, P, hD, hP⟩

/-- The reduced coloured Jones polynomials of two diagrams of one knot are equal. -/
theorem coloredJonesRatio_eq_of_isDiagramOf {D D' : PD} {o : D.Orientation}
    {o' : D'.Orientation} (hD : D.IsDiagramOf o K) (hD' : D'.IsDiagramOf o' K) (n : ℕ) :
    coloredJonesRatio D' o' n = coloredJonesRatio D o n := by
  unfold coloredJonesRatio
  rw [coloredJones_eq_of_isDiagramOfSphere (Knot.Link.IsotopicB.refl _) hD'.toSphere
    hD.toSphere n]

/-- The set `js_K` does not depend on the diagram: it is the set of cluster points of the
sequence `2 δ(n + 1) / n²` computed from any one diagram of `K`. -/
theorem jonesSlopes_eq_of_isDiagramOf {D : PD} {o : D.Orientation} (hD : D.IsDiagramOf o K) :
    jonesSlopes K = {x | MapClusterPt x atTop fun n : ℕ =>
      2 * ((maxQDegree (coloredJonesRatio D o (n + 1)) : ℚ) : ℝ) / (n : ℝ) ^ 2} := by
  ext x
  constructor
  · rintro ⟨D', o', hD', hx⟩
    simp only [coloredJonesRatio_eq_of_isDiagramOf hD hD'] at hx
    exact hx
  · intro hx
    exact ⟨D, o, hD, hx⟩

/-- Isotopic knots have the same Jones slopes. -/
theorem jonesSlopes_eq_of_isotopic (h : K.IsotopicB K') : jonesSlopes K = jonesSlopes K' := by
  obtain ⟨D, o, hD⟩ := exists_isDiagramOf K
  rw [jonesSlopes_eq_of_isDiagramOf hD, jonesSlopes_eq_of_isDiagramOf (hD.of_isotopic h)]

/-! ### Cluster points -/

/-- A real number `x` is a Jones slope of `K` exactly when, for every `ε > 0`, the inequality
`|x - x_n| < ε` holds for infinitely many `n`, where `x_n = 2 δ(n + 1) / n²` is computed from a
diagram of `K`. -/
theorem mem_jonesSlopes_iff_infinite {D : PD} {o : D.Orientation} (hD : D.IsDiagramOf o K)
    (x : ℝ) :
    x ∈ jonesSlopes K ↔ ∀ ε > 0, {n : ℕ | |x - 2 *
      ((maxQDegree (coloredJonesRatio D o (n + 1)) : ℚ) : ℝ) / (n : ℝ) ^ 2| < ε}.Infinite := by
  rw [jonesSlopes_eq_of_isDiagramOf hD]
  change MapClusterPt x atTop _ ↔ _
  rw [mapClusterPt_iff_frequently]
  constructor
  · intro h ε hε
    rw [← Nat.frequently_atTop_iff_infinite]
    refine (h (Metric.ball x ε) (Metric.ball_mem_nhds x hε)).mono fun n hn => ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hn
    exact hn
  · intro h s hs
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hs
    refine (Nat.frequently_atTop_iff_infinite.2 (h ε hε)).mono fun n hn => hsub ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
    exact hn

/-- Link with `Slope.jonesSlopes`, the Jones slopes of a diagram taken with the factor `4` and
with the dimension as colour: a real number `x` is a Jones slope of `K` exactly when `2 x` is a
Jones slope of a diagram of `K` in that sense. -/
theorem mem_jonesSlopes_iff_two_mul_mem {D : PD} {o : D.Orientation} (hD : D.IsDiagramOf o K)
    (x : ℝ) : x ∈ jonesSlopes K ↔ 2 * x ∈ Slope.jonesSlopes D o := by
  rw [jonesSlopes_eq_of_isDiagramOf hD]
  exact Slope.mem_clusterSlopes_iff_garoufalidis
    (fun n => ((maxQDegree (coloredJonesRatio D o n) : ℚ) : ℝ)) x

/-- The set `js_K` is the set of halves of the Jones slopes of a diagram of `K`. -/
theorem jonesSlopes_eq_image {D : PD} {o : D.Orientation} (hD : D.IsDiagramOf o K) :
    jonesSlopes K = (fun y : ℝ => y / 2) '' Slope.jonesSlopes D o := by
  ext x
  rw [mem_jonesSlopes_iff_two_mul_mem hD]
  constructor
  · intro h
    exact ⟨2 * x, h, by ring⟩
  · rintro ⟨y, hy, rfl⟩
    rw [show 2 * (y / 2) = y by ring]
    exact hy

/-- Taking the dimension `n` of the representation as the index, instead of `n + 1`, gives the
same set: the cluster points of `2 δ(n) / n²`. -/
theorem jonesSlopes_eq_of_isDiagramOf_dimension {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOf o K) :
    jonesSlopes K = {x | MapClusterPt x atTop fun n : ℕ =>
      2 * ((maxQDegree (coloredJonesRatio D o n) : ℚ) : ℝ) / (n : ℝ) ^ 2} := by
  ext x
  rw [mem_jonesSlopes_iff_two_mul_mem hD]
  exact (Slope.mapClusterPt_two_mul_div_sq_iff
    (fun n => ((maxQDegree (coloredJonesRatio D o n) : ℚ) : ℝ)) x).symm

/-! ### Adequate diagrams -/

/-- A knot with a `B`-adequate diagram has a single Jones slope, the number `c₊` of positive
crossings of that diagram; for an alternating knot this is Garoufalidis's value of `js_K`. -/
theorem jonesSlopes_eq_of_isBAdequate {D : PD} {o : D.Orientation} (hD : D.IsDiagramOf o K)
    (hB : D.IsBAdequate) :
    jonesSlopes K =
      {((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℝ)} := by
  ext x
  rw [mem_jonesSlopes_iff_two_mul_mem hD]
  have h := Slope.clusterSlopes_maxQDegree_of_isBAdequate D o hD.isPlanar hB
  have h' : Slope.jonesSlopes D o =
      {2 * ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℝ)} := h
  rw [h', Set.mem_singleton_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    linarith
  · intro hx
    rw [hx]

/-! ### Values -/

/-- Value: the only Jones slope of the unknot is `0`. -/
theorem jonesSlopes_unknot : jonesSlopes unknot = {0} := by
  obtain ⟨w₁, w₂, -, -, hD₀, -, -, -⟩ := Braid.exists_unknot_two_curls
  have hD : (Braid.closureDiagram ([] : List (Fin (1 - 1) × Bool))).IsDiagramOf
      (Braid.closureOrientation []) unknot := PD.isDiagramOfSphere_toSphere_iff.1 hD₀
  rw [jonesSlopes_eq_of_isBAdequate hD ⟨fun c => c.elim0⟩]
  have hc : (Finset.univ.filter fun c : Fin
      (Braid.closureDiagram ([] : List (Fin (1 - 1) × Bool))).numCrossings =>
        (Braid.closureDiagram ([] : List (Fin (1 - 1) × Bool))).sign
          (Braid.closureOrientation []) c = 1).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c
    exact c.elim0
  rw [hc, Nat.cast_zero]

/-- Value: the only Jones slope of the right-handed trefoil is `3`, the number of crossings of
its standard diagram, all of which are positive. -/
theorem jonesSlopes_rightTrefoil : jonesSlopes rightTrefoil = {3} := by
  have hD : (Example.trefoilCode true).mirror.IsDiagramOf
      ⟨(Example.trefoilCodeOrientation true).out, (Example.trefoilCodeOrientation true).out_edge,
        (Example.trefoilCodeOrientation true).out_opp,
        (Example.trefoilCodeOrientation true).loopDir⟩ rightTrefoil :=
    PD.isDiagramOf_trefoilCode_leftTrefoil.mirror
  rw [jonesSlopes_eq_of_isBAdequate hD (by decide)]
  have hc : (Finset.univ.filter fun c : Fin (Example.trefoilCode true).mirror.numCrossings =>
      (Example.trefoilCode true).mirror.sign
        ⟨(Example.trefoilCodeOrientation true).out, (Example.trefoilCodeOrientation true).out_edge,
          (Example.trefoilCodeOrientation true).out_opp,
          (Example.trefoilCodeOrientation true).loopDir⟩ c = 1).card = 3 := by
    decide
  rw [hc]
  norm_num

/-- Value: the only Jones slope of the left-handed trefoil is `0`: its standard diagram has no
positive crossing. -/
theorem jonesSlopes_leftTrefoil : jonesSlopes leftTrefoil = {0} := by
  have hD := PD.isDiagramOf_trefoilCode_leftTrefoil
  rw [jonesSlopes_eq_of_isBAdequate hD (by decide)]
  have hc : (Finset.univ.filter fun c : Fin (Example.trefoilCode true).numCrossings =>
      (Example.trefoilCode true).sign (Example.trefoilCodeOrientation true) c = 1).card = 0 := by
    decide
  rw [hc, Nat.cast_zero]

/-- Value: the only Jones slope of the figure-eight knot is `2`: its alternating diagram with
four crossings has two positive crossings. -/
theorem jonesSlopes_figureEight : jonesSlopes figureEight = {2} := by
  have hD := isDiagramOf_twoBridge_figureEightCurve figureEight fun _ => rfl
  rw [jonesSlopes_eq_of_isBAdequate hD (by decide)]
  have hc : (Finset.univ.filter fun c : Fin (Diagram.twoBridge [2, 2]).numCrossings =>
      (Diagram.twoBridge [2, 2]).sign figureEightPlatOrientation c = 1).card = 2 := by
    decide
  rw [hc]
  norm_num

/-- Non-example: `6`, which is twice the Jones slope of the right-handed trefoil and one of its
boundary slopes, is not a Jones slope of it. -/
theorem six_not_mem_jonesSlopes_rightTrefoil : (6 : ℝ) ∉ jonesSlopes rightTrefoil := by
  rw [jonesSlopes_rightTrefoil, Set.mem_singleton_iff]
  norm_num

/-- The Jones slopes tell the right-handed trefoil from the unknot, from the left-handed trefoil
and from the figure-eight knot. -/
theorem jonesSlopes_rightTrefoil_ne :
    jonesSlopes rightTrefoil ≠ jonesSlopes unknot ∧
      jonesSlopes rightTrefoil ≠ jonesSlopes leftTrefoil ∧
      jonesSlopes rightTrefoil ≠ jonesSlopes figureEight := by
  rw [jonesSlopes_rightTrefoil, jonesSlopes_unknot, jonesSlopes_leftTrefoil,
    jonesSlopes_figureEight]
  refine ⟨?_, ?_, ?_⟩ <;>
  · intro h
    have := Set.singleton_eq_singleton_iff.mp h
    norm_num at this

end Knot.KnotJonesSlope.Sanity
