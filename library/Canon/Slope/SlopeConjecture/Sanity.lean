/-
Tests of the slope conjecture for a knot.
-/
import Canon.Slope.SlopeConjecture
import Canon.Slope.JonesSlope
import Canon.Diagram.Witnesses.Standard
import Canon.Knot.Torus.Witnesses.Isotopies
import Canon.Knot.Torus.Witnesses.Trefoil
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.LinkPoly.ColoredJonesInvariance
import Canon.Lemmas.Slope.BoundarySlope
import Canon.Lemmas.Slope.TrefoilAnnulus
import Canon.Lemmas.Slope.TrefoilSeifertSlope
import Canon.Lemmas.Slope.UnknotSlopes
import Canon.Lemmas.Slope.UnreducedDegree
import Canon.Lemmas.WRT.TracePresentation

/-!
# Tests of the slope conjecture for a knot

The two sets of Jones slopes of a diagram, from the coloured Jones polynomials with the value
`[n]` on the unknot: their description by infinitely many colours `n ≥ 1`, their values for the
round circle, for adequate diagrams, for the standard codes of the two trefoils and of the
figure-eight knot, their agreement with the sets `Slope.jonesSlopes` and
`Slope.lowerJonesSlopes` read off the polynomials with the value `1` on the unknot, and their
independence of the diagram of the knot.

The slope conjecture for a knot: the same condition with the sets `Slope.jonesSlopes` and
`Slope.lowerJonesSlopes`, and with one diagram in place of all; the unknot satisfies it, and so
does the trefoil `T(2, 3)`, whose Jones slopes `6` and `0` are the slopes of the cabling annulus
and of the fibre surface; a knot that satisfies it has the boundary slopes `2 c₊` and `-2 c₋` given
by its `B`-adequate and `A`-adequate diagrams; its Jones slopes are rational; and the inclusion
can fail, for the degrees of one knot and the boundary slopes of another.
-/

namespace Slope

open Filter Topology Diagram LinkPoly

/-! ### The two sets of Jones slopes of a diagram -/

/-- The sequence `4 / n ^ 2 * δ(n)` written as `4 * δ(n) / n ^ 2`. -/
theorem degreeSlopes_eq_clusterSlopes (D : PD) (o : D.Orientation) :
    degreeSlopes D o =
      clusterSlopes fun n => ((maxQDegree (toRatFunc (coloredJones D o n)) : ℚ) : ℝ) := by
  unfold degreeSlopes clusterSlopes
  simp only [div_mul_eq_mul_div]

/-- The sequence `4 / n ^ 2 * δ*(n)` written as `4 * δ*(n) / n ^ 2`. -/
theorem lowerDegreeSlopes_eq_clusterSlopes (D : PD) (o : D.Orientation) :
    lowerDegreeSlopes D o =
      clusterSlopes fun n => ((minQDegree (toRatFunc (coloredJones D o n)) : ℚ) : ℝ) := by
  unfold lowerDegreeSlopes clusterSlopes
  simp only [div_mul_eq_mul_div]

/-- The cluster points in the words of the page: `x` is a Jones slope when for every `ε > 0`
infinitely many `n` satisfy `|x - 4 / n ^ 2 * δ(n)| < ε`. -/
theorem mem_degreeSlopes_iff_infinite (D : PD) (o : D.Orientation) (x : ℝ) :
    x ∈ degreeSlopes D o ↔ ∀ ε > 0, {n : ℕ | |x - 4 / (n : ℝ) ^ 2 *
      ((maxQDegree (toRatFunc (coloredJones D o n)) : ℚ) : ℝ)| < ε}.Infinite := by
  rw [degreeSlopes_eq_clusterSlopes, mem_clusterSlopes_iff_frequently]
  simp only [Nat.frequently_atTop_iff_infinite, div_mul_eq_mul_div]

/-- The cluster points in the words of the page, for the lowest degrees: for every `ε > 0`
infinitely many `n` satisfy `|x - 4 / n ^ 2 * δ*(n)| < ε`. -/
theorem mem_lowerDegreeSlopes_iff_infinite (D : PD) (o : D.Orientation) (x : ℝ) :
    x ∈ lowerDegreeSlopes D o ↔ ∀ ε > 0, {n : ℕ | |x - 4 / (n : ℝ) ^ 2 *
      ((minQDegree (toRatFunc (coloredJones D o n)) : ℚ) : ℝ)| < ε}.Infinite := by
  rw [lowerDegreeSlopes_eq_clusterSlopes, mem_clusterSlopes_iff_frequently]
  simp only [Nat.frequently_atTop_iff_infinite, div_mul_eq_mul_div]

/-- The colours are the integers `n ≥ 1`: the term of index `0` of the sequences does not
matter, and the Jones slopes are the cluster points of the sequences of the colours
`1, 2, 3, …`. -/
theorem degreeSlopes_eq_setOf_succ (D : PD) (o : D.Orientation) :
    degreeSlopes D o = {x | MapClusterPt x atTop fun n : ℕ => 4 / ((n + 1 : ℕ) : ℝ) ^ 2 *
        ((maxQDegree (toRatFunc (coloredJones D o (n + 1))) : ℚ) : ℝ)} ∧
      lowerDegreeSlopes D o = {x | MapClusterPt x atTop fun n : ℕ => 4 / ((n + 1 : ℕ) : ℝ) ^ 2 *
        ((minQDegree (toRatFunc (coloredJones D o (n + 1))) : ℚ) : ℝ)} := by
  constructor <;>
  · ext x
    simp only [degreeSlopes, lowerDegreeSlopes, Set.mem_ofPred_eq, MapClusterPt]
    conv_lhs => rw [← Filter.map_add_atTop_eq_nat 1, Filter.map_map]
    rfl

/-- Value: the unknot.  The polynomial `[n]` of the round circle has the degrees `(n - 1) / 2`
and `-(n - 1) / 2`, which grow linearly, and its only Jones slope is `0`. -/
theorem degreeSlopes_roundCircle (o : roundCircle.Orientation) :
    degreeSlopes roundCircle o = {0} ∧ lowerDegreeSlopes roundCircle o = {0} := by
  rw [degreeSlopes_eq_clusterSlopes, lowerDegreeSlopes_eq_clusterSlopes]
  exact ⟨clusterSlopes_maxQDegree_coloredJones_roundCircle o,
    clusterSlopes_minQDegree_coloredJones_roundCircle o⟩

/-- Futer–Kalfagianni–Purcell: a `B`-adequate diagram with `c₊` positive crossings has the
single Jones slope `2 c₊`. -/
theorem degreeSlopes_of_isBAdequate (D : PD) (o : D.Orientation) (hD : D.IsPlanar)
    (hB : D.IsBAdequate) :
    degreeSlopes D o =
      {2 * ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℝ)} := by
  rw [degreeSlopes_eq_clusterSlopes]
  exact clusterSlopes_maxQDegree_coloredJones_of_isBAdequate D o hD hB

/-- Futer–Kalfagianni–Purcell: an `A`-adequate diagram with `c₋` negative crossings has the
single lower Jones slope `-2 c₋`. -/
theorem lowerDegreeSlopes_of_isAAdequate (D : PD) (o : D.Orientation) (hD : D.IsPlanar)
    (hA : D.IsAAdequate) :
    lowerDegreeSlopes D o =
      {-2 * ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℝ)} := by
  rw [lowerDegreeSlopes_eq_clusterSlopes]
  exact clusterSlopes_minQDegree_coloredJones_of_isAAdequate D o hD hA

/-- Value: the standard code of the right-handed trefoil, with its three positive crossings, has
the Jones slope `6`, the product `2 · 3` of the torus knot `T(2, 3)`. -/
theorem degreeSlopes_trefoilCode_false :
    degreeSlopes (Example.trefoilCode false) (Example.trefoilCodeOrientation false) = {6} := by
  rw [degreeSlopes_of_isBAdequate _ _ (by decide) (by decide)]
  have : (Finset.univ.filter fun c : Fin (Example.trefoilCode false).numCrossings =>
      (Example.trefoilCode false).sign (Example.trefoilCodeOrientation false) c = 1).card = 3 := by
    decide
  rw [this]
  norm_num

/-- Value: the standard code of the right-handed trefoil has the lower Jones slope `0`. -/
theorem lowerDegreeSlopes_trefoilCode_false :
    lowerDegreeSlopes (Example.trefoilCode false) (Example.trefoilCodeOrientation false) =
      {0} := by
  rw [lowerDegreeSlopes_of_isAAdequate _ _ (by decide) (by decide)]
  have : (Finset.univ.filter fun c : Fin (Example.trefoilCode false).numCrossings =>
      (Example.trefoilCode false).sign (Example.trefoilCodeOrientation false) c = -1).card =
        0 := by
    decide
  rw [this]
  norm_num

/-- Value: the standard code of the left-handed trefoil, with its three negative crossings, has
the Jones slope `0`. -/
theorem degreeSlopes_trefoilCode_true :
    degreeSlopes (Example.trefoilCode true) (Example.trefoilCodeOrientation true) = {0} := by
  rw [degreeSlopes_of_isBAdequate _ _ (by decide) (by decide)]
  have : (Finset.univ.filter fun c : Fin (Example.trefoilCode true).numCrossings =>
      (Example.trefoilCode true).sign (Example.trefoilCodeOrientation true) c = 1).card = 0 := by
    decide
  rw [this]
  norm_num

/-- Value: the standard code of the left-handed trefoil has the lower Jones slope `-6`: the two
sets of the mirror image are the negatives of the two sets of the knot, exchanged. -/
theorem lowerDegreeSlopes_trefoilCode_true :
    lowerDegreeSlopes (Example.trefoilCode true) (Example.trefoilCodeOrientation true) =
      {-6} := by
  rw [lowerDegreeSlopes_of_isAAdequate _ _ (by decide) (by decide)]
  have : (Finset.univ.filter fun c : Fin (Example.trefoilCode true).numCrossings =>
      (Example.trefoilCode true).sign (Example.trefoilCodeOrientation true) c = -1).card =
        3 := by
    decide
  rw [this]
  norm_num

/-- Value: the standard diagram of the figure-eight knot, with two positive and two negative
crossings, has the Jones slopes `4` and `-4`. -/
theorem degreeSlopes_figureEight :
    degreeSlopes Example.figureEight Example.figureEightOrientation = {4} ∧
      lowerDegreeSlopes Example.figureEight Example.figureEightOrientation = {-4} := by
  rw [degreeSlopes_of_isBAdequate _ _ (by decide) (by decide),
    lowerDegreeSlopes_of_isAAdequate _ _ (by decide) (by decide)]
  have h1 : (Finset.univ.filter fun c : Fin Example.figureEight.numCrossings =>
      Example.figureEight.sign Example.figureEightOrientation c = 1).card = 2 := by decide
  have h2 : (Finset.univ.filter fun c : Fin Example.figureEight.numCrossings =>
      Example.figureEight.sign Example.figureEightOrientation c = -1).card = 2 := by decide
  rw [h1, h2]
  norm_num

/-- The unknot value `[n]` or `1` does not matter: for a planar diagram of a knot the two sets
are the sets `Slope.jonesSlopes` and `Slope.lowerJonesSlopes` of Jones slopes read off the
reduced polynomials, whose degrees differ from `δ(n)` and `δ*(n)` by `(n - 1) / 2`. -/
theorem degreeSlopes_eq_jonesSlopes (D : PD) (o : D.Orientation) (hD : D.IsPlanar)
    (h1 : D.numComponentsB = 1) :
    degreeSlopes D o = jonesSlopes D o ∧ lowerDegreeSlopes D o = lowerJonesSlopes D o := by
  have h0 : ∀ n : ℕ, 1 ≤ n → coloredJones D o n ≠ 0 := fun n hn =>
    coloredJones_ne_zero_of_numComponents_eq_one o hD h1 hn
  rw [degreeSlopes_eq_clusterSlopes, lowerDegreeSlopes_eq_clusterSlopes]
  exact ⟨clusterSlopes_maxQDegree_coloredJones D o h0,
    clusterSlopes_minQDegree_coloredJones D o h0⟩

open scoped Manifold in
/-- The two sets belong to the knot: two diagrams of isotopic knots of the 3-sphere have the
same Jones slopes, so the choice of the diagram of `K` does not matter. -/
theorem degreeSlopes_eq_of_isDiagramOfSphere
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB K') {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
    (hP : P.IsDiagramOfSphere o K) (hP' : P'.IsDiagramOfSphere o' K') :
    degreeSlopes P o = degreeSlopes P' o' ∧ lowerDegreeSlopes P o = lowerDegreeSlopes P' o' := by
  unfold degreeSlopes lowerDegreeSlopes
  simp only [coloredJones_eq_of_isDiagramOfSphere hK hP hP', and_self]

end Slope

namespace Knot

open scoped Manifold
open Diagram

/-! ### The slope conjecture for a knot -/

/-- The condition with the Jones slopes of the reduced polynomials, which have the value `1` on
the unknot: the knot satisfies the slope conjecture exactly when, for every diagram of it, every
element of `Slope.jonesSlopes` and of `Slope.lowerJonesSlopes` is a boundary slope. -/
theorem satisfiesSlopeConjecture_iff_jonesSlopes
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    SatisfiesSlopeConjecture K ↔
      ∀ (D : PD) (o : D.Orientation), D.IsDiagramOfSphere o K →
        ∀ x ∈ Slope.jonesSlopes D o ∪ Slope.lowerJonesSlopes D o,
          ∃ a b : ℤ, b ≠ 0 ∧ x = (a : ℝ) / (b : ℝ) ∧
            IsBoundarySlope (Manifold.sphereOrientation 3) K a b := by
  unfold SatisfiesSlopeConjecture
  refine forall_congr' fun D => forall_congr' fun o => forall_congr' fun hD => ?_
  obtain ⟨h1, h2⟩ := Slope.degreeSlopes_eq_jonesSlopes D o hD.isPlanar hD.numComponents_eq
  rw [h1, h2]

/-- One diagram is enough: the knot satisfies the slope conjecture exactly when it has a diagram
all of whose Jones slopes are boundary slopes of the knot.  Every knot has a diagram, and the
Jones slopes are the same for all of them. -/
theorem satisfiesSlopeConjecture_iff_exists
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    SatisfiesSlopeConjecture K ↔
      ∃ (D : PD) (o : D.Orientation), D.IsDiagramOfSphere o K ∧
        ∀ x ∈ Slope.degreeSlopes D o ∪ Slope.lowerDegreeSlopes D o,
          ∃ a b : ℤ, b ≠ 0 ∧ x = (a : ℝ) / (b : ℝ) ∧
            IsBoundarySlope (Manifold.sphereOrientation 3) K a b := by
  constructor
  · intro h
    obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOfSphere_link K
    exact ⟨D, o, hD, h D o hD⟩
  · rintro ⟨D, o, hD, h⟩ D' o' hD'
    obtain ⟨h1, h2⟩ := Slope.degreeSlopes_eq_of_isDiagramOfSphere (Link.IsotopicB.refl K) hD' hD
    rw [h1, h2]
    exact h

/-- The Jones slopes of a knot that satisfies the slope conjecture are rational numbers, and
the condition may be read in lowest terms: every Jones slope is a rational number `r` whose
numerator and denominator form a boundary slope of the knot. -/
theorem satisfiesSlopeConjecture_iff_rat
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    SatisfiesSlopeConjecture K ↔
      ∀ (D : PD) (o : D.Orientation), D.IsDiagramOfSphere o K →
        ∀ x ∈ Slope.degreeSlopes D o ∪ Slope.lowerDegreeSlopes D o,
          ∃ r : ℚ, x = (r : ℝ) ∧
            IsBoundarySlope (Manifold.sphereOrientation 3) K r.num r.den := by
  unfold SatisfiesSlopeConjecture
  refine forall_congr' fun D => forall_congr' fun o => forall_congr' fun _ =>
    forall_congr' fun x => forall_congr' fun _ => ?_
  constructor
  · rintro ⟨a, b, hb, rfl, hab⟩
    refine ⟨(a : ℚ) / b, by push_cast; rfl,
      hab.of_mul_eq ?_ (Or.inr (by exact_mod_cast (Rat.den_pos _).ne'))⟩
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have h1 : (a : ℚ) / b * (((a : ℚ) / b).den : ℚ) = (((a : ℚ) / b).num : ℚ) :=
      Rat.mul_den_eq_num _
    have h2 : (a : ℚ) * (((a : ℚ) / b).den : ℚ) = (b : ℚ) * (((a : ℚ) / b).num : ℚ) := by
      rw [← h1]
      field_simp
    exact_mod_cast h2
  · rintro ⟨r, rfl, hr⟩
    exact ⟨r.num, r.den, by exact_mod_cast r.den_ne_zero, by rw [Rat.cast_def]; push_cast; rfl,
      hr⟩

/-- Example: the unknot satisfies the slope conjecture.  Its only Jones slope is `0`, the
boundary slope of the spanning disc. -/
theorem satisfiesSlopeConjecture_greatCircle : SatisfiesSlopeConjecture SphereTube.greatCircle := by
  rw [satisfiesSlopeConjecture_iff_exists]
  refine ⟨LinkPoly.roundCircle, LinkPoly.roundCircleOrientation,
    PD.isDiagramOfSphere_greatCircle _ _ rfl rfl, ?_⟩
  obtain ⟨h1, h2⟩ := Slope.degreeSlopes_roundCircle LinkPoly.roundCircleOrientation
  rw [h1, h2, Set.union_self]
  rintro x rfl
  exact ⟨0, 1, one_ne_zero, by simp, SphereTube.isBoundarySlope_greatCircle_zero_one⟩

/-- An integer that is the ratio `a / b` of a boundary slope of a knot is the boundary slope
`m / 1`. -/
theorem isBoundarySlope_int_of_eq_div
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {m a b : ℤ} (hb : b ≠ 0)
    (hx : (m : ℝ) = (a : ℝ) / (b : ℝ))
    (h : IsBoundarySlope (Manifold.sphereOrientation 3) K a b) :
    IsBoundarySlope (Manifold.sphereOrientation 3) K m 1 := by
  refine h.of_mul_eq ?_ (Or.inr one_ne_zero)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  rw [eq_div_iff hb'] at hx
  have : a = m * b := by exact_mod_cast hx.symm
  rw [this]
  ring

/-- Value: the slope conjecture for the trefoil.  Every diagram of the torus knot `T(2, 3)` has
the Jones slopes `6` and `0`.  The slope `6` is a boundary slope of the knot, the slope of its
cabling annulus, so the knot satisfies the slope conjecture exactly when `0` is a boundary slope
of it as well. -/
theorem satisfiesSlopeConjecture_torusKnot_two_three_iff (h : Int.gcd 2 3 = 1) :
    SatisfiesSlopeConjecture (torusKnot 2 3 h) ↔
      IsBoundarySlope (Manifold.sphereOrientation 3) (torusKnot 2 3 h) 0 1 := by
  have hiso : rightTrefoil.toSphere.IsotopicB (torusKnot 2 3 h) :=
    (TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide)).trans
      (torusKnot_isotopic_swap 3 2 _ _)
  have hD := (PD.isDiagramOf_trefoilCode_leftTrefoil.mirror.toSphere).of_isotopic hiso
  have hB := Slope.degreeSlopes_of_isBAdequate (Example.trefoilCode true).mirror
    ⟨(Example.trefoilCodeOrientation true).out, (Example.trefoilCodeOrientation true).out_edge,
      (Example.trefoilCodeOrientation true).out_opp,
      (Example.trefoilCodeOrientation true).loopDir⟩ hD.isPlanar (by decide)
  have hA := Slope.lowerDegreeSlopes_of_isAAdequate (Example.trefoilCode true).mirror
    ⟨(Example.trefoilCodeOrientation true).out, (Example.trefoilCodeOrientation true).out_edge,
      (Example.trefoilCodeOrientation true).out_opp,
      (Example.trefoilCodeOrientation true).loopDir⟩ hD.isPlanar (by decide)
  have hp : (Finset.univ.filter fun c : Fin (Example.trefoilCode true).mirror.numCrossings =>
      (Example.trefoilCode true).mirror.sign
        ⟨(Example.trefoilCodeOrientation true).out, (Example.trefoilCodeOrientation true).out_edge,
          (Example.trefoilCodeOrientation true).out_opp,
          (Example.trefoilCodeOrientation true).loopDir⟩ c = 1).card = 3 := by
    decide
  have hm : (Finset.univ.filter fun c : Fin (Example.trefoilCode true).mirror.numCrossings =>
      (Example.trefoilCode true).mirror.sign
        ⟨(Example.trefoilCodeOrientation true).out, (Example.trefoilCodeOrientation true).out_edge,
          (Example.trefoilCodeOrientation true).out_opp,
          (Example.trefoilCodeOrientation true).loopDir⟩ c = -1).card = 0 := by
    decide
  rw [hp] at hB
  rw [hm] at hA
  rw [satisfiesSlopeConjecture_iff_exists]
  constructor
  · rintro ⟨D', o', hD', h'⟩
    obtain ⟨-, h2⟩ :=
      Slope.degreeSlopes_eq_of_isDiagramOfSphere (Link.IsotopicB.refl _) hD' hD
    obtain ⟨a, b, hb, hx, hab⟩ := h' 0 (Or.inr (by rw [h2, hA]; norm_num))
    exact isBoundarySlope_int_of_eq_div hb (by exact_mod_cast hx) hab
  · intro h0
    refine ⟨_, _, hD, ?_⟩
    rw [hB, hA]
    rintro x (hx | hx)
    · refine ⟨6, 1, one_ne_zero, ?_, TorusKnotTube.isBoundarySlope_torusKnot_two_three h⟩
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      norm_num
    · refine ⟨0, 1, one_ne_zero, ?_, h0⟩
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      norm_num

/-- Example: the trefoil `T(2, 3)` satisfies the slope conjecture.  Of its two Jones slopes, `6`
is the slope of the cabling annulus and `0` the slope of the fibre surface, both essential. -/
theorem satisfiesSlopeConjecture_torusKnot_two_three (h : Int.gcd 2 3 = 1) :
    SatisfiesSlopeConjecture (torusKnot 2 3 h) :=
  (satisfiesSlopeConjecture_torusKnot_two_three_iff h).2
    (TrefoilAngle.isBoundarySlope_zero_one h)

/-- A knot that satisfies the slope conjecture and has a `B`-adequate diagram with `c₊` positive
crossings has the boundary slope `2 c₊`. -/
theorem SatisfiesSlopeConjecture.isBoundarySlope_of_isBAdequate
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : SatisfiesSlopeConjecture K) {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K) (hB : D.IsBAdequate) :
    IsBoundarySlope (Manifold.sphereOrientation 3) K
      (2 * ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℤ)) 1 := by
  obtain ⟨a, b, hb, hx, hab⟩ := hK D o hD _
    (Or.inl (by rw [Slope.degreeSlopes_of_isBAdequate D o hD.isPlanar hB]; exact rfl))
  exact isBoundarySlope_int_of_eq_div hb (by rw [← hx]; push_cast; ring) hab

/-- A knot that satisfies the slope conjecture and has an `A`-adequate diagram with `c₋` negative
crossings has the boundary slope `-2 c₋`. -/
theorem SatisfiesSlopeConjecture.isBoundarySlope_of_isAAdequate
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : SatisfiesSlopeConjecture K) {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K) (hA : D.IsAAdequate) :
    IsBoundarySlope (Manifold.sphereOrientation 3) K
      (-2 * ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ)) 1 := by
  obtain ⟨a, b, hb, hx, hab⟩ := hK D o hD _
    (Or.inr (by rw [Slope.lowerDegreeSlopes_of_isAAdequate D o hD.isPlanar hA]; exact rfl))
  exact isBoundarySlope_int_of_eq_div hb (by rw [← hx]; push_cast; ring) hab

/-- Non-example: the inclusion can fail.  No knot is known to fail the slope conjecture; but the
Jones slopes of one knot need not be boundary slopes of another.  The Jones slope `6` of the
right-handed trefoil is not a boundary slope of the unknot, whose only boundary slope is `0`. -/
theorem not_forall_degreeSlopes_trefoilCode_isBoundarySlope_greatCircle :
    ¬ ∀ x ∈ Slope.degreeSlopes (Example.trefoilCode false) (Example.trefoilCodeOrientation false) ∪
        Slope.lowerDegreeSlopes (Example.trefoilCode false) (Example.trefoilCodeOrientation false),
      ∃ a b : ℤ, b ≠ 0 ∧ x = (a : ℝ) / (b : ℝ) ∧
        IsBoundarySlope (Manifold.sphereOrientation 3) SphereTube.greatCircle a b := by
  intro h
  obtain ⟨a, b, -, hx, hab⟩ := h 6
    (Or.inl (by rw [Slope.degreeSlopes_trefoilCode_false]; exact rfl))
  rw [((SphereTube.isBoundarySlope_greatCircle_iff a b).1 hab).1] at hx
  norm_num at hx

/-- The slope conjecture for the unknot tells the trefoil from the unknot: the standard code of
the right-handed trefoil is not a diagram of the great circle, since its Jones slope `6` is not
a boundary slope of the great circle. -/
theorem not_isDiagramOfSphere_trefoilCode_greatCircle :
    ¬ (Example.trefoilCode false).IsDiagramOfSphere (Example.trefoilCodeOrientation false)
      SphereTube.greatCircle := fun hD =>
  not_forall_degreeSlopes_trefoilCode_isBoundarySlope_greatCircle
    (satisfiesSlopeConjecture_greatCircle _ _ hD)

/-- The unknot satisfies the conjecture with both sets of slopes `0`, while the two trefoil codes
read off `6` from their highest and `-6` from their lowest degrees: the factor is `4`, and neither
set may be replaced by the other. -/
theorem satisfiesSlopeConjecture_greatCircle_and_trefoil_slopes :
    Knot.SatisfiesSlopeConjecture Knot.SphereTube.greatCircle ∧
      Slope.degreeSlopes (Diagram.Example.trefoilCode false)
          (Diagram.Example.trefoilCodeOrientation false) = {6} ∧
      Slope.lowerDegreeSlopes (Diagram.Example.trefoilCode true)
          (Diagram.Example.trefoilCodeOrientation true) = {-6} :=
  ⟨satisfiesSlopeConjecture_greatCircle, Slope.degreeSlopes_trefoilCode_false,
    Slope.lowerDegreeSlopes_trefoilCode_true⟩

end Knot
