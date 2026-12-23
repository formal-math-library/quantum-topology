/-
Tests of the linear Jones terms.
-/
import Canon.Slope.JonesLinearTerm
import Canon.Slope.StrongSlopeConjecture.Sanity
import Canon.Slope.JonesSlope.Sanity
import Canon.Lemmas.Slope.QuasiPolynomialTail

/-!
# Tests of the linear Jones terms

The set is the range of `2 b(n)` for whatever quasi-polynomial gives the degrees for large colours;
its values for the unknot, the trefoils, the figure-eight knot and `B`-adequate diagrams; its
independence of the diagram; and the strong slope conjecture written with it.
-/

namespace Slope

open Filter Topology Diagram LinkPoly QuadraticQuasiPolynomial

/-- If the degrees are eventually `a(n) n² + b(n) n + c(n)`, the linear terms are the numbers
`2 b(n)`, all of them and nothing else. -/
theorem jonesLinearTerms_eq_range {D : PD} {o : D.Orientation} {P : QuadraticQuasiPolynomial}
    (hP : ∀ᶠ n : ℕ in atTop, maxQDegree (toRatFunc (coloredJones D o n)) = P.eval n) :
    jonesLinearTerms D o = Set.range fun n : ℕ => ((2 * P.b n : ℚ) : ℝ) :=
  setOf_linearClusterPt_eq_range hP

/-- A degree that is one polynomial `A n² + B n + C` for large `n` has the one term `2 B`. -/
theorem jonesLinearTerms_eq_singleton {D : PD} {o : D.Orientation} {A B C : ℚ}
    (hP : ∀ᶠ n : ℕ in atTop,
      maxQDegree (toRatFunc (coloredJones D o n)) = A * (n : ℚ) ^ 2 + B * n + C) :
    jonesLinearTerms D o = {((2 * B : ℚ) : ℝ)} :=
  setOf_linearClusterPt_eq_singleton hP

/-- Kalfagianni–Tran, Lemma 3.6: a `B`-adequate diagram of a knot with `c` crossings and `v_B`
circles in its all-`B` state has the one linear term `v_B - c`. -/
theorem jonesLinearTerms_of_isBAdequate (D : PD) (o : D.Orientation) (hD : D.IsPlanar)
    (h1 : D.numComponentsB = 1) (hB : D.IsBAdequate) :
    jonesLinearTerms D o =
      {((D.numCircles fun _ : Fin D.numCrossings => true : ℕ) : ℝ) - D.numCrossings} := by
  rw [jonesLinearTerms_eq_singleton
    (A := ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℚ) / 2)
    (B := (((D.numCircles fun _ : Fin D.numCrossings => true : ℕ) : ℚ) - D.numCrossings) / 2)
    (C := (((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℚ) -
      ((D.numCircles fun _ : Fin D.numCrossings => true : ℕ) : ℚ)) / 2)
    ((eventually_ge_atTop 1).mono fun m hm => by
      have h := two_mul_maxQDegree_coloredJones_of_isBAdequate D o hD h1 hB hm
      linarith)]
  congr 1
  push_cast
  ring

/-- The unknot has the linear term `1`, the ratio `χ / (|∂S| · 1)` of its spanning disc: with the
unknot value `[n]` the degree is `(n - 1) / 2`.  With the value `1` it would be `0`. -/
theorem jonesLinearTerms_roundCircle :
    jonesLinearTerms roundCircle roundCircleOrientation = {1} := by
  rw [jonesLinearTerms_eq_singleton (A := 0) (B := 1 / 2) (C := -1 / 2)
    ((eventually_ge_atTop 1).mono fun m hm => by
      rw [(qDegree_coloredJones_roundCircle _ hm).1]
      ring)]
  norm_num

/-- The right-handed trefoil, whose highest degree is `3/2 n² - 3/2`, has the linear term `0`,
the ratio of the cabling annulus. -/
theorem jonesLinearTerms_trefoilRight :
    jonesLinearTerms Example.trefoilRight Example.trefoilRightOrientation = {0} := by
  rw [jonesLinearTerms_of_isBAdequate _ _ (by decide) (by decide) (by decide)]
  have h : (Example.trefoilRight.numCircles
      fun _ : Fin Example.trefoilRight.numCrossings => true) = 3 := by decide
  rw [h, show Example.trefoilRight.numCrossings = 3 from rfl]
  norm_num

/-- The left-handed trefoil has the linear term `-1`, the Euler characteristic of its genus one
Seifert surface: so the two trefoils are told apart. -/
theorem jonesLinearTerms_trefoilLeft :
    jonesLinearTerms Example.trefoilLeft Example.trefoilLeftOrientation = {-1} := by
  rw [jonesLinearTerms_of_isBAdequate _ _ (by decide) (by decide) (by decide)]
  have h : (Example.trefoilLeft.numCircles
      fun _ : Fin Example.trefoilLeft.numCrossings => true) = 2 := by decide
  rw [h, show Example.trefoilLeft.numCrossings = 3 from rfl]
  norm_num

/-- The figure-eight knot has the linear term `-1 = 3 - 4`, and its Jones slope `4` is none of its
linear terms. -/
theorem jonesLinearTerms_figureEight :
    jonesLinearTerms Example.figureEight Example.figureEightOrientation = {-1} ∧
      jonesSlopes Example.figureEight Example.figureEightOrientation = {4} := by
  refine ⟨?_, ?_⟩
  · rw [jonesLinearTerms_of_isBAdequate _ _ (by decide) (by decide) (by decide)]
    have h : (Example.figureEight.numCircles
        fun _ : Fin Example.figureEight.numCrossings => true) = 3 := by decide
    rw [h, show Example.figureEight.numCrossings = 4 from rfl]
    norm_num
  · rw [jonesSlopes_of_isBAdequate _ _ (by decide) (by decide)]
    have h : (Finset.univ.filter fun c : Fin Example.figureEight.numCrossings =>
        Example.figureEight.sign Example.figureEightOrientation c = 1).card = 2 := by decide
    rw [h]
    norm_num

end Slope

namespace Knot

open scoped Manifold
open Filter Topology Diagram LinkPoly

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- All diagrams of a knot give the same linear terms. -/
theorem jonesLinearTerms_eq_of_isDiagramOfSphere {D D' : PD} {o : D.Orientation}
    {o' : D'.Orientation} (hD : D.IsDiagramOfSphere o K) (hD' : D'.IsDiagramOfSphere o' K) :
    Slope.jonesLinearTerms D' o' = Slope.jonesLinearTerms D o := by
  simp only [Slope.jonesLinearTerms,
    coloredJones_eq_of_isDiagramOfSphere (Link.IsotopicB.refl K) hD' hD]

/-- Conjecture 1.6 of Kalfagianni and Tran given back: when the degrees are eventually a
quasi-polynomial, the strong slope conjecture says that every slope `4 a(n)` has a surface whose
ratio lies in the set of linear terms. -/
theorem satisfiesStrongSlopeConjecture_iff_jonesLinearTerms {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K) {P : QuadraticQuasiPolynomial}
    (hP : ∀ᶠ n : ℕ in atTop, maxQDegree (toRatFunc (coloredJones D o n)) = P.eval n) :
    SatisfiesStrongSlopeConjecture K ↔ ∀ n : ℕ, ∃ x : ℚ,
      (x : ℝ) ∈ Slope.jonesLinearTerms D o ∧ HasJonesSurface K (4 * P.a n) x := by
  rw [satisfiesStrongSlopeConjecture_iff_of_eventually hD hP, Slope.jonesLinearTerms_eq_range hP]
  refine forall_congr' fun n => ⟨fun ⟨m, hm⟩ => ⟨_, ⟨m, rfl⟩, hm⟩, ?_⟩
  rintro ⟨x, ⟨m, hm⟩, hx⟩
  obtain rfl : 2 * P.b m = x := Rat.cast_injective (α := ℝ) hm
  exact ⟨m, hx⟩

end Knot
