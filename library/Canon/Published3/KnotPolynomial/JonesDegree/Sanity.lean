/-
Tests of the maximum and the minimum degree of the coloured Jones polynomials.
-/
import Canon.Published3.KnotPolynomial.JonesDegree
import Canon.LinkPoly.ColoredJonesRatio.Sanity
import Canon.Lemmas.Links3.LinkPoly.JonesDegree
import Canon.Lemmas.Slope.UnreducedDegree
import Canon.Slope.KnotJonesSlope.Sanity
import Canon.Slope.JonesSlope.Sanity

/-!
# Tests of the degrees of the coloured Jones polynomials

* The degrees are invariants of the knot: two diagrams of one knot give the same functions.
* The mirror image: `δ*_K(n) = -δ_{K*}(n)`.
* Values: `0` for the unknot and for the trivial colour; for the two trefoils and the figure-eight
  knot quadratic polynomials in `n`; for every knot with an adequate diagram the quadratic
  polynomials given by the crossings and the circles of the two extreme states.
* The Jones slopes of a knot are the cluster points of `2 δ_K(n) / n ^ 2`.
* The functions are not the degrees of the polynomials with the value `[n + 1]` on the unknot, from
  which they differ by `n / 2`.
-/

namespace Published3

namespace JonesDegreeSanity

open Diagram LinkPoly Filter
open scoped Manifold

/-! ### Invariance and the mirror image -/

/-- The degrees do not depend on the diagram of the knot. -/
theorem jonesDegree_eq_of_isDiagramOf
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {D D' : PD}
    {o : D.Orientation} {o' : D'.Orientation} (hD : D.IsDiagramOf o K) (hD' : D'.IsDiagramOf o' K)
    (n : ℕ) :
    maxJonesDegree D' o' n = maxJonesDegree D o n ∧ minJonesDegree D' o' n = minJonesDegree D o n := by
  unfold maxJonesDegree minJonesDegree
  rw [Knot.KnotJonesSlope.Sanity.coloredJonesRatio_eq_of_isDiagramOf hD hD']
  exact ⟨rfl, rfl⟩

/-- The minimum degree is minus the maximum degree of the mirror image, and the other way
round. -/
theorem jonesDegree_mirror (D : PD) (o : D.Orientation) (o' : D.mirror.Orientation)
    (h : o'.out = o.out) (n : ℕ) :
    minJonesDegree D o n = -maxJonesDegree D.mirror o' n ∧
      maxJonesDegree D o n = -minJonesDegree D.mirror o' n := by
  unfold maxJonesDegree minJonesDegree
  rw [Slope.maxQDegree_coloredJonesRatio_mirror D o o' h,
    Slope.minQDegree_coloredJonesRatio_mirror D o o' h, neg_neg, neg_neg]
  exact ⟨rfl, rfl⟩

/-! ### Values -/

/-- The unknot has the degrees `0` for every colour. -/
theorem jonesDegree_roundCircle (o : roundCircle.Orientation) (n : ℕ) :
    maxJonesDegree roundCircle o n = 0 ∧ minJonesDegree roundCircle o n = 0 := by
  unfold maxJonesDegree minJonesDegree
  rw [coloredJonesRatio_roundCircle o (Nat.succ_pos n), maxQDegree_one, minQDegree_one]
  exact ⟨rfl, rfl⟩

/-- For the trivial colour the polynomial is `1` and both degrees are `0`. -/
theorem jonesDegree_zero (D : PD) (o : D.Orientation) :
    maxJonesDegree D o 0 = 0 ∧ minJonesDegree D o 0 = 0 := by
  unfold maxJonesDegree minJonesDegree
  rw [zero_add, ColoredJonesRatioSanity.coloredJonesRatio_one, maxQDegree_one, minQDegree_one]
  exact ⟨rfl, rfl⟩

/-- **Adequate diagrams.**  Let `D` be an oriented knot diagram in the plane with `c₋` negative
crossings and writhe `w`.  If `D` is `A`-adequate and its all-`A` state has `v` circles, then
`2 δ*_K(n) = -c₋ n ^ 2 + (w - v + 1) n`. -/
theorem minJonesDegree_of_isAAdequate (D : PD) (o : D.Orientation) (hD : D.IsPlanar)
    (h1 : D.numComponentsB = 1) (hA : D.IsAAdequate) (n : ℕ) :
    2 * minJonesDegree D o n =
      -((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℚ) * n ^ 2 +
        ((D.writhe o : ℚ) - (D.numCircles fun _ => false : ℕ) + 1) * n :=
  two_mul_minQDegree_coloredJonesRatio D o hD h1 hA n

/-- The same for the maximum degree: if `D` is `B`-adequate with `c₊` positive crossings, writhe
`w` and `v` circles in its all-`B` state, then `2 δ_K(n) = c₊ n ^ 2 + (w + v - 1) n`. -/
theorem maxJonesDegree_of_isBAdequate (D : PD) (o : D.Orientation) (hD : D.IsPlanar)
    (h1 : D.numComponentsB = 1) (hB : D.IsBAdequate) (n : ℕ) :
    2 * maxJonesDegree D o n =
      ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℚ) * n ^ 2 +
        ((D.writhe o : ℚ) + (D.numCircles fun _ => true : ℕ) - 1) * n :=
  two_mul_maxQDegree_coloredJonesRatio D o hD h1 hB n

/-- The right-handed trefoil, the torus knot `T(2,3)`, has the maximum degree
`3 / 2 n ^ 2 + 5 / 2 n` and the minimum degree `n`. -/
theorem jonesDegree_trefoilRight (n : ℕ) :
    maxJonesDegree Example.trefoilRight Example.trefoilRightOrientation n =
        3 / 2 * n ^ 2 + 5 / 2 * n ∧
      minJonesDegree Example.trefoilRight Example.trefoilRightOrientation n = n := by
  have h1 := maxJonesDegree_of_isBAdequate Example.trefoilRight Example.trefoilRightOrientation
    (by decide) (by decide) (by decide) n
  have h2 := minJonesDegree_of_isAAdequate Example.trefoilRight Example.trefoilRightOrientation
    (by decide) (by decide) (by decide) n
  have hp : (Finset.univ.filter fun c : Fin Example.trefoilRight.numCrossings =>
      Example.trefoilRight.sign Example.trefoilRightOrientation c = 1).card = 3 := by decide
  have hm : (Finset.univ.filter fun c : Fin Example.trefoilRight.numCrossings =>
      Example.trefoilRight.sign Example.trefoilRightOrientation c = -1).card = 0 := by decide
  have hw : Example.trefoilRight.writhe Example.trefoilRightOrientation = 3 := by decide
  have hA : (Example.trefoilRight.numCircles fun _ => false) = 2 := by decide
  have hB : (Example.trefoilRight.numCircles fun _ => true) = 3 := by decide
  rw [hp, hw, hB] at h1
  rw [hm, hw, hA] at h2
  push_cast at h1 h2
  constructor
  · linear_combination h1 / 2
  · linear_combination h2 / 2

/-- The left-handed trefoil has the maximum degree `-n` and the minimum degree
`-3 / 2 n ^ 2 - 5 / 2 n`. -/
theorem jonesDegree_trefoilLeft (n : ℕ) :
    maxJonesDegree Example.trefoilLeft Example.trefoilLeftOrientation n = -n ∧
      minJonesDegree Example.trefoilLeft Example.trefoilLeftOrientation n =
        -(3 / 2) * n ^ 2 - 5 / 2 * n := by
  have h1 := maxJonesDegree_of_isBAdequate Example.trefoilLeft Example.trefoilLeftOrientation
    (by decide) (by decide) (by decide) n
  have h2 := minJonesDegree_of_isAAdequate Example.trefoilLeft Example.trefoilLeftOrientation
    (by decide) (by decide) (by decide) n
  have hp : (Finset.univ.filter fun c : Fin Example.trefoilLeft.numCrossings =>
      Example.trefoilLeft.sign Example.trefoilLeftOrientation c = 1).card = 0 := by decide
  have hm : (Finset.univ.filter fun c : Fin Example.trefoilLeft.numCrossings =>
      Example.trefoilLeft.sign Example.trefoilLeftOrientation c = -1).card = 3 := by decide
  have hw : Example.trefoilLeft.writhe Example.trefoilLeftOrientation = -3 := by decide
  have hA : (Example.trefoilLeft.numCircles fun _ => false) = 3 := by decide
  have hB : (Example.trefoilLeft.numCircles fun _ => true) = 2 := by decide
  rw [hp, hw, hB] at h1
  rw [hm, hw, hA] at h2
  push_cast at h1 h2
  constructor
  · linear_combination h1 / 2
  · linear_combination h2 / 2

/-- The figure-eight knot has the maximum degree `n ^ 2 + n` and the minimum degree
`-n ^ 2 - n`. -/
theorem jonesDegree_figureEight (n : ℕ) :
    maxJonesDegree Example.figureEight Example.figureEightOrientation n = n ^ 2 + n ∧
      minJonesDegree Example.figureEight Example.figureEightOrientation n = -n ^ 2 - n := by
  have h1 := maxJonesDegree_of_isBAdequate Example.figureEight Example.figureEightOrientation
    (by decide) (by decide) (by decide) n
  have h2 := minJonesDegree_of_isAAdequate Example.figureEight Example.figureEightOrientation
    (by decide) (by decide) (by decide) n
  have hp : (Finset.univ.filter fun c : Fin Example.figureEight.numCrossings =>
      Example.figureEight.sign Example.figureEightOrientation c = 1).card = 2 := by decide
  have hm : (Finset.univ.filter fun c : Fin Example.figureEight.numCrossings =>
      Example.figureEight.sign Example.figureEightOrientation c = -1).card = 2 := by decide
  have hw : Example.figureEight.writhe Example.figureEightOrientation = 0 := by decide
  have hA : (Example.figureEight.numCircles fun _ => false) = 3 := by decide
  have hB : (Example.figureEight.numCircles fun _ => true) = 3 := by decide
  rw [hp, hw, hB] at h1
  rw [hm, hw, hA] at h2
  push_cast at h1 h2
  constructor
  · linear_combination h1 / 2
  · linear_combination h2 / 2

/-! ### Jones slopes and the other normalisation -/

/-- The Jones slopes of a knot are the cluster points of the sequence `2 δ_K(n) / n ^ 2`. -/
theorem jonesSlopes_eq
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {D : PD}
    {o : D.Orientation} (hD : D.IsDiagramOf o K) :
    Knot.jonesSlopes K =
      {x | MapClusterPt x atTop fun n : ℕ => 2 * ((maxJonesDegree D o n : ℚ) : ℝ) / (n : ℝ) ^ 2} :=
  Knot.KnotJonesSlope.Sanity.jonesSlopes_eq_of_isDiagramOf hD

/-- For a knot diagram in the plane, the coloured Jones polynomial with the value `[n + 1]` on the
unknot has the extreme degrees `δ_K(n) + n / 2` and `δ*_K(n) - n / 2`. -/
theorem qDegree_coloredJones_eq (D : PD) (o : D.Orientation) (hD : D.IsPlanar)
    (h1 : D.numComponentsB = 1) (n : ℕ) :
    maxQDegree (toRatFunc (coloredJones D o (n + 1))) = maxJonesDegree D o n + n / 2 ∧
      minQDegree (toRatFunc (coloredJones D o (n + 1))) = minJonesDegree D o n - n / 2 := by
  have h := Slope.coloredJones_ne_zero_of_numComponents_eq_one o hD h1 (Nat.le_add_left 1 n)
  unfold maxJonesDegree minJonesDegree
  rw [maxQDegree_coloredJonesRatio D o (Nat.le_add_left 1 n) h,
    minQDegree_coloredJonesRatio D o (Nat.le_add_left 1 n) h]
  push_cast
  constructor <;> ring

end JonesDegreeSanity

end Published3
