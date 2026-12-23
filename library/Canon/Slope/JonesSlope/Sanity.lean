/-
Tests of the Jones slopes of a knot.
-/
import Canon.Slope.JonesSlope
import Canon.Lemmas.Slope.ClusterSlopes
import Canon.Lemmas.Slope.AdequateSlopes
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.LinkPoly.ColoredJonesRatio
import Canon.Lemmas.LinkPoly.QDegree
import Canon.Lemmas.LinkPoly.CableMirror
import Canon.Lemmas.LinkPoly.ColoredJonesInvariance
import Canon.LinkPoly.QDegree.Sanity

/-!
# Tests of the Jones slopes

The two sets of Jones slopes in the words of the sources (limits of subsequences), their values
for the unknot, for adequate diagrams, and for the standard diagrams of the trefoils and of the
figure-eight knot, their behaviour under the mirror image, under a change of orientation and
under products of the polynomials, their independence of the normalisations in use (the unknot
value `1` or `[n]`, the colour `n` or `n + 1`, and the factor `2` of Garoufalidis against the
factor `4`), and their independence of the diagram chosen for the knot.
-/

namespace Slope

open Filter Topology Diagram LinkPoly

/-! ### The definitions, in the words of the sources -/

/-- The Jones slopes are the cluster points of `4 δ(n) / n²` for the highest degrees `δ(n)`. -/
theorem jonesSlopes_eq_clusterSlopes (D : PD) (o : D.Orientation) :
    jonesSlopes D o =
      clusterSlopes fun n => ((maxQDegree (coloredJonesRatio D o n) : ℚ) : ℝ) :=
  rfl

/-- The lower Jones slopes are the cluster points of `4 δ*(n) / n²` for the lowest degrees
`δ*(n)`. -/
theorem lowerJonesSlopes_eq_clusterSlopes (D : PD) (o : D.Orientation) :
    lowerJonesSlopes D o =
      clusterSlopes fun n => ((minQDegree (coloredJonesRatio D o n) : ℚ) : ℝ) :=
  rfl

/-- Motegi–Takata: a Jones slope is the limit of `4 δ(n) / n²` along a subsequence. -/
theorem mem_jonesSlopes_iff_exists_subseq (D : PD) (o : D.Orientation) (x : ℝ) :
    x ∈ jonesSlopes D o ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => 4 * ((maxQDegree (coloredJonesRatio D o (φ k)) : ℚ) : ℝ) /
        (φ k : ℝ) ^ 2) atTop (𝓝 x) :=
  mem_clusterSlopes_iff_exists_subseq _ x

/-- Motegi–Takata: a lower Jones slope is the limit of `4 δ*(n) / n²` along a subsequence. -/
theorem mem_lowerJonesSlopes_iff_exists_subseq (D : PD) (o : D.Orientation) (x : ℝ) :
    x ∈ lowerJonesSlopes D o ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => 4 * ((minQDegree (coloredJonesRatio D o (φ k)) : ℚ) : ℝ) /
        (φ k : ℝ) ^ 2) atTop (𝓝 x) :=
  mem_clusterSlopes_iff_exists_subseq _ x

/-! ### The unknot -/

/-- The unknot has the single Jones slope `0`. -/
theorem jonesSlopes_roundCircle (o : roundCircle.Orientation) :
    jonesSlopes roundCircle o = {0} := by
  rw [jonesSlopes_eq_clusterSlopes]
  have : (fun n => ((maxQDegree (coloredJonesRatio roundCircle o n) : ℚ) : ℝ)) =
      fun _ => 0 := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [coloredJonesRatio_zero, maxQDegree_zero, Rat.cast_zero]
    · rw [coloredJonesRatio_roundCircle o hn, maxQDegree_one, Rat.cast_zero]
  rw [this, clusterSlopes_zero]

/-- The unknot has the single lower Jones slope `0`. -/
theorem lowerJonesSlopes_roundCircle (o : roundCircle.Orientation) :
    lowerJonesSlopes roundCircle o = {0} := by
  rw [lowerJonesSlopes_eq_clusterSlopes]
  have : (fun n => ((minQDegree (coloredJonesRatio roundCircle o n) : ℚ) : ℝ)) =
      fun _ => 0 := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [coloredJonesRatio_zero, minQDegree_zero, Rat.cast_zero]
    · rw [coloredJonesRatio_roundCircle o hn, minQDegree_one, Rat.cast_zero]
  rw [this, clusterSlopes_zero]

/-! ### Adequate diagrams -/

/-- Futer–Kalfagianni–Purcell: a `B`-adequate diagram with `c₊` positive crossings has the
single Jones slope `2 c₊`. -/
theorem jonesSlopes_of_isBAdequate (D : PD) (o : D.Orientation) (hD : D.IsPlanar)
    (hB : D.IsBAdequate) :
    jonesSlopes D o =
      {2 * ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℝ)} :=
  clusterSlopes_maxQDegree_of_isBAdequate D o hD hB

/-- Futer–Kalfagianni–Purcell: an `A`-adequate diagram with `c₋` negative crossings has the
single lower Jones slope `-2 c₋`. -/
theorem lowerJonesSlopes_of_isAAdequate (D : PD) (o : D.Orientation) (hD : D.IsPlanar)
    (hA : D.IsAAdequate) :
    lowerJonesSlopes D o =
      {-2 * ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℝ)} :=
  clusterSlopes_minQDegree_of_isAAdequate D o hD hA

/-! ### The trefoils and the figure-eight knot -/

/-- The right-handed trefoil, the torus knot `T(2,3)`, has the Jones slope `6 = 2 · 3`. -/
theorem jonesSlopes_trefoilRight :
    jonesSlopes Example.trefoilRight Example.trefoilRightOrientation = {6} := by
  rw [jonesSlopes_of_isBAdequate _ _ (by decide) (by decide)]
  have : (Finset.univ.filter fun c : Fin Example.trefoilRight.numCrossings =>
      Example.trefoilRight.sign Example.trefoilRightOrientation c = 1).card = 3 := by decide
  rw [this]
  norm_num

/-- The right-handed trefoil has the lower Jones slope `0`. -/
theorem lowerJonesSlopes_trefoilRight :
    lowerJonesSlopes Example.trefoilRight Example.trefoilRightOrientation = {0} := by
  rw [lowerJonesSlopes_of_isAAdequate _ _ (by decide) (by decide)]
  have : (Finset.univ.filter fun c : Fin Example.trefoilRight.numCrossings =>
      Example.trefoilRight.sign Example.trefoilRightOrientation c = -1).card = 0 := by decide
  rw [this]
  norm_num

/-- The left-handed trefoil has the Jones slope `0`. -/
theorem jonesSlopes_trefoilLeft :
    jonesSlopes Example.trefoilLeft Example.trefoilLeftOrientation = {0} := by
  rw [jonesSlopes_of_isBAdequate _ _ (by decide) (by decide)]
  have : (Finset.univ.filter fun c : Fin Example.trefoilLeft.numCrossings =>
      Example.trefoilLeft.sign Example.trefoilLeftOrientation c = 1).card = 0 := by decide
  rw [this]
  norm_num

/-- The left-handed trefoil has the lower Jones slope `-6`: the two sets of the mirror image are
the negatives of the two sets of the knot, exchanged. -/
theorem lowerJonesSlopes_trefoilLeft :
    lowerJonesSlopes Example.trefoilLeft Example.trefoilLeftOrientation = {-6} := by
  rw [lowerJonesSlopes_of_isAAdequate _ _ (by decide) (by decide)]
  have : (Finset.univ.filter fun c : Fin Example.trefoilLeft.numCrossings =>
      Example.trefoilLeft.sign Example.trefoilLeftOrientation c = -1).card = 3 := by decide
  rw [this]
  norm_num

/-- The figure-eight knot has the Jones slope `4`. -/
theorem jonesSlopes_figureEight :
    jonesSlopes Example.figureEight Example.figureEightOrientation = {4} := by
  rw [jonesSlopes_of_isBAdequate _ _ (by decide) (by decide)]
  have : (Finset.univ.filter fun c : Fin Example.figureEight.numCrossings =>
      Example.figureEight.sign Example.figureEightOrientation c = 1).card = 2 := by decide
  rw [this]
  norm_num

/-- The figure-eight knot has the lower Jones slope `-4`. -/
theorem lowerJonesSlopes_figureEight :
    lowerJonesSlopes Example.figureEight Example.figureEightOrientation = {-4} := by
  rw [lowerJonesSlopes_of_isAAdequate _ _ (by decide) (by decide)]
  have : (Finset.univ.filter fun c : Fin Example.figureEight.numCrossings =>
      Example.figureEight.sign Example.figureEightOrientation c = -1).card = 2 := by decide
  rw [this]
  norm_num

/-- The two sets of Jones slopes differ, and they tell knots apart: the right-handed trefoil
against the unknot, the left-handed trefoil and the figure-eight knot. -/
theorem jonesSlopes_trefoilRight_ne :
    jonesSlopes Example.trefoilRight Example.trefoilRightOrientation ≠
        lowerJonesSlopes Example.trefoilRight Example.trefoilRightOrientation ∧
      jonesSlopes Example.trefoilRight Example.trefoilRightOrientation ≠
        jonesSlopes roundCircle roundCircleOrientation ∧
      jonesSlopes Example.trefoilRight Example.trefoilRightOrientation ≠
        jonesSlopes Example.trefoilLeft Example.trefoilLeftOrientation ∧
      jonesSlopes Example.trefoilRight Example.trefoilRightOrientation ≠
        jonesSlopes Example.figureEight Example.figureEightOrientation := by
  rw [jonesSlopes_trefoilRight, lowerJonesSlopes_trefoilRight, jonesSlopes_roundCircle,
    jonesSlopes_trefoilLeft, jonesSlopes_figureEight]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · intro h
    have := Set.singleton_eq_singleton_iff.mp h
    norm_num at this

/-! ### The mirror image -/

/-- For the mirror image the lowest power of `q` in the coloured Jones polynomial of colour `n` is
minus the highest power for the diagram: `δ*_{K*}(n) = -δ_K(n)`. -/
theorem minQDegree_coloredJonesRatio_mirror (D : PD) (o : D.Orientation)
    (o' : D.mirror.Orientation) (h : o'.out = o.out) (n : ℕ) :
    minQDegree (coloredJonesRatio D.mirror o' n) = -maxQDegree (coloredJonesRatio D o n) := by
  have hm : coloredJones D.mirror o' n = LaurentPolynomial.invert (coloredJones D o n) :=
    coloredJonesSum_unit_T_mirror D o o' h n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [coloredJonesRatio_zero, coloredJonesRatio_zero, minQDegree_zero, maxQDegree_zero, neg_zero]
  by_cases h0 : coloredJones D o n = 0
  · have h1 : coloredJonesRatio D o n = 0 := by
      rw [coloredJonesRatio_eq_div, h0, map_zero, zero_div]
    have h2 : coloredJonesRatio D.mirror o' n = 0 := by
      rw [coloredJonesRatio_eq_div, hm, h0, map_zero, map_zero, zero_div]
    rw [h1, h2, minQDegree_zero, maxQDegree_zero, neg_zero]
  · have h0' : coloredJones D.mirror o' n ≠ 0 := by
      rw [hm]
      intro hz
      exact h0 ((LaurentPolynomial.invert (R := ℤ)).injective (by rw [hz, map_zero]))
    rw [minQDegree_coloredJonesRatio _ _ hn h0', maxQDegree_coloredJonesRatio _ _ hn h0, hm,
      (qDegree_toRatFunc_invert _).2]
    ring

/-- For the mirror image the highest power of `q` in the coloured Jones polynomial of colour `n`
is minus the lowest power for the diagram: `δ_{K*}(n) = -δ*_K(n)`. -/
theorem maxQDegree_coloredJonesRatio_mirror (D : PD) (o : D.Orientation)
    (o' : D.mirror.Orientation) (h : o'.out = o.out) (n : ℕ) :
    maxQDegree (coloredJonesRatio D.mirror o' n) = -minQDegree (coloredJonesRatio D o n) := by
  have hm : coloredJones D.mirror o' n = LaurentPolynomial.invert (coloredJones D o n) :=
    coloredJonesSum_unit_T_mirror D o o' h n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [coloredJonesRatio_zero, coloredJonesRatio_zero, minQDegree_zero, maxQDegree_zero, neg_zero]
  by_cases h0 : coloredJones D o n = 0
  · have h1 : coloredJonesRatio D o n = 0 := by
      rw [coloredJonesRatio_eq_div, h0, map_zero, zero_div]
    have h2 : coloredJonesRatio D.mirror o' n = 0 := by
      rw [coloredJonesRatio_eq_div, hm, h0, map_zero, map_zero, zero_div]
    rw [h1, h2, minQDegree_zero, maxQDegree_zero, neg_zero]
  · have h0' : coloredJones D.mirror o' n ≠ 0 := by
      rw [hm]
      intro hz
      exact h0 ((LaurentPolynomial.invert (R := ℤ)).injective (by rw [hz, map_zero]))
    rw [maxQDegree_coloredJonesRatio _ _ hn h0', minQDegree_coloredJonesRatio _ _ hn h0, hm,
      (qDegree_toRatFunc_invert _).1]
    ring

/-- Motegi–Takata: the lower Jones slopes of the mirror image are the negatives of the Jones
slopes of the knot, `js*(K*) = -js(K)`. -/
theorem lowerJonesSlopes_mirror (D : PD) (o : D.Orientation) (o' : D.mirror.Orientation)
    (h : o'.out = o.out) : lowerJonesSlopes D.mirror o' = {x | -x ∈ jonesSlopes D o} := by
  have e : lowerJonesSlopes D.mirror o' =
      clusterSlopes fun n => -((maxQDegree (coloredJonesRatio D o n) : ℚ) : ℝ) := by
    rw [lowerJonesSlopes_eq_clusterSlopes]
    congr 1
    funext n
    rw [minQDegree_coloredJonesRatio_mirror D o o' h n, Rat.cast_neg]
  rw [e, clusterSlopes_neg]
  rfl

/-- Motegi–Takata: the Jones slopes of the mirror image are the negatives of the lower Jones
slopes of the knot, `js(K*) = -js*(K)`. -/
theorem jonesSlopes_mirror (D : PD) (o : D.Orientation) (o' : D.mirror.Orientation)
    (h : o'.out = o.out) : jonesSlopes D.mirror o' = {x | -x ∈ lowerJonesSlopes D o} := by
  have e : jonesSlopes D.mirror o' =
      clusterSlopes fun n => -((minQDegree (coloredJonesRatio D o n) : ℚ) : ℝ) := by
    rw [jonesSlopes_eq_clusterSlopes]
    congr 1
    funext n
    rw [maxQDegree_coloredJonesRatio_mirror D o o' h n, Rat.cast_neg]
  rw [e, clusterSlopes_neg]
  rfl

/-! ### The orientation -/

/-- The Jones slopes depend on the orientation only through the writhe of the diagram. -/
theorem jonesSlopes_congr (D : PD) (o o' : D.Orientation) (h : D.writhe o = D.writhe o') :
    jonesSlopes D o = jonesSlopes D o' ∧ lowerJonesSlopes D o = lowerJonesSlopes D o' := by
  have e : ∀ n, coloredJonesRatio D o n = coloredJonesRatio D o' n := fun n => by
    unfold coloredJonesRatio coloredJones coloredJonesAt
    rw [h]
  constructor
  · unfold jonesSlopes
    simp only [e]
  · unfold lowerJonesSlopes
    simp only [e]

/-- The right-handed trefoil with the opposite orientation has the same Jones slopes `6` and `0`:
reversing a knot does not change the signs of its crossings. -/
theorem jonesSlopes_trefoilRight_rev :
    jonesSlopes Example.trefoilRight Example.trefoilRightOrientationRev = {6} ∧
      lowerJonesSlopes Example.trefoilRight Example.trefoilRightOrientationRev = {0} := by
  have h := jonesSlopes_congr Example.trefoilRight Example.trefoilRightOrientationRev
    Example.trefoilRightOrientation (by decide)
  rw [h.1, h.2]
  exact ⟨jonesSlopes_trefoilRight, lowerJonesSlopes_trefoilRight⟩

/-! ### Normalisations -/

/-- Kalfagianni–Tran: the Jones slopes may be read off the unnormalised coloured Jones
polynomials, with the value `[n]` on the unknot, when these do not vanish: their highest degrees
differ from `δ(n)` by `(n - 1) / 2`. -/
theorem jonesSlopes_eq_clusterSlopes_coloredJones (D : PD) (o : D.Orientation)
    (h : ∀ n : ℕ, 1 ≤ n → coloredJones D o n ≠ 0) :
    jonesSlopes D o =
      clusterSlopes fun n => ((maxQDegree (toRatFunc (coloredJones D o n)) : ℚ) : ℝ) := by
  rw [jonesSlopes_eq_clusterSlopes]
  refine clusterSlopes_congr_of_linear (C := 1 / 2) fun n hn => ?_
  rw [maxQDegree_coloredJonesRatio D o hn (h n hn)]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  rw [abs_le]
  constructor <;> linarith

/-- Kalfagianni–Tran: the lower Jones slopes may be read off the unnormalised coloured Jones
polynomials, when these do not vanish: their lowest degrees differ from `δ*(n)` by
`(n - 1) / 2`. -/
theorem lowerJonesSlopes_eq_clusterSlopes_coloredJones (D : PD) (o : D.Orientation)
    (h : ∀ n : ℕ, 1 ≤ n → coloredJones D o n ≠ 0) :
    lowerJonesSlopes D o =
      clusterSlopes fun n => ((minQDegree (toRatFunc (coloredJones D o n)) : ℚ) : ℝ) := by
  rw [lowerJonesSlopes_eq_clusterSlopes]
  refine clusterSlopes_congr_of_linear (C := 1 / 2) fun n hn => ?_
  rw [minQDegree_coloredJonesRatio D o hn (h n hn)]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  rw [abs_le]
  constructor <;> linarith

/-- Shifting the colour by one, as when the colour is the highest weight `n` of the
representation of dimension `n + 1`, gives the same set of Jones slopes. -/
theorem jonesSlopes_shift (D : PD) (o : D.Orientation) :
    {x | MapClusterPt x atTop fun n : ℕ =>
      4 * ((maxQDegree (coloredJonesRatio D o (n + 1)) : ℚ) : ℝ) / (n : ℝ) ^ 2} =
      jonesSlopes D o :=
  clusterSlopes_shift fun n => ((maxQDegree (coloredJonesRatio D o n) : ℚ) : ℝ)

/-- Shifting the colour by one gives the same set of lower Jones slopes. -/
theorem lowerJonesSlopes_shift (D : PD) (o : D.Orientation) :
    {x | MapClusterPt x atTop fun n : ℕ =>
      4 * ((minQDegree (coloredJonesRatio D o (n + 1)) : ℚ) : ℝ) / (n : ℝ) ^ 2} =
      lowerJonesSlopes D o :=
  clusterSlopes_shift fun n => ((minQDegree (coloredJonesRatio D o n) : ℚ) : ℝ)

/-- Garoufalidis's Jones slopes, the cluster points of `2 δ(n + 1) / n²` with the colour the
highest weight, are the halves of the Jones slopes. -/
theorem mem_jonesSlopes_iff_garoufalidis (D : PD) (o : D.Orientation) (x : ℝ) :
    MapClusterPt x atTop (fun n : ℕ =>
      2 * ((maxQDegree (coloredJonesRatio D o (n + 1)) : ℚ) : ℝ) / (n : ℝ) ^ 2) ↔
      2 * x ∈ jonesSlopes D o :=
  mem_clusterSlopes_iff_garoufalidis
    (fun n => ((maxQDegree (coloredJonesRatio D o n) : ℚ) : ℝ)) x

/-! ### Quasi-polynomial degrees -/

/-- Garoufalidis: if the highest degree is a quadratic quasi-polynomial
`a(n) n² + b(n) n + c(n)` for large colours, the Jones slopes are the numbers `4 a(n)`; there
are finitely many of them. -/
theorem jonesSlopes_of_eval (D : PD) (o : D.Orientation) (P : QuadraticQuasiPolynomial) (N : ℕ)
    (h : ∀ n : ℕ, N ≤ n → maxQDegree (coloredJonesRatio D o n) = P.eval n) :
    jonesSlopes D o = (Set.range fun n => ((4 * P.a n : ℚ) : ℝ)) ∧ (jonesSlopes D o).Finite := by
  have e : jonesSlopes D o = clusterSlopes fun n => (P.eval n : ℝ) := by
    rw [jonesSlopes_eq_clusterSlopes]
    refine clusterSlopes_congr_of_eventuallyEq ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [h n hn]
  rw [e]
  exact ⟨clusterSlopes_eval P, finite_clusterSlopes_eval P⟩

/-- If the lowest degree is a quadratic quasi-polynomial `a*(n) n² + b*(n) n + c*(n)` for large
colours, the lower Jones slopes are the numbers `4 a*(n)`; there are finitely many of them. -/
theorem lowerJonesSlopes_of_eval (D : PD) (o : D.Orientation) (P : QuadraticQuasiPolynomial)
    (N : ℕ) (h : ∀ n : ℕ, N ≤ n → minQDegree (coloredJonesRatio D o n) = P.eval n) :
    lowerJonesSlopes D o = (Set.range fun n => ((4 * P.a n : ℚ) : ℝ)) ∧
      (lowerJonesSlopes D o).Finite := by
  have e : lowerJonesSlopes D o = clusterSlopes fun n => (P.eval n : ℝ) := by
    rw [lowerJonesSlopes_eq_clusterSlopes]
    refine clusterSlopes_congr_of_eventuallyEq ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [h n hn]
  rw [e]
  exact ⟨clusterSlopes_eval P, finite_clusterSlopes_eval P⟩

/-- Motegi–Takata, Lemma 2.1: if the coloured Jones polynomials of `D` are the products of those
of `D₁` and of `D₂` for large colours, as for a connected sum, and the highest degrees for `D₁`
and `D₂` are quadratic quasi-polynomials, then every Jones slope of `D` is the sum of a Jones
slope of `D₁` and a Jones slope of `D₂`. -/
theorem jonesSlopes_subset_add_of_mul (D D₁ D₂ : PD) (o : D.Orientation) (o₁ : D₁.Orientation)
    (o₂ : D₂.Orientation) (P Q : QuadraticQuasiPolynomial) (N : ℕ)
    (hmul : ∀ n : ℕ, N ≤ n →
      coloredJonesRatio D o n = coloredJonesRatio D₁ o₁ n * coloredJonesRatio D₂ o₂ n)
    (h₁ : ∀ n : ℕ, N ≤ n → coloredJonesRatio D₁ o₁ n ≠ 0 ∧
      maxQDegree (coloredJonesRatio D₁ o₁ n) = P.eval n)
    (h₂ : ∀ n : ℕ, N ≤ n → coloredJonesRatio D₂ o₂ n ≠ 0 ∧
      maxQDegree (coloredJonesRatio D₂ o₂ n) = Q.eval n) :
    jonesSlopes D o ⊆ Set.image2 (fun x y => x + y) (jonesSlopes D₁ o₁) (jonesSlopes D₂ o₂) := by
  have e : jonesSlopes D o = clusterSlopes fun n => ((P.eval n + Q.eval n : ℚ) : ℝ) := by
    rw [jonesSlopes_eq_clusterSlopes]
    refine clusterSlopes_congr_of_eventuallyEq ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [hmul n hn, maxQDegree_mul (h₁ n hn).1 (h₂ n hn).1, (h₁ n hn).2, (h₂ n hn).2]
  have e₁ : jonesSlopes D₁ o₁ = clusterSlopes fun n => (P.eval n : ℝ) := by
    rw [jonesSlopes_eq_clusterSlopes]
    refine clusterSlopes_congr_of_eventuallyEq ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [(h₁ n hn).2]
  have e₂ : jonesSlopes D₂ o₂ = clusterSlopes fun n => (Q.eval n : ℝ) := by
    rw [jonesSlopes_eq_clusterSlopes]
    refine clusterSlopes_congr_of_eventuallyEq ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [(h₂ n hn).2]
  rw [e, e₁, e₂]
  exact clusterSlopes_eval_add P Q

/-! ### Independence of the diagram -/

open scoped Manifold in
/-- The set `js_K` belongs to the knot: two diagrams of isotopic knots of the 3-sphere have the
same Jones slopes, so the choice of the diagram of `K` does not matter. -/
theorem jonesSlopes_eq_of_isDiagramOfSphere
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB K') {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
    (hP : P.IsDiagramOfSphere o K) (hP' : P'.IsDiagramOfSphere o' K') :
    jonesSlopes P o = jonesSlopes P' o' := by
  unfold jonesSlopes coloredJonesRatio
  simp only [coloredJones_eq_of_isDiagramOfSphere hK hP hP']

open scoped Manifold in
/-- The set `js*_K` belongs to the knot: two diagrams of isotopic knots of the 3-sphere have the
same lower Jones slopes. -/
theorem lowerJonesSlopes_eq_of_isDiagramOfSphere
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB K') {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
    (hP : P.IsDiagramOfSphere o K) (hP' : P'.IsDiagramOfSphere o' K') :
    lowerJonesSlopes P o = lowerJonesSlopes P' o' := by
  unfold lowerJonesSlopes coloredJonesRatio
  simp only [coloredJones_eq_of_isDiagramOfSphere hK hP hP']

end Slope
