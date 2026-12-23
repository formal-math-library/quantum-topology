import Canon.Cluster.Scattering.ClassicalConsistent.Sanity
import Canon.Cluster.Scattering.Consistent.Sanity
import Canon.Lemmas.Links3.Cluster.PathProduct
import Canon.Lemmas.Links3.Cluster.TwoCrossings
import Canon.Published3.Cluster.PathProduct

/-!
# Tests for the path-ordered product of a scattering diagram

The product is computed from any list of the crossings of the path, it is the identity along a path
that meets no wall, running the path backwards gives the inverse, and consistency says that it
depends only on the end points. For the two initial walls of type `A₂` the two paths from `(1, 2)`
to `(-2, -1)` that cross them in the two orders have different products.
-/

namespace Published3.Cluster

open _root_.Cluster ScatteringDiagram WallSanity DiagramSanity ConsistentSanity

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
variable {k : Type*} [CommRing k] {𝔇 : ScatteringDiagram B k} {γ : ℝ → ι → ℝ}

/-- The product is defined for every admissible path: the crossings can be listed, and every list of
the crossings to the order of `ν`, or to a higher order, gives the coefficient at `ν`. -/
theorem exists_isCrossingList_and_coeff_pathProduct (hγ : 𝔇.IsAdmissiblePath γ) (q : kˣ) (N : ℕ) :
    (∃ l, 𝔇.IsCrossingList γ N l) ∧ ∀ l, 𝔇.IsCrossingList γ N l →
      ∀ (m : ι → ℤ) (ν : ex →₀ ℕ), ν.degree ≤ N → MvPowerSeries.coeff ν (pathProduct 𝔇 q γ m) =
        MvPowerSeries.coeff ν (pathOrderedProduct q γ l m) :=
  ⟨hγ.exists_isCrossingList N, fun _ hl m _ hν => coeff_pathProduct hγ q hl hν m⟩

/-- Along a path that meets no wall the product is the identity. -/
theorem pathProduct_eq_one (hγ : 𝔇.IsAdmissiblePath γ)
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, γ t ∉ 𝔇.support) (q : kˣ) : pathProduct 𝔇 q γ = fun _ => 1 := by
  funext m
  ext ν
  have hl : 𝔇.IsCrossingList γ ν.degree [] := isCrossingList_nil 𝔇 γ _ fun z hz =>
    h z.1 ⟨hz.1, hz.2.1⟩ (Set.mem_biUnion hz.2.2.1 hz.2.2.2.2)
  rw [coeff_pathProduct hγ q hl le_rfl]
  rfl

/-- The product along the path run backwards is the inverse. -/
theorem pathProduct_reverse (hγ : 𝔇.IsAdmissiblePath γ) (q : kˣ) :
    crossingComp B (pathProduct 𝔇 q fun t => γ (1 - t)) (pathProduct 𝔇 q γ) = fun _ => 1 :=
  crossingComp_pathProduct_reverse hγ q

/-- Link with `Cluster.ScatteringDiagram.IsQuantumConsistent`: a scattering diagram is consistent
when the product depends only on the end points. -/
theorem isQuantumConsistent_iff (𝔇 : ScatteringDiagram B k) (q : kˣ) :
    𝔇.IsQuantumConsistent q ↔ ∀ γ γ' : ℝ → ι → ℝ, 𝔇.IsAdmissiblePath γ → 𝔇.IsAdmissiblePath γ' →
      γ 0 = γ' 0 → γ 1 = γ' 1 → pathProduct 𝔇 q γ = pathProduct 𝔇 q γ' :=
  isQuantumConsistent_iff_pathProduct 𝔇 q

/-- For `q = 1` the product is that of the classical wall-crossing automorphisms
`z ^ m ↦ z ^ m * f ^ (± ⟨n₀, m⟩)` of fixed data without multipliers. -/
theorem coeff_pathProduct_one_eq_classical (hγ : 𝔇.IsAdmissiblePath γ) {N : ℕ}
    {l : List (ℝ × Wall B k)} (hl : 𝔇.IsCrossingList γ N l) {ν : ex →₀ ℕ} (hν : ν.degree ≤ N)
    (m : ι → ℤ) : MvPowerSeries.coeff ν (pathProduct 𝔇 1 γ m) =
      MvPowerSeries.coeff ν (classicalPathOrderedProduct 1 γ l m) := by
  rw [coeff_pathProduct hγ 1 hl hν, ClassicalConsistentSanity.classicalPathOrderedProduct_one]

end General

/-- In the diagram of the line `x₁ = 0`, crossing the line towards its negative side maps
`z ^ (1, 0)` to a series with the term `z ^ (1, 1)`. -/
theorem coeff_pathProduct_lineCrossPath : ∀ q : ℚˣ,
    MvPowerSeries.coeff lineNormal (pathProduct _root_.Cluster.lineDiagram q lineCrossPath ![1, 0]) = 1 := by
  intro q
  have hl : _root_.Cluster.lineDiagram.IsCrossingList lineCrossPath lineNormal.degree
      [(1 / 2, lineWall)] := by
    rw [degree_lineNormal]
    refine lineDiagram_isCrossingList (ts := [1 / 2]) (List.pairwise_singleton _ _) fun t => ?_
    rw [List.mem_singleton]
    exact ⟨by rintro rfl; norm_num, fun h => by linarith [h.2.2]⟩
  have hs : SignType.sign (intPairing (wallNormal lineWall.normal) (deriv lineCrossPath (1 / 2))) =
      -1 := by
    rw [show deriv lineCrossPath (1 / 2) = ![-2, 1] from
        (hasDerivAt_linePath hasDerivAt_lineCross _).deriv,
      show lineWall.normal = lineNormal from rfl, intPairing_lineNormal, sign_eq_neg_one_iff]
    norm_num
  rw [coeff_pathProduct_of_pairwise_lt q hl (List.pairwise_singleton _ _), pathOrderedProduct_cons,
    _root_.Cluster.pathOrderedProduct_nil, crossingComp_one_left, hs]
  have h := lineWall.coeff_crossing_nsmul_of_series rfl q ![1, 0] 1
  rw [one_smul, show lineWall.normal = lineNormal from rfl, wallHeight_lineNormal] at h
  exact h.trans (crossingCoeff_one_one q)

/-- The crossings are composed in the order of time: in the diagram of type `A₂` the straight path
from `(1, 2)` to `(-2, -1)` crosses the first axis and then the second, and the image of
`z ^ (1, 0)` has the term `z ^ (0, 1)`, which the composite in the other order does not have. -/
theorem coeff_pathProduct_twoCrossings : ∀ q : ℚˣ,
    MvPowerSeries.coeff (Finsupp.single ⟨0, Finset.mem_univ 0⟩ 1 +
        Finsupp.single ⟨1, Finset.mem_univ 1⟩ 1) (pathProduct
      (GarsideBaxter.TwoExchangeable.diagram isArrow_lineB) q twoCrossings ![1, 0]) = 1 := fun q =>
  (coeff_pathProduct_of_pairwise_lt q (isCrossingList_twoCrossings (by simp))
    (by rw [List.pairwise_pair]; norm_num) _).trans (coeff_pathOrderedProduct_twoCrossings q)

/-- The two initial walls of type `A₂` lie on the two coordinate axes. -/
theorem a2Initial_cases : ∀ W ∈ a2Initial.walls,
    W = a2Wall1 ∨ W = a2Wall2 ∨ W = a2Wall3 ∨ W = a2Wall4 := by
  rintro W (rfl | rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

/-- The straight path from `(1, 2)` to `(-2, -1)` crosses the first wall and then the second: the
image of the monomial `z ^ (1, 0)` has the terms `z ^ (1, 1)`, from the first crossing, and
`z ^ (0, 1)`, from the second. -/
theorem coeff_pathProduct_diagonalPath : ∀ q : ℚˣ,
    MvPowerSeries.coeff (a2e 0) (pathProduct a2Initial q diagonalPath ![1, 0]) = 1 ∧
      MvPowerSeries.coeff (a2e 0 + a2e 1) (pathProduct a2Initial q diagonalPath ![1, 0]) = 1 := by
  intro q
  have hγ : a2Initial.IsAdmissiblePath diagonalPath :=
    isAdmissiblePath_diagonalPath _ a2Initial_cases
  have hl : a2Initial.IsCrossingList diagonalPath 2 [(1 / 3, a2Wall1), (2 / 3, a2Wall2)] :=
    a2Initial_isCrossingList_diagonalPath (by norm_num)
  have hne : ∀ i j : ℕ, i • a2e 0 + j • a2e 1 = a2e 0 → i = 1 ∧ j = 0 := fun i j h => by
    have h0 := DFunLike.congr_fun h ⟨0, Finset.mem_univ 0⟩
    have h1 := DFunLike.congr_fun h ⟨1, Finset.mem_univ 1⟩
    simp [a2e] at h0 h1
    exact ⟨h0, h1⟩
  constructor
  · rw [coeff_pathProduct hγ q hl (by simp [a2e]), pathOrderedProduct_pair,
      sign_deriv_diagonalPath_a2Wall1, sign_deriv_diagonalPath_a2Wall2,
      coeff_crossingComp_crossing a2Wall1 a2Wall2 q (-1) (-1) ![1, 0] (i₀ := 1) (j₀ := 0)
        (by rw [one_smul, zero_smul, add_zero]; rfl) fun i j h => hne i j h, one_smul, zero_smul,
      show a2Wall1.normal = a2e 0 from rfl, (a2Wall1_crossing_one q).2.1, coeff_crossing_zero,
      one_mul]
  · have hs : wallHeight a2Wall2.normal (![1, 0] + wallExponent a2B a2Wall1.normal) = 1 := by
      rw [show a2Wall2.normal = a2e 1 from rfl, show a2Wall1.normal = a2e 0 from rfl,
        a2_wallHeight_one, a2_wallExponent]
      simp [a2e]
    rw [coeff_pathProduct hγ q hl (by simp [a2e]), pathOrderedProduct_pair,
      sign_deriv_diagonalPath_a2Wall1, sign_deriv_diagonalPath_a2Wall2,
      coeff_crossingComp_crossing a2Wall1 a2Wall2 q (-1) (-1) ![1, 0] (i₀ := 1) (j₀ := 1)
        (by rw [one_smul, one_smul]; rfl) fun i j h => (a2e_nsmul_add_nsmul_eq_iff i j).1 h,
      one_smul, one_smul, show a2Wall1.normal = a2e 0 from rfl, (a2Wall1_crossing_one q).2.1,
      one_mul, show a2e 0 = a2Wall1.normal from rfl,
      coeff_crossing_normal_of_wallHeight_eq_one a2Wall2 q hs,
      show a2Wall2.series = 1 + PowerSeries.X from rfl]
    simp

/-- The lower path with the same end points crosses the second wall first, which fixes `z ^ (1, 0)`,
and then the first: the term `z ^ (0, 1)` is missing. So the product depends on the path. -/
theorem coeff_pathProduct_lowerPath : ∀ q : ℚˣ,
    MvPowerSeries.coeff (a2e 0 + a2e 1) (pathProduct a2Initial q lowerPath ![1, 0]) = 0 := by
  intro q
  rw [coeff_pathProduct (isAdmissiblePath_lowerPath _ a2Initial_cases) q
    (a2Initial_isCrossingList_lowerPath (N := 2) (by norm_num)) (by simp [a2e]),
    pathOrderedProduct_pair, sign_deriv_lowerPath_a2Wall1, sign_deriv_lowerPath_a2Wall2,
    coeff_crossingComp_of_eq_one _ _ (crossing_of_wallHeight_eq_zero a2Wall2 q (-1)
      (by rw [show a2Wall2.normal = a2e 1 from rfl, a2_wallHeight_one]; simp))]
  refine coeff_crossing_eq_zero a2Wall1 q (-1) _ fun j hj => ?_
  have h1 := DFunLike.congr_fun hj ⟨1, Finset.mem_univ 1⟩
  rw [show a2Wall1.normal = a2e 0 from rfl] at h1
  simp [a2e] at h1

/-- With the ray of `(1, -1)` the diagram of type `A₂` is consistent, and the two paths have the
same product, by the pentagon identity. -/
theorem pathProduct_a2Diagram_eq : ∀ q : ℚˣ,
    pathProduct a2Diagram q diagonalPath = pathProduct a2Diagram q lowerPath := by
  intro q
  have h : ∀ W ∈ a2Diagram.walls, W = a2Wall1 ∨ W = a2Wall2 ∨ W = a2Wall3 ∨ W = a2Wall4 := by
    rintro W (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  exact (isQuantumConsistent_iff a2Diagram q).1 (a2Diagram_isQuantumConsistent q) _ _
    (isAdmissiblePath_diagonalPath _ h) (isAdmissiblePath_lowerPath _ h)
    (by simp [diagonalPath, lowerPath]) (by simp [diagonalPath, lowerPath])

end Published3.Cluster
