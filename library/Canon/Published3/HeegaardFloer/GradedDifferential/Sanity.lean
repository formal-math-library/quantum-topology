import Canon.HeegaardFloer.InfinityImage.Witnesses.TwoWaves
import Canon.Published3.HeegaardFloer.GradedDifferential

/-!
# Tests of the relative grading of the complex `CF^∞`

* The value is `μ(φ) - 2 n_z(φ) + 2 i - 2 j` for every class `φ` of Whitney disks between the
  generators, and the values add up.
* The differential of `CF^∞` lowers the degree by one.
* The values on a diagram of the three-sphere with three generators.
-/

namespace Published3.GradedDifferentialSanity

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis

section Diagram

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}
  {G : Set D.Generator}
  (M M' : {M : D.Generator → ℤ // D.IsRelativeGrading G M ∧ D.gradingIndeterminacy G = 0})

/-- **Value**: the degree is `μ(φ) - 2 n_z(φ) + 2 i - 2 j` for every class `φ` between the
generators. -/
theorem infinityRelativeDegree_eq (p q : G × ℤ)
    (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
      (p.1.1 : D.SymProduct) (q.1.1 : D.SymProduct)) {μ n : ℤ}
    (hμ : IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ μ)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint φ n) :
    infinityRelativeDegree M p q = μ - 2 * n + 2 * p.2 - 2 * q.2 := by
  have h := (congrArg (fun d : ℕ => M.1 p.1 - M.1 q.1 ≡ μ - 2 * n [ZMOD d]) M.2.2).mp
    (M.2.1 _ p.1.2 _ q.1.2 φ μ n hμ hn)
  rw [infinityRelativeDegree, Int.modEq_zero_iff.1 h]

/-- **Value**: the variable `U`, which lowers the integer by one, lowers the degree by two. -/
theorem infinityRelativeDegree_self (x : G) (i j : ℤ) :
    infinityRelativeDegree M (x, i) (x, j) = 2 * i - 2 * j := by
  unfold infinityRelativeDegree
  ring

/-- **Law** of a relative grading. -/
theorem infinityRelativeDegree_add (p q r : G × ℤ) :
    infinityRelativeDegree M p q + infinityRelativeDegree M q r = infinityRelativeDegree M p r := by
  unfold infinityRelativeDegree
  ring

/-- The choice of `M` does not matter for generators that a class of Whitney disks joins. -/
theorem infinityRelativeDegree_congr (p q : G × ℤ)
    (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
      (p.1.1 : D.SymProduct) (q.1.1 : D.SymProduct)) :
    infinityRelativeDegree M p q = infinityRelativeDegree M' p q := by
  obtain ⟨μ, hμ, -⟩ := RelativeGradingSanity.existsUnique_isMaslovIndex D φ
  obtain ⟨n, hn, -⟩ := RelativeGradingSanity.existsUnique_multiplicity_basepoint D φ
  rw [infinityRelativeDegree_eq M p q φ hμ hn, infinityRelativeDegree_eq M' p q φ hμ hn]

/-- It is the difference of the degrees that the graded pieces of the homology use. -/
theorem infinityRelativeDegree_eq_levelDegree {L : Set ℤ} (p q : G × L) :
    infinityRelativeDegree M (p.1, p.2) (q.1, q.2) =
      levelDegree (fun x : G => M.1 x) p - levelDegree (fun x : G => M.1 x) q := by
  unfold infinityRelativeDegree levelDegree
  ring

/-- **Property**: the differential of `CF^∞` lowers the degree by one. -/
theorem infinityRelativeDegree_differential (or : D.Orientations) (J : D.StructurePath)
    {p q : G × Flavour.infinity.levels}
    (h : levelDifferential (integralCoefficients or J G) _ (Finsupp.single p 1) q ≠ 0) :
    infinityRelativeDegree M (p.1, p.2) (q.1, q.2) = 1 := by
  have := AnalyticDiagramSanity.finite_generator D
  have := (GradedTower.isGradedBy_integralCoefficients or J M.2.1 M.2.2).lowersByOne _ p q h
  rw [infinityRelativeDegree_eq_levelDegree]
  linarith

end Diagram

open TwoWaves FloerTheory.GenusOneExample

/-- **Example**: on a diagram of the three-sphere with the generators `a`, `b`, `c` the degree of
`[a, i]` is `1 + 2 i - 2 j` above that of `[b, j]`. -/
theorem infinityRelativeDegree_twoWaves (i j : ℤ) :
    infinityRelativeDegree ⟨degree, isRelativeGrading_degree Set.univ⟩
      (⟨generator 0, Set.mem_univ _⟩, i) (⟨generator 1, Set.mem_univ _⟩, j) =
        1 + 2 * i - 2 * j := by
  change degree (generator 0) - degree (generator 1) + 2 * i - 2 * j = _
  rw [degree_generator, degree_generator]
  rfl

end Published3.GradedDifferentialSanity
