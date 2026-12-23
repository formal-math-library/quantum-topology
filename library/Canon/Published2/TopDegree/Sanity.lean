import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.Diagram.BigonClasses
import Canon.Lemmas.FloerAnalysis.Diagram.SpherePairComplex
import Canon.Published2.TopDegree
import Canon.Published2.WindingTriple

/-!
# Tests for generators of top degree

The real axis and the unit circle without `-i` cut a bigon out of the plane, with corners `-1` and
`1`.  The corner `-1` from which the bigon leads has top degree, the other has not, and none has if
the bigon contains the basepoint.  Two great circles of the sphere, with basepoints in the two
bigons from `-1` to `1`, have the point `1` as their generator of top degree.  In a pointed diagram
a generator of top degree has a non-negative relative grading over every other, and it is the top
generator of `WindingTriple` if no other has the same degree.
-/

namespace Published2.TopDegreeTests

open scoped ContDiff

open Complex HeegaardFloer HeegaardFloer.PlaneModel FloerAnalysis FloerAnalysis.BigonSymmetric

/-- Example. With the basepoint outside the bigon the corner `-1` has top degree. -/
theorem hasTopDegree_minusGen :
    HasTopDegree axisCurve circleCurve (fun _ : Fin 1 => -I / 2) minusGen := by
  refine ⟨minusGen.2, fun y hy => ?_⟩
  have hz : ‖-I / 2‖ < 1 ∧ (-I / 2).im < 0 := by norm_num
  obtain ⟨φ, μ, n, hμ, hn⟩ := exists_class (z := -I / 2) hz.2.ne hz.1.ne minusGen ⟨y, hy⟩
  have h0 := multiplicity_eq_off (.inl hz) minusGen ⟨y, hy⟩ φ
  refine ⟨φ, μ, fun _ k => ⟨h0 k, ?_⟩, hμ, ?_⟩
  · rintro rfl
    exact h0 n hn ▸ hn
  · rw [maslov_eq minusGen ⟨y, hy⟩ φ μ hμ, height_minusGen, height]
    split_ifs <;> norm_num

/-- Non-example. The corner `1` has not top degree: it lies one below the corner `-1`. -/
theorem not_hasTopDegree_plusGen (w : Fin 1 → ℂ) :
    ¬ HasTopDegree axisCurve circleCurve w plusGen := by
  rintro ⟨-, h⟩
  obtain ⟨φ, μ, -, hμ, h0⟩ := h minusGen minusGen.2
  have := maslov_eq plusGen minusGen φ μ hμ
  rw [height_minusGen, height_plusGen] at this
  omega

/-- Non-example. With the basepoint inside the bigon no class from `-1` to `1` avoids it, and the
corner `-1` has no relative grading over the other. -/
theorem not_hasTopDegree_minusGen :
    ¬ HasTopDegree axisCurve circleCurve (fun _ : Fin 1 => I / 2) minusGen := by
  rintro ⟨-, h⟩
  obtain ⟨φ, μ, hw, -, -⟩ := h plusGen plusGen.2
  obtain ⟨ψ, rfl⟩ := (classes genMinus genPlus).surjective φ
  obtain ⟨U, hU, -, hn⟩ := (ComplexTransport.hasClassMultiplicity_classEquiv_iff Φ.toHomeomorph
    (CoefficientDiffeomorph.plane_apply ω) axisCurve circleCurve (I / 2) ψ 0).1 ((hw 0 0).2 rfl)
  exact zero_ne_one (eq_one_of_hasMultiplicity_of_im_pos hU (by norm_num) (by norm_num) hn)

/-- Example. Of the two common points of two great circles of the sphere, with basepoints in the two
bigons that run from `-1` to `1`, the point `1` has top degree. -/
theorem hasTopDegree_plus : HasTopDegree (Set.range ∘ SpherePair.diagram.lower)
    (Set.range ∘ SpherePair.diagram.upper) SpherePair.diagram.w SpherePair.plus := by
  have hfree : ∀ (y : SpherePair.diagram.Generator)
      (φ : WhitneyClass (torus (Set.range ∘ SpherePair.diagram.lower))
        (torus (Set.range ∘ SpherePair.diagram.upper)) (SpherePair.plus :
          SymmetricProductSpace SpherePair.diagram.Surface SpherePair.diagram.d) y),
      (∀ i, IsClassMultiplicity (Set.range ∘ SpherePair.diagram.lower)
        (Set.range ∘ SpherePair.diagram.upper) (SpherePair.diagram.w i) φ 0) →
      IsWFree (Set.range ∘ SpherePair.diagram.lower) (Set.range ∘ SpherePair.diagram.upper)
        SpherePair.diagram.w φ := fun y φ h i k => by
    obtain ⟨n, -, -, hm⟩ := SpherePair.exists_turns SpherePair.plus y φ
    refine ⟨fun hk => ?_, fun hk => hk ▸ h i⟩
    exact (hm (![0, 3] i) k hk).trans (hm (![0, 3] i) 0 (h i)).symm
  refine ⟨SpherePair.plus.2, fun y hy => ?_⟩
  rcases SpherePair.generator_cases ⟨y, hy⟩ with e | e
  · obtain rfl : y = SpherePair.plus := congrArg Subtype.val e
    obtain ⟨φ, hφ⟩ := SpherePair.exists_constant_class SpherePair.curves_eq.1
      SpherePair.curves_eq.2 (p := SphereMaslov.pt 1) SpherePair.plus.2
    obtain ⟨n, -, hi, hm⟩ := SpherePair.exists_turns SpherePair.plus SpherePair.plus φ
    have h0 : ∀ j, 0 = n j := fun j => hm j 0 (hφ j)
    exact ⟨φ, 0, hfree SpherePair.plus φ fun i => hφ (![0, 3] i), (hi 0).2 (by simp [← h0]), le_rfl⟩
  · obtain rfl : y = SpherePair.minus := congrArg Subtype.val e
    obtain ⟨φ, hμ, hφ⟩ := SpherePair.exists_bigon_class SpherePair.curves_eq.1
      SpherePair.curves_eq.2 1 (p := SphereMaslov.pt 1) (q := SphereMaslov.pt (-1))
      (by simp [SphereMaslov.corner]) (by simp [SphereMaslov.corner])
    refine ⟨φ, 1, hfree SpherePair.minus φ fun i => ?_, hμ, zero_le_one⟩
    have := hφ (![0, 3] i)
    rwa [if_neg (by fin_cases i <;> decide)] at this

/-- Non-example. The point `-1` has not. -/
theorem not_hasTopDegree_minus : ¬ HasTopDegree (Set.range ∘ SpherePair.diagram.lower)
    (Set.range ∘ SpherePair.diagram.upper) SpherePair.diagram.w SpherePair.minus := fun h => by
  obtain ⟨φ, μ, hw, hμ, h0⟩ := h.2 SpherePair.plus SpherePair.plus.2
  have := SpherePair.maslovDifference_eq hμ fun i => (hw i 0).2 rfl
  rw [SpherePair.grade_plus, SpherePair.grade_minus, maslovDifference] at this
  simp at this
  omega

/-- Property. In a pointed diagram a generator of top degree has a non-negative relative Maslov
grading over every generator. -/
theorem exists_hasDegreeDifference {D : PointedDiagram} {x : D.Generator}
    (h : HasTopDegree (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w x) (y : D.Generator) :
    ∃ m, 0 ≤ m ∧ D.HasDegreeDifference x y m := by
  obtain ⟨φ, μ, hw, hμ, h0⟩ := h.2 y y.2
  exact ⟨μ, h0, φ, μ, 0, hμ, fun i => (hw i 0).2 rfl, by simp [maslovDifference]⟩

/-- Link. Let the degrees of the generators of a pointed diagram come from a function `M`, and let
`θ` be joined to every generator by a class that avoids the basepoints.  Then `θ` is the top
generator in the sense of `WindingTriple.HasTopDegree` exactly when it has top degree and no other
generator has the same degree. -/
theorem windingTriple_hasTopDegree_iff {D : PointedDiagram} {M : D.Generator → ℤ}
    (hM : ∀ x y m, D.HasDegreeDifference x y m → M x - M y = m) {θ : D.Generator}
    (hθ : ∀ y : D.Generator, ∃ (φ : WhitneyClass (torus (Set.range ∘ D.lower))
      (torus (Set.range ∘ D.upper)) (θ : SymmetricProductSpace D.Surface D.d) y) (μ : ℤ),
      IsWFree (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w φ ∧
        IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ μ) :
    WindingTriple.HasTopDegree D θ ↔
      HasTopDegree (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w θ ∧
        ∀ y, y ≠ θ → M y ≠ M θ := by
  have key : ∀ (y : D.Generator) (φ : WhitneyClass (torus (Set.range ∘ D.lower))
      (torus (Set.range ∘ D.upper)) (θ : SymmetricProductSpace D.Surface D.d) y) (μ : ℤ),
      IsWFree (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w φ →
      IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ μ →
        D.HasDegreeDifference θ y μ := fun y φ μ hw hμ =>
    ⟨φ, μ, 0, hμ, fun i => (hw i 0).2 rfl, by simp [maslovDifference]⟩
  constructor
  · intro h
    have h0 : ∀ y, y ≠ θ → M y < M θ := fun y hy => by
      obtain ⟨m, hm, h1⟩ := h y hy
      have := hM _ _ _ h1
      omega
    refine ⟨⟨θ.2, fun y hy => ?_⟩, fun y hy => (h0 y hy).ne⟩
    obtain ⟨φ, μ, hw, hμ⟩ := hθ ⟨y, hy⟩
    refine ⟨φ, μ, hw, hμ, ?_⟩
    have h1 := hM _ _ _ (key ⟨y, hy⟩ φ μ hw hμ)
    rcases eq_or_ne ⟨y, hy⟩ θ with e | e
    · rw [e] at h1
      omega
    · have := h0 _ e
      omega
  · rintro ⟨h, h'⟩ y hy
    obtain ⟨φ, μ, hw, hμ, h0⟩ := h.2 y y.2
    have h1 := key y φ μ hw hμ
    have h2 := hM _ _ _ h1
    have h3 := h' y hy
    exact ⟨μ, by omega, h1⟩

end Published2.TopDegreeTests
