/-
Tests for the charts that boundary slice charts induce.
-/
import Canon.Published2.RegularDomain.Basic
import Canon.Published3.Manifold.InducedSliceChart
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tests for `Published3.inducedChart`

The induced chart is defined on the points of the subset in the domain of the slice chart and reads
off their last `k` coordinates. For the half-plane `x₀ = 0`, `0 ≤ x₁` of `ℝ³` it is `x ↦ (x₁, x₂)`.
Two charts that are induced on one subset differ by a smooth change of coordinates.
-/

namespace Published3.InducedSliceChartSanity

open Published2.Submanifold Set
open scoped Manifold ContDiff

variable {n k : ℕ} [NeZero k] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {c : Fin n} {S : Set M}
  {φ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- Value. The induced chart reads off the coordinates from the number `c` on. -/
theorem chart_apply (h : IsBoundarySliceChart φ S c (Iio c)) (hk : (c : ℕ) + k = n) (p₀ p : S)
    (hp : (p : M) ∈ φ.source) (i : Fin k) (j : Fin n) (hj : (j : ℕ) = c + i) :
    (inducedChart h hk p₀ p).1 i = φ p j := by
  have h1 := ofLastCoordinates_symm h hk hp p.2
  have h2 := lastCoordinates_ofLastCoordinates hk (inducedChart h hk p₀ p).1
  change ofLastCoordinates hk (inducedChart h hk p₀ p).1 = φ p at h1
  rw [h1] at h2
  rw [← h2]
  exact congrArg (φ p) (Fin.ext hj).symm

/-- Property. The domain of the induced chart consists of the points of `S` in the domain of `φ`. -/
theorem mem_source_chart (h : IsBoundarySliceChart φ S c (Iio c)) (hk : (c : ℕ) + k = n)
    (p₀ p : S) :
    p ∈ (inducedChart h hk p₀).source ↔ (p : M) ∈ φ.source :=
  Iff.rfl

/-- Example. The half-plane `x₀ = 0`, `0 ≤ x₁` of `ℝ³` is flat already: its induced chart is defined
everywhere, at the points of the edge too, and it is `x ↦ (x₁, x₂)`. -/
theorem chart_halfPlane (S : Set (EuclideanSpace ℝ (Fin 3))) (hS : S = {x | x 0 = 0 ∧ 0 ≤ x 1}) :
    ∃ h : IsBoundarySliceChart (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 3))) S 1 (Iio 1),
      ∀ p₀ p : S, p ∈ (inducedChart (k := 2) h rfl p₀).source ∧
        (inducedChart (k := 2) h rfl p₀ p).1 0 = p.1 1 ∧
        (inducedChart (k := 2) h rfl p₀ p).1 1 = p.1 2 := by
  have h : IsBoundarySliceChart (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 3))) S 1
      (Iio 1) := by
    refine ⟨(contDiffGroupoid ∞ (𝓡 3)).id_mem_maximalAtlas, by simp, fun y _ => ?_⟩
    rw [hS]
    simp [and_comm]
  exact ⟨h, fun p₀ p => ⟨trivial, chart_apply h rfl p₀ p trivial 0 1 rfl,
    chart_apply h rfl p₀ p trivial 1 2 rfl⟩⟩

/-- Half of the next test: the change of coordinates is smooth in one direction. -/
theorem property_transition (h : IsBoundarySliceChart φ S c (Iio c))
    (h' : IsBoundarySliceChart ψ S c (Iio c))
    (hk : (c : ℕ) + k = n) (p₀ p₁ : S) :
    (contDiffPregroupoid ∞ (𝓡∂ k)).property
      ((inducedChart h hk p₀).symm.trans (inducedChart h' hk p₁))
      ((inducedChart h hk p₀).symm.trans (inducedChart h' hk p₁)).source := by
  have hc := StructureGroupoid.compatible_of_mem_maximalAtlas h.1 h'.1
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hc
  have hc1 : ContDiffOn ℝ ∞ (ψ ∘ φ.symm) (φ.symm.trans ψ).source := by
    simpa [contDiffPregroupoid] using hc.1
  have hs : ContDiff ℝ ∞ (ofLastCoordinates hk : EuclideanSpace ℝ (Fin k) → _) := by
    rw [contDiff_euclidean]
    intro i
    by_cases hi : (c : ℕ) ≤ i
    · have e : (fun y : EuclideanSpace ℝ (Fin k) => ofLastCoordinates hk y i) =
          fun y => y ⟨i - c, by omega⟩ := funext fun y => dif_pos hi
      rw [e]
      fun_prop
    · have e : (fun y : EuclideanSpace ℝ (Fin k) => ofLastCoordinates hk y i) = fun _ => 0 :=
        funext fun y => dif_neg hi
      rw [e]
      exact contDiff_const
  have hr : ContDiff ℝ ∞ (lastCoordinates hk : EuclideanSpace ℝ (Fin n) → _) := by
    rw [contDiff_euclidean]
    intro i
    change ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin n) => z ⟨c + i, by omega⟩
    fun_prop
  have key : ∀ x ∈ (𝓡∂ k).symm ⁻¹'
      ((inducedChart h hk p₀).symm.trans (inducedChart h' hk p₁)).source ∩
      Set.range (𝓡∂ k), ofLastCoordinates hk x ∈ (φ.symm.trans ψ).source ∧
        ((𝓡∂ k) ∘ ((inducedChart h hk p₀).symm.trans (inducedChart h' hk p₁)) ∘ (𝓡∂ k).symm) x =
          lastCoordinates hk (ψ (φ.symm (ofLastCoordinates hk x))) := by
    rintro _ ⟨hx, y, rfl⟩
    rw [Set.mem_preimage, (𝓡∂ k).left_inv] at hx
    have hy : ofLastCoordinates hk y.1 ∈ φ.target := hx.1
    have hv : ((inducedChart h hk p₀).symm y : M) = φ.symm (ofLastCoordinates hk y.1) :=
      congrArg Subtype.val (dif_pos hy)
    have hy' : φ.symm (ofLastCoordinates hk y.1) ∈ ψ.source := by
      rw [← hv]
      exact hx.2
    refine ⟨⟨hy, hy'⟩, ?_⟩
    simp only [Function.comp_apply, (𝓡∂ k).left_inv]
    ext i
    refine (chart_apply h' hk p₁ ((inducedChart h hk p₀).symm y) hx.2 i ⟨c + i, by omega⟩
      rfl).trans ?_
    rw [hv]
    rfl
  exact ((hr.comp_contDiffOn (hc1.comp hs.contDiffOn fun x hx => hx)).mono fun x hx =>
    (key x hx).1).congr fun x hx => (key x hx).2

/-- Property. Two boundary slice charts for one subset induce charts that are smoothly compatible,
so that these charts make the subset a smooth manifold with boundary. -/
theorem chart_compatible (h : IsBoundarySliceChart φ S c (Iio c))
    (h' : IsBoundarySliceChart ψ S c (Iio c))
    (hk : (c : ℕ) + k = n) (p₀ p₁ : S) :
    (inducedChart h hk p₀).symm.trans (inducedChart h' hk p₁) ∈ contDiffGroupoid ∞ (𝓡∂ k) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  exact ⟨property_transition h h' hk p₀ p₁, property_transition h' h hk p₁ p₀⟩

/-- Link. For a regular domain, a submanifold with boundary of codimension zero, the induced chart
is the chart `Published2.IsRegularDomain.halfSpaceChart`. -/
theorem halfSpaceChart_eqOnSource [NeZero n] {D : Set M} (h : IsBoundarySliceChart φ D 0 ∅)
    (h' : IsBoundarySliceChart φ D 0 (Iio 0)) (hn : ((0 : Fin n) : ℕ) + n = n) (p₀ : D) :
    Published2.IsRegularDomain.halfSpaceChart h p₀ ≈ inducedChart h' hn p₀ :=
  ⟨rfl, fun p _ => congrArg (𝓡∂ n).symm
    (PiLp.ext fun i => congrArg (φ p) (Fin.ext (by simp)) : φ p = lastCoordinates hn (φ p))⟩

end Published3.InducedSliceChartSanity
