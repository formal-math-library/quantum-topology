/-
Tests for gauge fixings that agree at a seam.
-/
import Canon.Lemmas.StatementNotions.SeamAgreement.Disagreement
import Canon.Lemmas.StatementNotions.SeamAgreement.HalfPlanes
import Canon.StatementNotions.SeamAgreement

/-!
# Tests for gauge fixings that agree at a seam

Two pieces glued along a seam have gauge fixings that agree there.  On surfaces such propagators are
near the seam those of the lower and the upper half-plane.  In dimension two and above both have to
come from one metric.  Without a seam there is no condition.
-/

namespace StatementNotions.SeamAgreementSanity

open BVBFV Filter Set
open scoped Manifold Topology ComplexConjugate

section Agreement

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}

/-- **Without a seam any gauge fixings agree.** -/
theorem agreeAtSeam_of_isEmpty [IsEmpty G.S] (g₁ : GaugeFixing P₁) (g₂ : GaugeFixing P₂) :
    AgreeAtSeam G g₁ g₂ := by
  obtain ⟨N, e, r, h⟩ := exists_hasProductShape G
  exact ⟨N, e, r, h, fun s => isEmptyElim s⟩

variable (G) in
/-- **Two glued pieces have gauge fixings that agree at the seam.** -/
theorem exists_agreeAtSeam :
    ∃ (g₁ : GaugeFixing P₁) (g₂ : GaugeFixing P₂), AgreeAtSeam G g₁ g₂ := by
  obtain ⟨N, e, r, h⟩ := exists_hasProductShape G
  rcases isEmpty_or_nonempty G.S with hS | hS
  · obtain ⟨g₁⟩ := nonempty_gaugeFixing P₁
    obtain ⟨g₂⟩ := nonempty_gaugeFixing P₂
    exact ⟨g₁, g₂, agreeAtSeam_of_isEmpty _ _⟩
  · obtain ⟨g₁, g₂, hW⟩ := h.exists_gaugeFixing
    exact ⟨g₁, g₂, N, e, r, h, hW⟩

end Agreement

/-- **Both propagators have to come from one metric**: of two pairs of gauge fixings that agree at
the seam, the first of one and the second of the other need not agree. -/
theorem exists_not_agreeAtSeam {m : ℕ} {P₁ P₂ P : PolarisedManifold (m + 1)}
    (G : BoundaryGluing P₁ P₂ P) [Nonempty G.S] :
    ∃ (g₁ g₁' : GaugeFixing P₁) (g₂ g₂' : GaugeFixing P₂), AgreeAtSeam G g₁ g₂ ∧
      AgreeAtSeam G g₁' g₂' ∧ ¬AgreeAtSeam G g₁ g₂' :=
  StatementNotions.exists_not_agreeAtSeam G

section HalfPlanes

/-- Kontsevich's propagator on the lower half-plane, `d arg ((z - w) / (z - w̄)) / 2π`, at the
points `z` and `w` on the vectors `ζ` and `ω`. -/
noncomputable def lowerPropagator (z w ζ ω : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * ((ζ - ω) / (z - w) - (ζ - conj ω) / (z - conj w)).im

/-- Kontsevich's propagator on the upper half-plane, `d arg ((z - w) / (z̄ - w)) / 2π`. -/
noncomputable def upperPropagator (z w ζ ω : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * ((ζ - ω) / (z - w) - (conj ζ - ω) / (conj z - w)).im

/-- On a surface, the form `η` on pairs of points **is near the boundary point** `b` **like** the
form `K` on a half-plane, in the coordinate `Z` of tangent vectors: when two points approach `b` on
the rays `x` and `y` of the chart, `η` grows like the inverse distance, with the coefficient `K`. -/
def IsNearLike {P : PolarisedManifold 1} (b : P.M) (η : P.PairForm 1)
    (Z : EuclideanSpace ℝ (Fin 2) → ℂ) (K : ℂ → ℂ → ℂ → ℂ → ℝ) : Prop :=
  ∀ x y v w : EuclideanSpace ℝ (Fin 2), 0 ≤ x 0 → 0 ≤ y 0 → x ≠ y →
    Tendsto (fun ρ : ℝ => ρ * Manifold.formInChartB ((𝓡∂ 2).prod (𝓡∂ 2)) (b, b) η
        (extChartAt (𝓡∂ 2) b b + ρ • x, extChartAt (𝓡∂ 2) b b + ρ • y) fun _ => (v, w))
      (𝓝[>] 0) (𝓝 (K (Z x) (Z y) (Z v) (Z w)))

/-- **Half-planes.**  Two glued surfaces have gauge fixings that agree at the seam, and such
propagators are near each point of the seam like those of the lower and the upper half-plane, in a
complex coordinate of the tangent plane in which the pieces are these half-planes. -/
theorem agreeAtSeam_halfPlanes {P₁ P₂ P : PolarisedManifold 1} (G : BoundaryGluing P₁ P₂ P) :
    (∃ (g₁ : GaugeFixing P₁) (g₂ : GaugeFixing P₂), AgreeAtSeam G g₁ g₂) ∧
      ∀ (g₁ : GaugeFixing P₁) (g₂ : GaugeFixing P₂), AgreeAtSeam G g₁ g₂ → ∀ s,
        let b₁ := P₁.incl (G.seam₁ s)
        let b₂ := P₂.incl (G.seam₂ s)
        ∃ T : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ,
          let Z₁ := fun x => T (mfderiv (𝓡∂ 2) (𝓡∂ 2) (G.fold ∘ Sum.inl) b₁ x)
          let Z₂ := fun x => T (mfderiv (𝓡∂ 2) (𝓡∂ 2) (G.fold ∘ Sum.inr) b₂ x)
          (∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ x 0 → (Z₁ x).im ≤ 0 ∧ 0 ≤ (Z₂ x).im) ∧
            IsNearLike b₁ g₁.propagator Z₁ lowerPropagator ∧
            IsNearLike b₂ g₂.propagator Z₂ upperPropagator := by
  refine ⟨exists_agreeAtSeam G, fun g₁ g₂ h s => ?_⟩
  obtain ⟨T, hT⟩ := h.exists_coordinate s
  exact ⟨T, fun x hx => ⟨(hT x hx).1, (hT x hx).2.1⟩,
    fun x y v w hx hy hxy => ((hT x hx).2.2 y hy hxy v w).1,
    fun x y v w hx hy hxy => ((hT x hx).2.2 y hy hxy v w).2⟩

end HalfPlanes

end StatementNotions.SeamAgreementSanity
