/-
A point of the Ptolemy variety determines a representation and has logarithms.
-/
import Canon.Lemmas.Ptolemy.Parametrisation
import Canon.Ptolemy.BlochElement

/-!
# What a point of the Ptolemy variety determines

For an ordered triangulation of a compact connected 3-manifold with collapsed boundary, which may
be empty and may have further vertices over interior points, every point of the Ptolemy variety
determines a representation up to conjugation, unipotent on the boundary, and has logarithms.

## Main results

* `Ptolemy.exists_determines`: the representation and its uniqueness.
* `Ptolemy.exists_isLogarithm`: logarithms exist.
-/

open scoped Manifold

universe u v

namespace Ptolemy

/-- A point of the variety has logarithms: the principal ones agree at identified points. -/
theorem exists_isLogarithm {τ : Type v} (g : TetrahedralGluing τ) {n : ℕ}
    {c : τ → Index n → ℂ} (hc : c ∈ variety g n) : ∃ ℓ, IsLogarithm g c ℓ :=
  ⟨fun t p => Complex.log (c t p), fun t p => Complex.exp_log (hc.2.1 t p),
    fun f p q h0 hq => congrArg Complex.log (hc.2.2.1 f p q h0 hq)⟩

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {τ : Type v}

/-- A point of the variety determines a representation, unipotent on the boundary and unique up
to conjugation among those of all decorations with its coordinates. -/
theorem exists_determines (g : TetrahedralGluing τ) (hord : g.IsOrdered)
    (h : g.space ≃ₜ BoundaryCollapse M)
    (hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices) (x₀ : M) {n : ℕ}
    {c : τ → Index n → ℂ} (hc : c ∈ variety g n) :
    ∃ ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin n) ℂ,
      FundamentalGroup.IsUnipotentOn ((𝓡∂ 3).boundary M) ρ ∧
      (∃ d : DecoratedRepresentation g (g.complementMap h hcone) x₀ n,
        d.IsGeneric ∧ d.HasCoordinates c ∧ d.rep = ρ) ∧
      ∀ d : DecoratedRepresentation g (g.complementMap h hcone) x₀ n, d.HasCoordinates c →
        ∃ a, ∀ p, d.rep p = a * ρ p * a⁻¹ := by
  obtain ⟨d, hgen, huni, hco⟩ :=
    g.exists_isUnipotentOn_hasCoordinates h hcone (y₀ := x₀) hord hc
  refine ⟨d.rep, huni, ⟨d, hgen, hco, rfl⟩, fun d' hd' => ?_⟩
  obtain ⟨a, ha, -⟩ := g.equivalent_of_hasCoordinates h hcone hord hc hco hd'
  exact ⟨a, ha⟩

end Ptolemy
