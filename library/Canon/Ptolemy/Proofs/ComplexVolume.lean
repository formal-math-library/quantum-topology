/-
The regulator of the element of a Ptolemy point is the complex volume, cone points off the
vertices allowed.
-/
import Canon.Lemmas.FurtherNotions.ComplexVolume.ClassValue
import Canon.Ptolemy.Proofs.Determines
import Canon.Ptolemy.Proofs.Subdivision.Steps
import Canon.Ptolemy.Statements

/-!
# The complex volume of a point of the Ptolemy variety: proof

## Main results

* `Ptolemy.regulator_blochElement_eq_cheegerChernSimons_proved`: every point determines a
  boundary-unipotent representation, and the regulator carries its element to the
  Cheeger–Chern–Simons invariant.
-/

open scoped Manifold ContDiff Real

set_option maxSynthPendingDepth 3

universe u v

noncomputable section

namespace Ptolemy

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **Complex volume of a Ptolemy point.**

Route: the representation of a point and its uniqueness are
`Ptolemy.exists_determines_boundaryUnipotent` and `Ptolemy.Determines.exists_conj`; the signs are
`Ptolemy.existsUnique_hasCollapseSigns_of_compactSpace`. The element lies in the extended Bloch
group by `Ptolemy.sum_simplexElement_mem_blochGroup`; it does not depend on the logarithms by
`Ptolemy.sum_simplexElement_eq_of_isLogarithm`, with `ExtendedBloch.exists_chi` for the change of a
flattening, nor on the decoration by `Ptolemy.Determines.sum_simplexElement_eq`. The regulator is
defined on the group since it respects the lifted five-term relations
(`ExtendedBloch.fiveTermRelations_le_ker_regulatorSum`). Departures: all logarithms are changed at
once, where the source changes one and follows the parameters around an edge; decorations are
compared by five-term relations with auxiliary cosets (`Ptolemy.exists_homologous_scaled`), where
the source subdivides and changes them by diagonal matrices. The source proves the formula for the
Cheeger–Chern–Simons class on the homology of `SL(n, ℂ)`, by stability from `n = 2`, and defines
the class on relative homology by it. Here that class is an integral, and the regulator agrees
with it, up to faces, on cycles of decorated tetrahedra: first for gluings whose vertices contain
all cone points (`Ptolemy.isFlatConnectionValue_regulatorHom`), then for all gluings, refined by
barycentric subdivisions with chosen centres until that is so
(`Ptolemy.isFlatConnectionValue_regulator_of_refinements`). All flat connections of the
representation have the same value (`Gauge.IsFlatConnectionValue.eq_of_compactSpace`), that of the
class on its fundamental class (`Gauge.isCheegerChernSimonsInvariant_iff`). -/
theorem regulator_blochElement_eq_cheegerChernSimons_proved (o : Manifold.Orientation (𝓡∂ 3) M)
    {τ : Type v} [Fintype τ] (g : TetrahedralGluing τ)
    (hord : ∀ f b c, b ≠ f.2 → c ≠ f.2 → b < c → g.vertexMap f b < g.vertexMap f c)
    (h : g.space ≃ₜ BoundaryCollapse M) (x₀ : M) {n : ℕ} (hn : 2 ≤ n) :
    (∀ c ∈ variety g n, ∃ ρ,
      FundamentalGroup.IsUnipotentOn ((𝓡∂ 3).boundary M) ρ ∧ Determines g h x₀ c ρ ∧
      ∀ ρ', Determines g h x₀ c ρ' → ∃ a, ∀ p, ρ' p = a * ρ p * a⁻¹) ∧
    (∀ c ∈ variety g n, ∃ ℓ, IsLogarithm g c ℓ) ∧
    (∃! ε, HasCollapseSigns o g h ε) ∧
    ∀ ε (hε : HasCollapseSigns o g h ε),
      (∀ c (hc : c ∈ variety g n) ℓ (hℓ : IsLogarithm g c ℓ),
        blochElement g hε hc hℓ ∈ ExtendedBloch.blochGroup) ∧
      (∀ c (hc : c ∈ variety g n) ℓ (hℓ : IsLogarithm g c ℓ) ℓ' (hℓ' : IsLogarithm g c ℓ'),
        blochElement g hε hc hℓ = blochElement g hε hc hℓ') ∧
      (∀ c (hc : c ∈ variety g n) ℓ (hℓ : IsLogarithm g c ℓ)
          c' (hc' : c' ∈ variety g n) ℓ' (hℓ' : IsLogarithm g c' ℓ') ρ ρ',
        Determines g h x₀ c ρ → Determines g h x₀ c' ρ' →
          (∃ a, ∀ p, ρ' p = a * ρ p * a⁻¹) →
          blochElement g hε hc hℓ = blochElement g hε hc' hℓ') ∧
      ∃ R : ExtendedBloch.blochGroup →+ ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2),
        (∀ (x : ExtendedBloch.Cover →₀ ℤ)
            (hx : ExtendedBloch.PreBlochGroup.mk x ∈ ExtendedBloch.blochGroup),
          R ⟨ExtendedBloch.PreBlochGroup.mk x, hx⟩ =
            x.sum fun w k => k • ExtendedBloch.regulator w) ∧
        ∀ c (hc : c ∈ variety g n) ℓ (hℓ : IsLogarithm g c ℓ)
            (hB : blochElement g hε hc hℓ ∈ ExtendedBloch.blochGroup) ρ,
          Determines g h x₀ c ρ →
          {v | Gauge.IsCheegerChernSimonsInvariant o ρ v} =
            {R ⟨blochElement g hε hc hℓ, hB⟩} := by
  refine ⟨?A, ?B, ?C, ?D⟩
  case A =>
    intro c hc
    obtain ⟨ρ, hu, hρ⟩ := exists_determines_boundaryUnipotent hord h x₀ hc
    exact ⟨ρ, hu, hρ, fun ρ' hρ' => Determines.exists_conj hord hc hρ hρ'⟩
  case B => exact fun c hc => exists_isLogarithm g hc
  case C => exact existsUnique_hasCollapseSigns_of_compactSpace o g h
  case D =>
    intro ε hε
    have hsign := fun f => HasCollapseSigns.partner_eq_neg hord hε f
    refine ⟨fun c hc ℓ hℓ => sum_simplexElement_mem_blochGroup g ε hord hsign hc hℓ,
      fun c hc ℓ hℓ ℓ' hℓ' => sum_simplexElement_eq_of_isLogarithm g ε hord hsign hc hℓ hℓ',
      fun c hc ℓ hℓ c' hc' ℓ' hℓ' ρ ρ' hρ hρ' hconj =>
        Determines.sum_simplexElement_eq hn hord ε hsign hc hℓ hc' hℓ' hρ hρ' hconj, ?S⟩
    case S =>
      refine ⟨ExtendedBloch.regulatorHom.comp ExtendedBloch.blochGroup.subtype,
        fun x hx => ExtendedBloch.regulatorHom_mk x, ?_⟩
      intro c hc ℓ hℓ hB ρ hρ
      have hv := isFlatConnectionValue_regulator_of_refinements (o := o) hn
        (fun τ _ g h ε hord hε => exists_refinement_vertexMap_one hn hord hε)
        (fun τ _ g h ε hv hε hne => exists_refinement_strayPoints_lt hn hv hε hne)
        hord hε hc hℓ hρ
      change Gauge.IsFlatConnectionValue o ρ
        (ExtendedBloch.regulatorHom (blochElement g hε hc hℓ)) at hv
      generalize blochElement g hε hc hℓ = z at hB hv ⊢
      exact Set.ext fun v => Gauge.isCheegerChernSimonsInvariant_iff.trans
        ⟨fun hv' => hv'.eq_of_compactSpace hv, fun e => (show v = _ from e) ▸ hv⟩

end Ptolemy
