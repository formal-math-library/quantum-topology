/-
The complex volume of a point of the Ptolemy variety, cone points off the vertices allowed, from
subdivisions.
-/
import Canon.Lemmas.Ptolemy.CollapseSignsPairing
import Canon.Lemmas.Ptolemy.RegulatorValue
import Canon.Lemmas.StatementNotions.Ptolemy.DeterminesOfCone
import Canon.Ptolemy.Proofs.DeterminesExists

/-!
# Induction on the cone points off the vertices

A triangulation `(g, h, ε)` of a collapsed manifold refines to another if every point with
logarithms passes to one of the other that determines the same representation and has the same
element. The regulator of the element is the Cheeger–Chern–Simons invariant when all cone points
are vertices; if every triangulation refines to one with all vertex maps trivial, and such a one
with a stray cone point to such a one with fewer, it is so for every triangulation.

## Main results

* `Ptolemy.isFlatConnectionValue_regulator_of_refinements`: the reduction.
-/

open scoped Manifold ContDiff Real

set_option maxSynthPendingDepth 3

universe u v

noncomputable section

namespace Ptolemy

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- The points over cone points that are no vertices. -/
def strayPoints {τ : Type v} (g : TetrahedralGluing τ) (h : g.space ≃ₜ BoundaryCollapse M) :
    Set g.space :=
  h ⁻¹' BoundaryCollapse.conePoints M \ g.idealVertices

/-- A triangulation with signs refines to another if every point of the variety with logarithms
passes to one that determines the same representation and has the same element. -/
def RefinesTo {x₀ : M} (n : ℕ) {τ τ' : Type v} [Fintype τ] [Fintype τ'] (g : TetrahedralGluing τ)
    (h : g.space ≃ₜ BoundaryCollapse M) (ε : τ → ℤ) (g' : TetrahedralGluing τ')
    (h' : g'.space ≃ₜ BoundaryCollapse M) (ε' : τ' → ℤ) : Prop :=
  ∀ (c ℓ : τ → Index n → ℂ) (hc : c ∈ variety g n) (hℓ : IsLogarithm g c ℓ)
    (ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin n) ℂ),
    Determines g h x₀ c ρ →
      ∃ (c' ℓ' : τ' → Index n → ℂ) (hc' : c' ∈ variety g' n) (hℓ' : IsLogarithm g' c' ℓ'),
        Determines g' h' x₀ c' ρ ∧ ∑ t, ε' t • simplexElement g' hc' hℓ' t =
          ∑ t, ε t • simplexElement g hc hℓ t

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡∂ 3) ∞ M]
  (o : Manifold.Orientation (𝓡∂ 3) M) {x₀ : M} {n : ℕ}

omit [T2Space M] [ConnectedSpace M] in
/-- There are finitely many stray points. -/
theorem finite_strayPoints {τ : Type v} (g : TetrahedralGluing τ)
    (h : g.space ≃ₜ BoundaryCollapse M) : (strayPoints g h).Finite :=
  (finite_conePoints.preimage h.injective.injOn).subset Set.sdiff_subset

/-- The regulator of the element is the invariant of the representation when no point is
stray. -/
theorem isFlatConnectionValue_regulator_of_strayPoints_eq_empty (hn : 2 ≤ n)
    {τ : Type v} [Fintype τ] {g : TetrahedralGluing τ} (hord : g.IsOrdered)
    {h : g.space ≃ₜ BoundaryCollapse M} (hstray : strayPoints g h = ∅) {ε : τ → ℤ}
    (hε : HasCollapseSigns o g h ε) {c ℓ : τ → Index n → ℂ} (hc : c ∈ variety g n)
    (hℓ : IsLogarithm g c ℓ) {ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin n) ℂ}
    (hρ : Determines g h x₀ c ρ) :
    Gauge.IsFlatConnectionValue o ρ
      (ExtendedBloch.regulatorHom (∑ t, ε t • simplexElement g hc hℓ t)) := by
  have hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices := fun p hp =>
    ⟨h.symm p, by
      by_contra hv
      exact (Set.eq_empty_iff_forall_notMem.1 hstray (h.symm p))
        ⟨by rwa [Set.mem_preimage, h.apply_symm_apply], hv⟩, h.apply_symm_apply p⟩
  obtain ⟨d, -, hco, rfl⟩ := (determines_iff_exists_decoration g h hcone).1 hρ
  exact isFlatConnectionValue_regulatorHom g o hord h hcone ε
    ((hasSigns_complementMap_iff_hasCollapseSigns hcone).2 ⟨hord, hε⟩) hn hc hℓ d hco

/-- **The regulator of the element is the invariant of the representation**, given that every
triangulation refines to one with trivial vertex maps, and one with trivial vertex maps and a
stray point to one with fewer. -/
theorem isFlatConnectionValue_regulator_of_refinements (hn : 2 ≤ n)
    (hunit : ∀ (τ : Type v) [Fintype τ] (g : TetrahedralGluing τ)
      (h : g.space ≃ₜ BoundaryCollapse M) (ε : τ → ℤ), g.IsOrdered → HasCollapseSigns o g h ε →
      ∃ (τ' : Type v) (_ : Fintype τ') (g' : TetrahedralGluing τ')
        (h' : g'.space ≃ₜ BoundaryCollapse M) (ε' : τ' → ℤ),
        (∀ f, g'.vertexMap f = 1) ∧ HasCollapseSigns o g' h' ε' ∧
          RefinesTo (x₀ := x₀) n g h ε g' h' ε')
    (hstep : ∀ (τ : Type v) [Fintype τ] (g : TetrahedralGluing τ)
      (h : g.space ≃ₜ BoundaryCollapse M) (ε : τ → ℤ), (∀ f, g.vertexMap f = 1) →
      HasCollapseSigns o g h ε → (strayPoints g h).Nonempty →
      ∃ (τ' : Type v) (_ : Fintype τ') (g' : TetrahedralGluing τ')
        (h' : g'.space ≃ₜ BoundaryCollapse M) (ε' : τ' → ℤ),
        (∀ f, g'.vertexMap f = 1) ∧ HasCollapseSigns o g' h' ε' ∧
          RefinesTo (x₀ := x₀) n g h ε g' h' ε' ∧
          (strayPoints g' h').ncard < (strayPoints g h).ncard)
    {τ : Type v} [Fintype τ] {g : TetrahedralGluing τ} (hord : g.IsOrdered)
    {h : g.space ≃ₜ BoundaryCollapse M} {ε : τ → ℤ} (hε : HasCollapseSigns o g h ε)
    {c ℓ : τ → Index n → ℂ} (hc : c ∈ variety g n) (hℓ : IsLogarithm g c ℓ)
    {ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin n) ℂ}
    (hρ : Determines g h x₀ c ρ) :
    Gauge.IsFlatConnectionValue o ρ
      (ExtendedBloch.regulatorHom (∑ t, ε t • simplexElement g hc hℓ t)) := by
  obtain ⟨τ₁, _, g₁, h₁, ε₁, hv, hε₁, href⟩ := hunit τ g h ε hord hε
  obtain ⟨c₁, ℓ₁, hc₁, hℓ₁, hρ₁, heq⟩ := href c ℓ hc hℓ ρ hρ
  rw [← heq]
  clear heq href hρ hℓ hc hε hord
  induction hk : (strayPoints g₁ h₁).ncard using Nat.strong_induction_on generalizing τ₁ with
  | _ k ih =>
  rcases (strayPoints g₁ h₁).eq_empty_or_nonempty with he | he
  · exact isFlatConnectionValue_regulator_of_strayPoints_eq_empty o hn
      (fun f b d _ _ hbd => by rw [hv f]; exact hbd) he hε₁ hc₁ hℓ₁ hρ₁
  · obtain ⟨τ', _, g', h', ε', hv', hε', href, hlt⟩ := hstep τ₁ g₁ h₁ ε₁ hv hε₁ he
    obtain ⟨c', ℓ', hc', hℓ', hρ', heq⟩ := href c₁ ℓ₁ hc₁ hℓ₁ ρ hρ₁
    rw [← heq]
    exact ih _ (hk ▸ hlt) τ' _ g' h' ε' hv' hε' c' ℓ' hc' hℓ' hρ' rfl

end Ptolemy

end
