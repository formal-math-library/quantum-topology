/-
Hyperbolic structures on the quotients of hyperbolic space.
-/
import Canon.Hyperbolic.HyperbolicManifold
import Canon.Lemmas.Hyperbolic.ManifoldStructure
import Canon.Lemmas.Links3.Hyperbolic.CoveringStructure

/-!
# Hyperbolic structures on the quotients of hyperbolic space

Let `p` be a covering of a space by hyperbolic space whose covering transformations are isometries,
such as the projection onto the quotient by a group of isometries that acts freely and properly
discontinuously. Then the base is a hyperbolic manifold: the local inverses of `p` are its charts.

## Main definitions

* `Published3.Hyperbolic.coveringStructure`: the hyperbolic structure on the base of an isometric
  covering by hyperbolic space.
-/

namespace Published3.Hyperbolic

open Topology _root_.Hyperbolic

/-- The hyperbolic structure on the base `M` of an isometric covering by hyperbolic space. Let `E`
be a metric space isometric to hyperbolic space `Hᵈ`, let a group `Γ` act on `E` by isometries and
let `p : E → M` be the covering projection of this action: its fibres are the orbits of `Γ`. The
charts of `M` are the homeomorphisms `φ` from open subsets of `M` onto open subsets of `Hᵈ` for
which the map `φ ∘ p` agrees near each point with an isometry of `E` onto `Hᵈ`. So the local
inverses of `p`, followed by an isometry of `E` onto `Hᵈ`, are charts.

See more: purcell-hyperbolic-knot-theory p.99 ; thurston-gt3m-notes p.45
Convention: hyperbolic space has any dimension and is given in any model, as a metric space `E` that is isometric to it; the structure is given by its maximal atlas. -/
def coveringStructure {d : ℕ} {E M Γ : Type*} [MetricSpace E] [TopologicalSpace M] [Group Γ]
    [MulAction Γ E] [IsIsometricSMul Γ E] (hE : Nonempty (E ≃ᵢ Space d)) {p : E → M}
    (hp : IsQuotientCoveringMap p Γ) : ManifoldStructure d M where
  atlas := {φ | ∀ e, p e ∈ φ.source → ∃ g : E ≃ᵢ Space d, ∀ᶠ e' in 𝓝 e, φ (p e') = g e'}
  exists_mem_atlas x := by
    obtain ⟨e, rfl⟩ := hp.surjective x
    obtain ⟨φ, he, -, hφ⟩ := exists_chart_of_isQuotientCoveringMap hE.some hp e
    exact ⟨φ, hφ, he⟩
  compatible φ hφ ψ hψ x hx := by
    obtain ⟨e, rfl⟩ := hp.surjective x
    obtain ⟨g, hg⟩ := hφ e hx.1
    obtain ⟨h, hh⟩ := hψ e hx.2
    refine ⟨g.symm.trans h, ?_⟩
    rw [← hp.isCoveringMap.isLocalHomeomorph.map_nhds_eq e]
    refine (hg.and hh).mono fun e' he' => ?_
    change ψ (p e') = h (g.symm (φ (p e')))
    rw [he'.1, he'.2, g.symm_apply_apply]
  maximal φ hφ e he := by
    obtain ⟨ψ, heψ, -, hψ⟩ := exists_chart_of_isQuotientCoveringMap hE.some hp e
    obtain ⟨h, hh⟩ := hψ e heψ
    obtain ⟨g, hg⟩ := hφ ψ hψ (p e) ⟨he, heψ⟩
    refine ⟨h.trans g, ?_⟩
    filter_upwards [hh, hp.isCoveringMap.continuous.continuousAt.eventually hg] with e' h1 h2
    rw [h2, h1]
    rfl
  t2Space := t2Space_of_isQuotientCoveringMap hp
  secondCountableTopology :=
    have := hE.some.toHomeomorph.secondCountableTopology
    secondCountableTopology_of_isQuotientCoveringMap hp

end Published3.Hyperbolic
