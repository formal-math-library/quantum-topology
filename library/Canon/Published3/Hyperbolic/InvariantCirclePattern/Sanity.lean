/-
Tests for circle patterns that are invariant under a group.
-/
import Canon.Lemmas.Links3.Hyperbolic.GaussianCircles
import Canon.Published3.Hyperbolic.InvariantCirclePattern

/-!
# Invariant circle patterns: tests

* Example: the circles of radius `1 / √2` about the Gaussian integers are invariant under
  translations; on the torus they give a pattern of circles.
* Non-examples: the planes have to move with the vertices; a reflection is not allowed.
* The group acts on the graph by automorphisms.
* The trivial group gives nothing new, and a pattern stays invariant under a smaller group.
-/

namespace Published3.Hyperbolic

open _root_.Hyperbolic OrientedPlane

section Examples

/-- Example. **The circles of radius `1 / √2` about the Gaussian integers** form a pattern with the
square grid as its graph, which is invariant under the translations by Gaussian integers. -/
theorem isInvariantCirclePattern_gaussian :
    IsInvariantCirclePattern gaussianGrid gaussianTranslation gaussianPlane where
  toIsCirclePattern := isCirclePattern_gaussianPlane
  mem_orientationPreserving _ := translation_mem_orientationPreserving _
  side_smul := side_gaussianPlane_smul

/-- Non-example. The planes have to move with the vertices: the circles about the Gaussian integers
are not invariant if the translations of the grid do not move the points of hyperbolic space. -/
theorem not_isInvariantCirclePattern_one :
    ¬ IsInvariantCirclePattern gaussianGrid
      (1 : Multiplicative GaussianInt →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) gaussianPlane :=
  fun h => by
  have h1 : (gaussianPlane (1 + 0)).side (.mk 0 1 one_pos) =
      (gaussianPlane 0).side (.mk 0 1 one_pos) := h.side_smul (.ofAdd 1) 0 (.mk 0 1 one_pos)
  simpa using (side_gaussianPlane_eq_iff rfl).1 h1

/-- Non-example. The group preserves the orientation: a circle with its centre on the real line is
kept by the reflection in this line, but this does not count. -/
theorem not_isInvariantCirclePattern_reflection :
    ¬ IsInvariantCirclePattern ⊥ (zpowersHom _ _root_.Hyperbolic.reflection)
      fun _ : PUnit => gaussianPlane 0 := fun h => by
  have h1 := h.mem_orientationPreserving (.ofAdd 1)
  rw [zpowersHom_apply, toAdd_ofAdd, zpow_one] at h1
  exact reflection_notMem_orientationPreserving h1

end Examples

section Properties

variable {Γ V : Type*} [Group Γ] [MulAction Γ V] {G : SimpleGraph V}
  {φ : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {P : V → OrientedPlane}
  (h : IsInvariantCirclePattern G φ P)

include h in
/-- Property. **The group acts on the graph by automorphisms.** -/
theorem IsInvariantCirclePattern.adj_smul_iff (g : Γ) (v w : V) :
    G.Adj (g • v) (g • w) ↔ G.Adj v w := by
  have key : ∀ (g : Γ) {v w : V}, G.Adj v w → G.Adj (g • v) (g • w) := by
    intro g v w hvw
    by_contra hn
    have h1 := h.disjoint (fun he => hvw.ne (MulAction.injective g he)) hn
    have h2 := lorentzProduct_le_neg_one (u := P v) (v := P w) fun p => by
      simpa only [h.side_smul] using h1 (φ g p)
    rw [h.orthogonal hvw] at h2
    linarith
  exact ⟨fun hvw => by simpa using key g⁻¹ hvw, key g⟩

include h in
/-- Property. The pattern is invariant under every group that acts through the given one. -/
theorem IsInvariantCirclePattern.comp {Δ : Type*} [Group Δ] (f : Δ →* Γ) :
    letI := MulAction.compHom V f
    IsInvariantCirclePattern G (φ.comp f) P :=
  letI := MulAction.compHom V f
  { toIsCirclePattern := h.toIsCirclePattern
    mem_orientationPreserving := fun g => h.mem_orientationPreserving (f g)
    side_smul := fun g => h.side_smul (f g) }

/-- Property. Every pattern is invariant under the trivial group. -/
theorem isInvariantCirclePattern_iff_of_subsingleton [Subsingleton Γ] :
    IsInvariantCirclePattern G φ P ↔ IsCirclePattern G P := by
  refine ⟨fun h => h.toIsCirclePattern, fun h => ⟨h, fun g => ?_, fun g v p => ?_⟩⟩
  · rw [Subsingleton.elim g 1, map_one]
    exact one_mem _
  · rw [Subsingleton.elim g 1, map_one, one_smul]
    rfl

end Properties

end Published3.Hyperbolic
