import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Drawn

/-!
# A presentation read in space

A presentation of a triple gives the surgery gluing, the graph in space that it carries to that of
the triple, and the degrees of the link; a value of the diagram with Kirby colours is the value of
the graph with the link as loops of these colours.

## Main results

* `Canon.SurgeryRibbonDiagram.exists_read`
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Canon

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

/-- A presentation of a triple reads it in space, with the values of its diagram. -/
theorem SurgeryRibbonDiagram.exists_read {X : ColouredTriple r} {D : SurgeryRibbonDiagram r}
    {g : Fin D.numSurgery → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {L : SpatialFramedLink}
    (hP : D.Presents X g L) :
    ∃ (num : Fin L.numComponents ≃ Fin D.numSurgery) (G : SpaceRibbonGraph r)
      (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (ψ : SphereThree → X.manifold.carrier)
      (σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ ∧ X.IsReadBy L ψ G (g ∘ num) ∧
      (X.HasProjectiveEdge → G.HasProjectiveStrand) ∧
      ∀ (Ω : Fin D.numSurgery → UnrolledWeightModule r →₀ ℂ) (y : ℂ),
        D.IsKirbyColouredValue g Ω y → G.valueWithLoops L.toFramedLink (Ω ∘ num) = y := by
  obtain ⟨num, T, τ, ψ, σ, hD, hτ, hg, hT, hdeg⟩ := hP
  refine ⟨num, ⟨T, hD.1⟩, τ, ψ, σ, hτ, hg, ⟨hD.disjoint, hT, hdeg⟩, ?_, fun Ω y hy =>
    (valueWithLoops_eq_of_depicts D L num T hD Ω y hy.2).2⟩
  rintro ⟨e, he⟩
  obtain ⟨eL, eE, -, hL, hE, -⟩ := hT
  rcases e with e | e
  · obtain ⟨e, rfl⟩ := eL.surjective e
    exact ⟨.inl e, by
      show Projective (T.loopColour e)
      rw [← hL]
      exact he⟩
  · obtain ⟨e, rfl⟩ := eE.surjective e
    exact ⟨.inr e, by
      show Projective (T.edgeColour e)
      rw [← hE]
      exact he⟩

end Canon

end
