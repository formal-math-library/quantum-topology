import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Existence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Presentation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Drawn

/-!
# Values from readings

When a compatible triple is read from space by a link none of whose degrees is integral, with
either a component in the link or a projective strand in the triple, the normalised value of the
graph with Kirby coloured loops is a value of the invariant of the triple.

## Main results

* `Canon.ColouredTriple.IsReadBy.isCGPInvariant_valueWithLoops`
-/

noncomputable section

open Function

namespace Canon

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

/-- A generic reading of a compatible triple gives a value of its invariant. -/
theorem ColouredTriple.IsReadBy.isCGPInvariant_valueWithLoops {X : ColouredTriple r}
    {L : SpatialFramedLink} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {ψ : SphereThree → X.manifold.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier} {T : SpaceRibbonGraph r}
    {g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hR : X.IsReadBy L ψ T g) (hr : ¬ 4 ∣ r) (hX : X.IsCompatible)
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ)
    (hne : L.numComponents ≠ 0 ∨ X.HasProjectiveEdge)
    (hgen : ∀ i (m : ℤ), g i ≠ QuotientAddGroup.mk (m : ℂ))
    {Ω : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ}
    (hΩ : ∀ i, IsKirbyColour r (g i) (Ω i)) :
    X.IsCGPInvariant (L.normalizedValue r (T.valueWithLoops L.toFramedLink Ω)) := by
  obtain ⟨D, num, hD⟩ := SurgeryRibbonDiagram.exists_depicts L T hR.disjoint
  have hP := SurgeryRibbonDiagram.presents_of_isReadBy hτ hg hR hD
  have hn : L.numComponents = D.numSurgery := Fin.equiv_iff_eq.1 ⟨num⟩
  have hC : D.IsComputable X (g ∘ num.symm) := by
    refine ⟨⟨L, hP⟩, ?_⟩
    by_cases h0 : D.numSurgery = 0
    · exact .inr ⟨h0, hne.resolve_left fun h => h (hn.trans h0)⟩
    · exact .inl ⟨h0, fun i => hgen (num.symm i)⟩
  obtain ⟨y, hy, hv⟩ := exists_isCGPInvariant_of_presents hr X hX D _ L hP hC (Ω ∘ num.symm)
    fun i => hΩ (num.symm i)
  obtain rfl : T.valueWithLoops L.toFramedLink Ω = y :=
    (congrArg (T.valueWithLoops L.toFramedLink)
      (funext fun i => congrArg Ω (num.symm_apply_apply i).symm)).trans
      (valueWithLoops_eq_of_depicts D L num T.1 hD _ y hy.2).2
  exact hv

end Canon

end
