import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.ProjectiveDegree
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Existence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.CoreSlide
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Generators
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Presentation

/-!
# Computable presentations

A compatible triple whose class has a non-integral value on some closed curve has a computable
presentation: from any presentation, either the link is empty and a strand is coloured by a
projective module, or the new cores are moved until no degree is integral. So such a triple has a
value of the invariant when `r` is not divisible by four.

## Main results

* `Canon.ColouredTriple.IsReadBy.exists_isReadBy_computable`
* `Canon.ColouredTriple.exists_isComputable`
* `Canon.ColouredTriple.exists_isCGPInvariant`
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff

namespace Canon

open UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace ColouredTriple

variable {r : ℕ} [r.AtLeastTwo]

/-- A compatible triple read from space whose class has a non-integral value either is read by an
empty link and has a projective strand, or is read by a non-empty link with no integral degree. -/
theorem IsReadBy.exists_isReadBy_computable {X : ColouredTriple r} {L : SpatialFramedLink}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → X.manifold.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier} {G : SpaceRibbonGraph r}
    {g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (hR : X.IsReadBy L ψ G g)
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ)
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber) (hX : X.IsCompatible)
    (hω : ∃ γ : C(Circle, ↥X.graph.imageᶜ),
      ∀ m : ℤ, X.omega (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ)) :
    (X.HasProjectiveEdge ∧ L.numComponents = 0) ∨
      ∃ (L' : SpatialFramedLink) (τ' : Fin L'.numComponents → ℝ × ℂ → E3)
        (ψ' : SphereThree → X.manifold.carrier)
        (σ' : Fin L'.numComponents → ℝ × ℂ → X.manifold.carrier) (G' : SpaceRibbonGraph r)
        (g' : Fin L'.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
        L'.numComponents ≠ 0 ∧ L'.toLink.HasTubeFramings τ' L'.framingNumber ∧
        L'.toLink.IsSurgeryGluing X.manifold.orientation τ' ψ' σ' ∧ X.IsReadBy L' ψ' G' g' ∧
          ∀ i (m : ℤ), g' i ≠ QuotientAddGroup.mk (m : ℂ) := by
  obtain ⟨γ₀, hγ₀⟩ := hω
  rcases hR.exists_degree_notMem_or_meridian hX hg (notMem_integralDegrees.2 hγ₀) with
    ⟨a, ha⟩ | ⟨e, φ, μ, hl, hi, hm, -, hloop, hμ, hμS⟩
  · obtain ⟨L', τ', ψ', σ', G', g', hn, hτ', hg', hR', hI⟩ :=
      hR.exists_isReadBy_of_degree hg hτ ha
    exact .inr ⟨L', τ', ψ', σ', G', g', hn ▸ a.pos.ne', hτ', hg', hR', fun i =>
      notMem_integralDegrees.1 (hI i)⟩
  by_cases hn : L.numComponents = 0
  · refine .inl ⟨⟨e, projective_of_weightDegree (fun ⟨n, hn⟩ => ?_) (hX e μ hloop)⟩, hn⟩
    exact notMem_integralDegrees.1 hμS n hn.symm
  · obtain ⟨ψ', σ', G', g', hg', hR', hI⟩ := hR.exists_isReadBy_of_meridian hg hl hi hm hμ hμS
    exact .inr ⟨L, τ, ψ', σ', G', g', hn, hτ, hg', hR', fun i => notMem_integralDegrees.1 (hI i)⟩

/-- A connected compatible triple whose class has a non-integral value on some closed curve has a
computable presentation. -/
theorem exists_isComputable (X : ColouredTriple r) (hc : ConnectedSpace X.manifold.carrier)
    (hX : X.IsCompatible)
    (hω : ∃ γ : C(Circle, ↥X.graph.imageᶜ),
      ∀ m : ℤ, X.omega (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ)) :
    ∃ (D : SurgeryRibbonDiagram r) (g : Fin D.numSurgery → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (L : SpatialFramedLink), D.Presents X g L ∧ D.IsComputable X g := by
  obtain ⟨L, τ, ψ, σ, G, g, hτ, hg, hR⟩ := X.exists_surgery_isReadBy hc
  rcases hR.exists_isReadBy_computable hg hτ hX hω with
    ⟨he, hn⟩ | ⟨L', τ', ψ', σ', G', g', hn, hτ', hg', hR', hgI⟩
  · obtain ⟨D, num, h⟩ := SurgeryRibbonDiagram.exists_presents_of_isReadBy hτ hg hR
    exact ⟨D, _, L, h, ⟨L, h⟩, .inr ⟨(Fin.equiv_iff_eq.1 ⟨num⟩).symm.trans hn, he⟩⟩
  · obtain ⟨D, num, h⟩ := SurgeryRibbonDiagram.exists_presents_of_isReadBy hτ' hg' hR'
    exact ⟨D, _, L', h, ⟨L', h⟩, .inl ⟨(Fin.equiv_iff_eq.1 ⟨num⟩) ▸ hn,
      fun i => hgI (num.symm i)⟩⟩

/-- For `r` not divisible by four a connected compatible triple whose class has a non-integral
value on some closed curve has a value. -/
theorem exists_isCGPInvariant (hr : ¬ 4 ∣ r)
    (X : ColouredTriple r) (hc : ConnectedSpace X.manifold.carrier) (hX : X.IsCompatible)
    (hω : ∃ γ : C(Circle, ↥X.graph.imageᶜ),
      ∀ m : ℤ, X.omega (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ)) :
    ∃ x, X.IsCGPInvariant x := by
  obtain ⟨D, g, L, hP, hC⟩ := exists_isComputable X hc hX hω
  have hg : ∀ i (m : ℤ), g i ≠ QuotientAddGroup.mk (m : ℂ) := fun i => by
    rcases hC.2 with ⟨-, h⟩ | ⟨h, -⟩
    · exact h i
    · exact (Fin.cast h i).elim0
  choose α hα using fun i => QuotientAddGroup.mk_surjective (g i)
  obtain ⟨y, -, hy⟩ := exists_isCGPInvariant_of_presents hr X hX D g L hP hC
    (fun i => kirbyColour r (α i)) fun i =>
    ⟨α i, fun n e => hg i n (by rw [← hα i, e]), hα i, rfl⟩
  exact ⟨_, hy⟩

end ColouredTriple

end Canon

end
