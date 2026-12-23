import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Basic

/-!
# Comparing two surgeries on the sphere

Two surgeries compare by a factor when the values with Kirby colours of one graph pulled back
along both differ by that factor.

## Main definitions

* `Canon.SphereSurgery.normalisation`
* `Canon.SphereSurgery.Compares`

## Main results

* `Canon.SpaceRibbonGraph.hasProjectiveStrand_of_isCarriedBy`
* `Canon.SpaceRibbonGraph.hasProjectiveStrand_withLoops`
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Canon

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

namespace SpaceRibbonGraph

/-- A graph carried onto another has the same colours, so a projective strand too. -/
lemma hasProjectiveStrand_of_isCarriedBy {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {G : SpaceRibbonGraph r} {f : EuclideanSpace ℝ (Fin 3) → N}
    {T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) N} (h : EmbeddedRibbonGraph.IsCarriedBy f G.1 T)
    (hT : ∃ e : T.Strand, Projective (T.strandColour e)) : G.HasProjectiveStrand := by
  obtain ⟨eL, eE, eC, hL, hE, -⟩ := h
  obtain ⟨e | e, he⟩ := hT
  · refine ⟨.inl (eL.symm e), ?_⟩
    simpa [EmbeddedRibbonGraph.strandColour, ← hL] using he
  · refine ⟨.inr (eE.symm e), ?_⟩
    simpa [EmbeddedRibbonGraph.strandColour, ← hE] using he

/-- The graph with loops has the projective strands of the graph. -/
lemma hasProjectiveStrand_withLoops {G : SpaceRibbonGraph r} (h : G.HasProjectiveStrand)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (c : Fin L.numComponents → UnrolledWeightModule r) (hd : Disjoint L.image G.1.image) :
    (G.withLoops L c hd).HasProjectiveStrand := by
  obtain ⟨e | e, he⟩ := h
  · refine ⟨.inl (Fin.natAdd L.numComponents e), ?_⟩
    show Projective (Fin.append c G.1.loopColour (Fin.natAdd L.numComponents e))
    rw [Fin.append_right]
    exact he
  · refine ⟨.inr (Fin.natAdd 0 e), ?_⟩
    show Projective (Sum.elim _ G.1.edgeColour (finSumFinEquiv.symm (Fin.natAdd 0 e)))
    rw [finSumFinEquiv_symm_apply_natAdd]
    exact he

end SpaceRibbonGraph

/-- The normalisation of a surgery of the sphere. -/
def SphereSurgery.normalisation (P : SphereSurgery) (r : ℕ) [r.AtLeastTwo] : ℂ :=
  deltaPlus r ^ P.link.sigmaPos * deltaMinus r ^ P.link.sigmaNeg

/-- The two surgeries compare by `c`: on one graph off both new cores their values differ by the
factor `c` whenever both colourings are defined. -/
def SphereSurgery.Compares (A B : SphereSurgery) (r : ℕ) [r.AtLeastTwo] (c : ℂ) : Prop :=
  ∀ (GA GB G' : SpaceRibbonGraph r)
    (θ : singularHomology 1 ↥G'.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (gA : Fin A.link.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (gB : Fin B.link.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (ΩA : Fin A.link.numComponents → UnrolledWeightModule r →₀ ℂ)
    (ΩB : Fin B.link.numComponents → UnrolledWeightModule r →₀ ℂ),
    (G'.sphereTriple θ).IsCompatible → G'.HasProjectiveStrand →
    (G'.sphereTriple θ).IsReadBy A.link A.glue GA gA →
    (G'.sphereTriple θ).IsReadBy B.link B.glue GB gB →
    (∀ i (m : ℤ), gA i ≠ QuotientAddGroup.mk (m : ℂ)) →
    (∀ i (m : ℤ), gB i ≠ QuotientAddGroup.mk (m : ℂ)) →
    (∀ i, IsKirbyColour r (gA i) (ΩA i)) → (∀ i, IsKirbyColour r (gB i) (ΩB i)) →
    GA.valueWithLoops A.link.toFramedLink ΩA = c * GB.valueWithLoops B.link.toFramedLink ΩB

end Canon

end
