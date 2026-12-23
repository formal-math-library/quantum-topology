import Canon.Other.Proofs.Lemmas.Manifold.GreatCircle.Meridian
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EmptyLink
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumValue

/-!
# The value of a graph in the sphere

A graph in the three-sphere with a projective strand has, with each compatible class, one value of
the invariant: it is read from space by the link without components.

## Main results

* `Canon.ColouredTriple.exists_isCGPInvariant_sphere`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.ColouredTriple

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

/-- A graph in the sphere with a projective strand has one value at all compatible classes. -/
theorem exists_isCGPInvariant_sphere (hr : ¬ 4 ∣ r)
    (T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) SphereThree) (hT : T.numEnds = 0)
    (hP : ∃ e, CategoryTheory.Projective (T.strandColour e)) :
    ∃ u : ℂ, ∀ θ : singularHomology 1 ↥T.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      IsCompatible ⟨GreatCircle.sphereManifold, T, hT, θ⟩ →
        IsCGPInvariant ⟨GreatCircle.sphereManifold, T, hT, θ⟩ u := by
  let L : SpatialFramedLink :=
    { numComponents := 0
      curve := fun i => i.elim0
      smooth := fun i => i.elim0
      periodic := fun i => i.elim0
      deriv_ne_zero := fun i => i.elim0
      eq_imp := fun i => i.elim0
      framing := fun i => i.elim0
      isFraming := fun i => i.elim0 }
  let τ : Fin L.numComponents → ℝ × ℂ → E3 := fun i => i.elim0
  have hτ : L.toLink.HasTubeFramings τ L.framingNumber :=
    ⟨Link.isOpenTubeFamily_of_numComponents_eq_zero rfl τ, fun i => i.elim0⟩
  obtain ⟨ψ, σ, G, g, hg, hR⟩ :=
    ColouredTriple.exists_isReadBy_of_isSurgeryGluing ⟨GreatCircle.sphereManifold, T, hT, 0⟩
      (L := L) (τ := τ) (ψ₁ := id) (σ₁ := fun i => i.elim0)
      (Link.isSurgeryGluing_id_of_numComponents_eq_zero rfl _ _)
  have hG : G.HasProjectiveStrand := by
    obtain ⟨eL, eE, -, hL, hE, -⟩ := hR.carried
    obtain ⟨e | e, he⟩ := hP
    · exact ⟨.inl (eL.symm e), by
        simpa [EmbeddedRibbonGraph.strandColour, ← hL] using he⟩
    · exact ⟨.inr (eE.symm e), by
        simpa [EmbeddedRibbonGraph.strandColour, ← hE] using he⟩
  refine ⟨L.normalizedValue r (G.valueWithLoops L.toFramedLink fun i => i.elim0),
    fun θ hθ => ?_⟩
  obtain ⟨g', hR'⟩ :=
    exists_isReadBy (X := ⟨GreatCircle.sphereManifold, T, hT, θ⟩) hg hR.disjoint hR.carried
  obtain ⟨D, num, hD⟩ := SurgeryRibbonDiagram.exists_presents_of_isReadBy
    (X := ⟨GreatCircle.sphereManifold, T, hT, θ⟩) hτ hg hR'
  have h0 : D.numSurgery = 0 := (Fin.equiv_iff_eq.1 ⟨num⟩).symm
  obtain ⟨y, -, hy⟩ := exists_isCGPInvariant_of_presents hr _ hθ D _ L hD
    ⟨⟨L, hD⟩, .inr ⟨h0, hP⟩⟩ (fun i => (Fin.cast h0 i).elim0) fun i => (Fin.cast h0 i).elim0
  exact (hy.eq_normalizedValue hτ hg hR' (fun i => i.elim0) hG fun i => i.elim0) ▸ hy

end Canon.ColouredTriple

end
