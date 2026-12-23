/-
The group of a positive structure from certificates of a gluing and of a representation.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.HolonomyCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.HolonomyIdentification

/-!
# The group of a positive structure from certificates

Let a space be homeomorphic, with no condition on orientations, to the tetrahedra of certified
gluing data, and let a certified representation send the Wirtinger group of a diagram onto the
group of the pairings with the parallel translating below the real axis.  If the holonomy of a
structure does the same, as it does for the positive structure on the complement of the knot of
the diagram, then the group of the structure is the group of the pairings moved by a Möbius
transformation, and the structure has the volume of the tetrahedra.

## Main results

* `VolumeConjecture.Expansion.SmallKnots.exists_moebius_conj_of_certificates`
-/

noncomputable section

open Hyperbolic
open scoped MatrixGroups

namespace VolumeConjecture.Expansion.SmallKnots

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {G : GluingData n} {u : ℂ}
  {D : Canon.LinkDiagram} {C : HolonomyData n D}

/-- **The group of the structure from the certificates.** -/
theorem exists_moebius_conj_of_certificates [Nonempty (Fin n)] (hV : G.IsValid)
    (hu : G.root.IsRoot u) (hC : C.isValid G = true) (e : X ≃ₜ Quot (G.gluing u).Glue)
    (S : CompleteStructure X) (hS : S.volume ≠ ⊤) (ρ : D.WirtingerGroup →* S.Γ)
    (hρ : Function.Bijective ρ) {a : SL(2, ℂ)} {τ : ℂ} (hτ : τ.im < 0)
    (hμ : (ρ (D.arcGen (C.start.1, D.outSlot C.start.1 C.start.2))).1 =
      moebius a * translation 1 * (moebius a)⁻¹)
    (hl : (ρ (D.upperProduct D.arcGen C.start (Function.minimalPeriod D.nextVisit C.start))).1 =
      moebius a * translation τ * (moebius a)⁻¹) :
    ∃ (S₀ : CompleteStructure X) (A : SL(2, ℂ)), otherGroup S₀.Γ = (G.gluing u).group ∧
      S₀.volume ≠ ⊤ ∧ S.Γ = S₀.Γ.map (MulAut.conj (moebius A)).toMonoidHom := by
  obtain ⟨S₀, hΓ, hpres, hfin⟩ := exists_structure_of_gluing (hV.isMatched hu) (hV.isGauge hu) e
    fun i => by
      rw [(hV.hyperbolicMeasure_cell hu i).2]
      exact ENNReal.ofReal_ne_top
  obtain ⟨ρ₀, b, τ₀, hsurj, hτ₀, hper, hμ₀, hl₀⟩ :=
    HolonomyData.exists_surjection hV hu hC hΓ
  rw [hper] at hl₀
  obtain ⟨A, hA⟩ := exists_moebius_conj_of_im_neg S S₀ hS hfin hpres ρ hρ ρ₀ hsurj hμ hl hμ₀ hl₀
    hτ hτ₀
  exact ⟨S₀, A, hΓ, hfin, hA⟩

end VolumeConjecture.Expansion.SmallKnots

end
