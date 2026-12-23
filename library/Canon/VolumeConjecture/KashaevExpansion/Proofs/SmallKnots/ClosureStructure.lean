/-
The group of a positive structure on the complement of a braid closure from certificates.
-/
import Canon.Bridge.Proofs.Braid.Closure
import Canon.Bridge.Proofs.Knot.Link
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Lemmas.Knot.Sphere
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Transport
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Orientation.Holonomy
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.Assembly
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.PositiveStructure

/-!
# The group of a positive structure on the complement of a braid closure

A closure of a braid word is isotopic to a link with the closed word as a diagram.  A smooth
positive structure of finite volume moves along the isotopy with its group, and its cusp is read
in the Wirtinger group of the closed word.  So when the complement is homeomorphic to the
tetrahedra of certified gluing data and the diagram has a certified representation, the group is
that of the pairings moved by a Möbius transformation.

## Main results

* `VolumeConjecture.Expansion.SmallKnots.exists_moebius_conj_of_closure`
-/

noncomputable section

open scoped ContDiff Manifold MatrixGroups
open Metric Hyperbolic

namespace VolumeConjecture.Expansion.SmallKnots

variable {n m : ℕ} {G : GluingData n} {u : ℂ} {w : List (Fin (m - 1) × Bool)}
  {C : HolonomyData n (Canon.BraidWord.closureDiagram w)}
  {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A smooth structure carried along a diffeomorphism stays smooth. -/
theorem contMDiff_transport {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M')
    {S : CompleteStructure M}
    (hS : ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => S.proj (Hyperbolic.CoordinateModels.logChart x)) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ fun x =>
      (S.transport φ.symm.toHomeomorph).proj (Hyperbolic.CoordinateModels.logChart x) :=
  φ.contMDiff.comp hS

/-- The certificates read through a structure carried along a homeomorphism. -/
theorem exists_moebius_conj_of_transport {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {D : Canon.LinkDiagram} {C : HolonomyData n D} [Nonempty (Fin n)] (hV : G.IsValid)
    (hu : G.root.IsRoot u) (hC : C.isValid G = true) (e : X ≃ₜ Quot (G.gluing u).Glue)
    (S : CompleteStructure X) (hS : S.volume ≠ ⊤) (f : Y ≃ₜ X)
    (h : ∃ (ρ : D.WirtingerGroup →* (S.transport f).Γ) (a : SL(2, ℂ)) (τ : ℂ),
      Function.Bijective ρ ∧
      (ρ (D.arcGen (C.start.1, D.outSlot C.start.1 C.start.2))).1 =
        moebius a * translation 1 * (moebius a)⁻¹ ∧
      (ρ (D.upperProduct D.arcGen C.start
          (Function.minimalPeriod D.nextVisit C.start))).1 =
        moebius a * translation τ * (moebius a)⁻¹ ∧ τ.im < 0) :
    ∃ (S₀ : CompleteStructure X) (A : SL(2, ℂ)), otherGroup S₀.Γ = (G.gluing u).group ∧
      S₀.volume ≠ ⊤ ∧ S.Γ = S₀.Γ.map (MulAut.conj (moebius A)).toMonoidHom := by
  obtain ⟨ρ, a, τ, hρ, hμ, hl, hτ⟩ := h
  exact exists_moebius_conj_of_certificates hV hu hC e S hS ρ hρ hτ hμ hl

/-- **The group of the positive structure of a braid closure from the certificates.** -/
theorem exists_moebius_conj_of_closure [Nonempty (Fin n)] (hV : G.IsValid)
    (hu : G.root.IsRoot u) (hC : C.isValid G = true)
    (hw : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L₀)
    (e : ↥L₀.toSphere.complement ≃ₜ Quot (G.gluing u).Glue)
    {oU : Manifold.Orientation (𝓡 3) ↥L₀.toSphere.complement}
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val)
    (S : CompleteStructure ↥L₀.toSphere.complement) (hpos : S.IsPositive oU)
    (hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => S.proj (Hyperbolic.CoordinateModels.logChart x))
    (hvol : S.volume ≠ ⊤) :
    ∃ (S₀ : CompleteStructure ↥L₀.toSphere.complement) (A : SL(2, ℂ)),
      otherGroup S₀.Γ = (G.gluing u).group ∧ S₀.volume ≠ ⊤ ∧
        S.Γ = S₀.Γ.map (MulAut.conj (moebius A)).toMonoidHom := by
  obtain ⟨M, hM, hproj⟩ := hw.closureDiagram_represents
  obtain ⟨ι, hι⟩ := Knot.Link.exists_isotopicB_ofPeriodOne hM
  have hknot : M.IsKnot := (Fin.equiv_iff_eq.1 ⟨ι⟩).symm
  obtain ⟨V⟩ := hproj.nonempty_visits
  obtain ⟨g, hgo, hg⟩ := exists_diffeomorph_of_isotopicB hι.toSphere
  obtain ⟨φ, hφ⟩ := exists_complement_diffeomorph g hg
  obtain ⟨oU', hU'⟩ := exists_preserves_subtype_val (K := (Knot.Link.ofPeriodOne M ι).toSphere)
  exact exists_moebius_conj_of_transport hV hu hC e S hvol φ.symm.toHomeomorph
    (Orientation.exists_holonomy V hknot (Knot.Link.sphereImage_eq_carrier_toSphere M ι).symm hU'
      (S.transport φ.symm.toHomeomorph)
      (isPositive_transport φ (preserves_complement hgo hφ hU hU') hpos)
      (contMDiff_transport φ hsm) (by rwa [CompleteStructure.transport_volume]) C.start)

end VolumeConjecture.Expansion.SmallKnots

end
