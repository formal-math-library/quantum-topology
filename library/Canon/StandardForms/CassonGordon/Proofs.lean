/-
Proof of the theorem of Casson and Gordon on weakly reducing collections.
-/
import Canon.Bridge.Proofs.Skein.Transfer
import Canon.Lemmas.Manifold3.StabilisationImage
import Canon.StandardForms.CassonGordon.Proofs.Components
import Canon.StandardForms.CassonGordon.Proofs.Tubes
import Canon.StandardForms.CassonGordon.Statements

/-!
# Proof of the theorem of Casson and Gordon, in full

The manifold is moved to a copy in `Type`, where the splitting is given by a regular function.  The
two sides of the function cutting along a minimal pair of disc systems are the compressed pieces;
their common boundary has only spheres bounding balls on a side, which are the components in one
original side, and incompressible components, one of which is of the second kind, unless the
splitting is reducible.

## Main results

* `StandardForms.CassonGordon.reducible_or_exists_incompressible_reducedSurface_proved`
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StandardForms.CassonGordon

/-- The theorem for a manifold in `Type`. -/
theorem exists_compression_of_splitting {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [IsManifold (𝓡 3) ∞ N] (o : Manifold.Orientation (𝓡 3) N) {g : ℕ} {H₁ H₂ : Set N}
    (h : Manifold3.IsSmoothHeegaardSplitting g H₁ H₂)
    (hw : Manifold3.IsWeaklyReducibleSplitting H₁ H₂)
    (hr : ¬ Manifold3.IsReducibleSplitting H₁ H₂) :
    ∃ (Δ₁ Δ₂ : Set (Set N)) (H₁' H₂' : Set N) (hc : IsCompression H₁ H₂ Δ₁ Δ₂ H₁' H₂'),
      IsWeaklyReducingCollection H₁ H₂ Δ₁ Δ₂ ∧
        sphereReducedSurface hc = reducedSurface hc ∧ (reducedSurface hc).Nonempty ∧
        ∀ x ∈ reducedSurface hc,
          ¬ Nonempty (connectedComponentIn (reducedSurface hc) x ≃ₜ
              sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
            Manifold3.IsClosedIncompressibleSurface
              (connectedComponentIn (reducedSurface hc) x) := by
  obtain ⟨k, hk, rfl, rfl, hS₁, hS₂⟩ := _root_.CassonGordon.exists_splittingFunction o h
  rcases isReducible_or_exists_compressed o h hk
      (_root_.CassonGordon.isWeaklyReducible_of_isWeaklyReducibleSplitting hk.contMDiff hk.regular
        hS₁ hS₂ hw) with hred | ⟨P, C, hl, hr', hE₁, hE₂, hcomp, hside, x₀, hx₀, hns⟩
  · exact absurd (_root_.CassonGordon.isReducibleSplitting_of_isReducible hk.contMDiff hk.regular
      hS₁ hS₂ hred) hr
  have hzero : {x | 0 ≤ C.g x} ∩ {x | C.g x ≤ 0} = {x | C.g x = 0} :=
    Set.ext fun x => ⟨fun hx => le_antisymm hx.2 hx.1, fun (hx : C.g x = 0) => ⟨hx.ge, hx.le⟩⟩
  refine ⟨_, _, _, _, isCompression_pair C hl,
    isWeaklyReducingCollection_pair C.disjoint_slabs hE₁ hE₂ hl hr' hS₁ hS₂,
    Set.ext fun x => Iff.symm ?_, ⟨x₀, hzero.superset hx₀, ?_⟩, fun x hx => ?_⟩
  · refine and_congr_right fun hx => ?_
    rw [← not_or, hzero, hside x (hzero.subset hx)]
    refine not_congr ⟨fun hsph => ?_, And.left⟩
    rcases hcomp x (hzero.subset hx) with ⟨-, hball⟩ | ⟨hns', -⟩
    · exact ⟨hsph, hball.imp boundsBall_of_boundsSmoothBallIn boundsBall_of_boundsSmoothBallIn⟩
    · exact absurd hsph hns'
  · rw [← not_or, hzero, hside x₀ hx₀]
    exact hns
  rw [connectedComponentIn_reducedSurface hx, hzero]
  rcases hcomp x (hzero.subset hx.1) with ⟨hsph, -⟩ | hinc
  · refine absurd hsph ?_
    rw [← hside x (hzero.subset hx.1), not_or, ← hzero]
    exact hx.2
  exact hinc

/-- **Casson–Gordon, in full.**

Route: the source gives an argument from a collection of least complexity, whose two steps
(a sphere component gives reducibility; least complexity and the relative lemma of Haken give
incompressibility) it only sketches.  Here the collection is a minimal pair of disc systems with
essential rims, with weights compared in turn: the doubly cut surface injects in the manifold by
the descent used for Waldhausen's theorem
(`StandardForms.CassonGordon.isReducible_or_exists_compressed`), which replaces the lemma of Haken;
a sphere of it bounds a ball on a side or gives a reducing curve
(`StandardForms.CassonGordon.boundsSmoothBallIn_side_or_exists_caps`,
`WaldhausenSphere.exists_band_of_mixed_sphere`); the two sides of the cut are the compressed pieces
(`StandardForms.CassonGordon.isCompression_pair`).  That the components discarded by the page's
rule are the spheres is proved by showing that a component in one original side lies in the edge of
a side with free groups, hence is a sphere as the surface injects, while a sphere with caps of both
systems reduces the splitting (`StandardForms.CassonGordon.subset_side_iff_sphere`). -/
theorem reducible_or_exists_incompressible_reducedSurface_proved
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hM : Manifold.IsOrientableB (𝓡 3) M) {g : ℕ} {H₁ H₂ : Set M}
    (h : Manifold3.IsSmoothHeegaardSplitting g H₁ H₂)
    (hw : Manifold3.IsWeaklyReducibleSplitting H₁ H₂) :
    Manifold3.IsReducibleSplitting H₁ H₂ ∨
      ((∃ (Δ₁ Δ₂ : Set (Set M)) (H₁' H₂' : Set M) (hc : IsCompression H₁ H₂ Δ₁ Δ₂ H₁' H₂'),
          IsWeaklyReducingCollection H₁ H₂ Δ₁ Δ₂ ∧
            sphereReducedSurface hc = reducedSurface hc ∧
            (sphereReducedSurface hc).Nonempty ∧
            ∀ x ∈ sphereReducedSurface hc,
              ¬ Nonempty (connectedComponentIn (sphereReducedSurface hc) x ≃ₜ
                  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
                Manifold3.IsClosedIncompressibleSurface
                  (connectedComponentIn (sphereReducedSurface hc) x)) ∧
        ∃ S : Set M, Manifold3.IsClosedIncompressibleSurface S) := by
  refine or_iff_not_imp_left.2 fun hr => ?_
  obtain ⟨o⟩ := hM
  obtain ⟨N, _, _, _, _, _, o', Φ, -⟩ :=
    Skein.OtherBridge.exists_euclidean_model (I := 𝓡 3) (by simp) o
  have : ConnectedSpace N := Φ.surjective.connectedSpace Φ.continuous
  have hback : ∀ S : Set M, Φ.symm '' (Φ '' S) = S := fun S =>
    Φ.toHomeomorph.symm_image_image (s := S)
  obtain ⟨Δ₁, Δ₂, A, B, hcompr, hcoll, heq, hne, hall⟩ :=
    exists_compression_of_splitting o' (h.image Φ) (hw.image Φ) fun h' => hr (by
      have h2 := h'.image Φ.symm
      rwa [hback, hback] at h2)
  have hcoll' := hcoll.image Φ.symm
  have hcompr' := hcompr.image Φ.symm
  rw [hback, hback] at hcoll' hcompr'
  have hred : Φ.symm '' reducedSurface hcompr = reducedSurface hcompr' :=
    image_reducedSurface Φ.symm.toHomeomorph hcompr hcompr' (hback H₁) (hback H₂)
  have hsame : sphereReducedSurface hcompr' = reducedSurface hcompr' := by
    ext y
    obtain ⟨x, rfl⟩ : ∃ x, Φ.symm x = y := Φ.symm.surjective y
    have hinj : Function.Injective ⇑Φ.symm := Φ.symm.injective
    rw [← hred, hinj.mem_set_image, ← heq]
    simp only [sphereReducedSurface, mem_ofPred_eq]
    rw [← image_inter hinj, hinj.mem_set_image]
    refine and_congr_right fun hx => not_congr ?_
    rw [image_inter hinj]
    exact sphere_boundsBall_image_iff Φ.symm.toHomeomorph A B hx
  have hincomp : ∀ y ∈ reducedSurface hcompr',
      ¬ Nonempty (connectedComponentIn (reducedSurface hcompr') y ≃ₜ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        Manifold3.IsClosedIncompressibleSurface
          (connectedComponentIn (reducedSurface hcompr') y) := by
    intro y hy
    rw [← hred] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨hns, hinc⟩ := hall x hx
    rw [show connectedComponentIn (Φ.symm '' reducedSurface hcompr) (Φ.symm x) =
        Φ.symm '' connectedComponentIn (reducedSurface hcompr) x from
      (Φ.symm.toHomeomorph.image_connectedComponentIn hx).symm]
    exact ⟨fun ⟨ψ⟩ => hns ⟨(Φ.symm.toHomeomorph.image _).trans ψ⟩, hinc.image Φ.symm⟩
  obtain ⟨y, hy⟩ : (reducedSurface hcompr').Nonempty := hred ▸ hne.image _
  refine ⟨⟨_, _, _, _, hcompr', hcoll', hsame, hsame.symm ▸ ⟨y, hy⟩, ?_⟩, _, (hincomp y hy).2⟩
  rw [hsame]
  exact hincomp

end StandardForms.CassonGordon
