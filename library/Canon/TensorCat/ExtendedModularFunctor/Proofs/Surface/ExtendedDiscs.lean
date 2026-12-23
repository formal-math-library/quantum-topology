/-
Capping discs continue to disjoint open planes.
-/
import Canon.Bordism.ParametrizedSurface
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscNeighbourhood
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The capping discs of an extended surface continue beyond their rims

Each capping disc of an extended surface with parametrised boundary is the restriction of an open
embedding of the plane, and these planes are pairwise disjoint.  The parametrisations are only
continuous, so this is the Schoenflies theorem in a plane that contains the disc.

## Main results

* `BordismPresentation.ModularFunctor.exists_extendedDiscs`.
-/

open scoped Manifold ContDiff
open Set Metric Function Topology BordismB

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- A closed oriented surface has charts in the plane. -/
theorem hasPlaneCharts (M : ClosedOrientedManifold 2) : Canon.HasPlaneCharts M.carrier := fun x =>
  ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).trans
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph,
    by simp⟩

/-- A disc map in a closed oriented surface is the restriction of an open embedding of the plane
with image in a given open neighbourhood of the disc. -/
theorem exists_isOpenEmbedding_eqOn_disc (M : ClosedOrientedManifold 2) {g : ℂ → M.carrier}
    (hg : ContinuousOn g (closedBall 0 1)) (hgi : InjOn g (closedBall 0 1)) {W : Set M.carrier}
    (hW : IsOpen W) (hgW : g '' closedBall 0 1 ⊆ W) :
    ∃ Ψ : ℂ → M.carrier, IsOpenEmbedding Ψ ∧ EqOn Ψ g (closedBall 0 1) ∧ range Ψ ⊆ W := by
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) M.carrier
  obtain ⟨Φ, hΦ, hsub, hΦW⟩ := Canon.IsDiscMap.exists_isOpenEmbedding_plane
    (hasPlaneCharts M) (g := g) ⟨hg, hgi⟩ hW hgW
  have hval : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ range Φ := fun z hz => hsub (mem_image_of_mem g hz)
  choose! G hG using hval
  have hGc : ContinuousOn G (closedBall 0 1) :=
    hΦ.isEmbedding.isInducing.continuousOn_iff.2 (hg.congr hG)
  have hGi : InjOn G (closedBall 0 1) := fun z hz w hw h =>
    hgi hz hw (by rw [← hG z hz, ← hG w hw, h])
  obtain ⟨Ψ, hΨ, hΨG⟩ := Canon.exists_isOpenEmbedding_eqOn_closedBall hGc hGi
  exact ⟨Φ ∘ Ψ, hΦ.comp hΨ, fun z hz => (congrArg Φ (hΨG hz)).trans (hG z hz),
    (range_comp_subset_range Ψ Φ).trans hΦW⟩

/-- **The capping discs continue to disjoint open planes.** -/
theorem exists_extendedDiscs (S : ParametrizedSurface) :
    ∃ D : S.index → ℂ → S.surface.carrier, (∀ i, IsOpenEmbedding (D i)) ∧
      (∀ i, EqOn (D i) (S.disc i) (closedBall 0 1)) ∧
      Pairwise fun i j => Disjoint (range (D i)) (range (D j)) := by
  have hK : ∀ i, IsCompact (S.disc i '' closedBall (0 : ℂ) 1) := fun i =>
    (isCompact_closedBall _ _).image_of_continuousOn (S.continuousOn_disc i)
  obtain ⟨U, hU, hsub, hdisj⟩ : ∃ U : S.index → Set S.surface.carrier, (∀ i, IsOpen (U i)) ∧
      (∀ i, S.disc i '' closedBall 0 1 ⊆ U i) ∧ Pairwise fun i j => Disjoint (U i) (U j) := by
    have hsep : ∀ i j : S.index, ∃ A B : Set S.surface.carrier, IsOpen A ∧ IsOpen B ∧
        S.disc i '' closedBall 0 1 ⊆ A ∧ S.disc j '' closedBall 0 1 ⊆ B ∧
        (i ≠ j → Disjoint A B) := by
      intro i j
      by_cases h : i = j
      · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
          fun h' => absurd h h'⟩
      · obtain ⟨A, B, hA, hB, hiA, hjB, hAB⟩ :=
          SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (S.disjoint_disc h)
        exact ⟨A, B, hA, hB, hiA, hjB, fun _ => hAB⟩
    choose A B hA hB hiA hjB hAB using hsep
    refine ⟨fun i => ⋂ j, A i j ∩ B j i, fun i =>
      isOpen_iInter_of_finite fun j => (hA i j).inter (hB j i),
      fun i => subset_iInter fun j => subset_inter (hiA i j) (hjB j i), fun i j hij => ?_⟩
    exact (hAB i j hij).mono ((iInter_subset _ j).trans inter_subset_left)
      ((iInter_subset _ i).trans inter_subset_right)
  choose D hD hDe hDU using fun i => exists_isOpenEmbedding_eqOn_disc S.surface
    (S.continuousOn_disc i) (S.injOn_disc i) (hU i) (hsub i)
  exact ⟨D, hD, hDe, fun i j hij => (hdisj hij).mono (hDU i) (hDU j)⟩

end BordismPresentation.ModularFunctor

end
