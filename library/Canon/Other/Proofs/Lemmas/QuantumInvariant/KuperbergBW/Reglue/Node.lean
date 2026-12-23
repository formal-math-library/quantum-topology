import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.Splitting
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SideDiscs
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Reglue.Homeomorph
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Reglue.Realisation

/-!
# The node of two cut systems

A space cut into balls on either side of a closed oriented surface along two maximal cut systems
is homeomorphic to the manifold of a node whose surface carries the two systems, each bounding
disjoint discs on its side, so that surface and sides correspond.

## Main results

* `SplittingNode.isHeegaardSplitting_lowSide`: the closed sides of a node are handlebodies;
* `CutVertex.exists_node_homeomorph`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- The two closed sides of a node are handlebodies of its genus. -/
theorem SplittingNode.isHeegaardSplitting_lowSide {M : ClosedOrientedManifold 3}
    (N : SplittingNode M) :
    IsHeegaardSplitting N.genus (closure N.middle.lowSide) N.middle.lowSideᶜ := by
  have h := N.middle.isHeegaardSplitting 0
  rw [HeegaardFlow.MiddleSurface.reverse_sideBelow] at h
  have hl : closure N.middle.lowSide = N.middle.sideBelow 0 := by
    rw [closure_eq_self_union_frontier, N.middle.closure_lowSide.1]
    simp only [HeegaardFlow.MiddleSurface.lowSide, HeegaardFlow.MiddleSurface.sideBelow,
      union_assoc, ← image_union, ← prod_union, Iio_union_right]
  have hh : N.middle.lowSideᶜ =
      N.flow.highGraph ∪ N.middle.collar '' (univ ×ˢ Ici 0) := by
    rw [N.middle.compl_lowSide, HeegaardFlow.MiddleSurface.highSide, union_left_comm,
      ← image_union, ← prod_union, singleton_union, Ioi_insert]
  rw [hl, hh]
  exact h

/-- A space cut into balls along two maximal cut systems on the two sides of a surface is the
manifold of a node of the same surface, sides and systems. -/
theorem CutVertex.exists_node_homeomorph {g : ℕ} {F : ClosedOrientedManifold 2}
    [ConnectedSpace F.carrier] (a b : CutVertex g F.carrier) {X : Type*} [TopologicalSpace X]
    [T2Space X] {ι : F.carrier → X} (hι : IsEmbedding ι) {U V : Set X}
    (hU : IsClosed U) (hV : IsClosed V) (hUV : U ∪ V = univ) (hr : range ι = U ∩ V)
    (PU : CuttingMap U (U ∩ V) fun i => ι '' (a.curve i).range)
    (PV : CuttingMap V (U ∩ V) fun i => ι '' (b.curve i).range) :
    ∃ (M : ClosedOrientedManifold 3) (N : SplittingNode M)
      (φ : F.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ N.middle.surface.carrier) (Ψ : M.carrier ≃ₜ X),
      IsOrientationPreserving F.orientation N.middle.surface.orientation φ ∧ N.genus = g ∧
      BoundDisjointDiscsIn N.middle.lowSide
        (fun i => (fun p => N.middle.collar (φ p, 0)) '' (a.curve i).range) ∧
      BoundDisjointDiscsIn (closure N.middle.lowSide)ᶜ
        (fun i => (fun p => N.middle.collar (φ p, 0)) '' (b.curve i).range) ∧
      (∀ p, Ψ (N.middle.collar (φ p, 0)) = ι p) ∧ Ψ '' closure N.middle.lowSide = U ∧
      Ψ '' N.middle.lowSideᶜ = V := by
  obtain ⟨M, N, φ, hφ, hg, ⟨e, he⟩, ⟨e', he'⟩⟩ := a.exists_splittingNode b
  obtain ⟨B⟩ := N.middle.nonempty_saddleBands
  obtain ⟨B'⟩ := N.middle.reverse.nonempty_saddleBands
  have ha : ∀ i, φ '' (a.curve i).range = (B.core (e i)).range := fun i =>
    ((B.range_core (e i)).trans (he i)).symm
  have hb : ∀ i, φ '' (b.curve i).range = (B'.core (e' i)).range := fun i =>
    ((B'.range_core (e' i)).trans (he' i)).symm
  obtain ⟨Ψ, hΨ, hlow, hhigh⟩ :=
    N.middle.exists_homeomorph_of_cutting φ B B' e e' ha hb hι hU hV hUV hr PU PV
  refine ⟨M, N, φ, Ψ, hφ, hg, ?_, ?_, hΨ, hlow, hhigh⟩
  · have h := B.boundDisjointDiscsIn_lowSide e.injective
    simp only [← ha, image_image] at h
    exact h
  · have h := HeegaardFlow.MiddleSurface.boundDisjointDiscsIn_highSide B' e'.injective
    have hcore : (fun i => (fun p => N.middle.collar (p, 0)) '' (B'.core (e' i)).range) =
        fun i => (fun p => N.middle.collar (φ p, 0)) '' (b.curve i).range := by
      funext i
      rw [← hb i]
      exact image_image _ φ (b.curve i).range
    rw [N.middle.closure_lowSide.2, ← hcore]
    exact h

end Canon

end
