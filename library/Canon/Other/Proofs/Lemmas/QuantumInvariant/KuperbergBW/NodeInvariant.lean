import Canon.Other.Proofs.Lemmas.Manifold.SplittingImage
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Diagram
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.NodeSystems

/-!
# Kuperberg invariants from nodes

Two transverse maximal cut systems carried to the middle surface of a node, bounding discs on the
two sides, give a Kuperberg invariant of every manifold diffeomorphic to that of the node.

## Main results

* `Kuperberg.isKuperbergInvariant_of_node`.
-/

noncomputable section

open Set Module Function
open scoped Manifold ContDiff

namespace Canon

/-- The closure of the side below and the complement of it meet in the level zero of the collar. -/
theorem IsSideCollar.closure_inter_compl {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {C : F × ℝ → X} {U : Set X}
    (h : IsSideCollar C U) : (range fun p => C (p, 0)) = closure U ∩ Uᶜ := by
  rw [← Set.sdiff_eq, ← h.isOpen.frontier_eq, h.frontier_eq]
  ext x
  exact ⟨fun ⟨p, hp⟩ => ⟨(p, 0), ⟨mem_univ _, rfl⟩, hp⟩,
    fun ⟨⟨p, t⟩, ⟨_, ht⟩, hp⟩ => ⟨p, by rw [← hp, show t = 0 from ht]⟩⟩

namespace Kuperberg

open Floer.Heegaard

variable {g : ℕ} {F : ClosedOrientedManifold 2} [ConnectedSpace F.carrier]
  {k : Type*} [Field k] {H : Type*} [Ring H] [HopfAlgebra k H] [Module.Finite k H]
  [IsInvolutoryHopf k H] [NeZero (finrank k H : k)]

/-- Two transverse systems on the middle surface of a node, bounding discs on the two sides, give
a Kuperberg invariant of every manifold which is diffeomorphic to that of the node. -/
theorem isKuperbergInvariant_of_node {a b : CutVertex g F.carrier}
    {z : k} (hz : (codeValue k H).IsCurveValue F.orientation a.curve b.curve z)
    (hab : ∀ i j, (a.curve i).IsTransverse (b.curve j)) {M M' : ClosedOrientedManifold 3}
    (N : SplittingNode M) (φ : F.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ N.middle.surface.carrier)
    (hφ : IsOrientationPreserving F.orientation N.middle.surface.orientation φ)
    (Φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M'.carrier)
    (hΦ : IsOrientationPreserving M.orientation M'.orientation Φ)
    (hs : IsHeegaardSplitting g (closure N.middle.lowSide) N.middle.lowSideᶜ)
    (hU : BoundsDiscSystem (closure N.middle.lowSide)
      (closure N.middle.lowSide ∩ N.middle.lowSideᶜ)
      fun i => (fun p => N.middle.collar (φ p, 0)) '' (a.curve i).range)
    (hV : BoundsDiscSystem N.middle.lowSideᶜ
      (closure N.middle.lowSide ∩ N.middle.lowSideᶜ)
      fun i => (fun p => N.middle.collar (φ p, 0)) '' (b.curve i).range) :
    IsKuperbergInvariant k H M' (((finrank k H : k) ^ g)⁻¹ * z) := by
  have hC := N.middle.isSideCollar
  let P : F.carrier × ℝ → N.middle.surface.carrier × ℝ := Prod.map φ id
  let C : F.carrier × ℝ → M'.carrier := Φ ∘ N.middle.collar ∘ P
  have hPl : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ P :=
    (φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph
  have hCl : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C := fun q =>
    IsLocalDiffeomorphAt.comp (hf := IsLocalDiffeomorphAt.comp (hf := hPl q)
      (hg := hC.isLocalDiffeomorph (P q))) (hg := Φ.isLocalDiffeomorph _)
  have hCinj : Injective C :=
    Φ.injective.comp (hC.injective.comp (φ.injective.prodMap injective_id))
  have hpd : ∀ q, MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) P q := fun q =>
    hPl.mdifferentiable (by simp) q
  have hPo : IsOrientationPreserving (F.orientation.prod ManifoldOrientation.real)
      (N.middle.surface.orientation.prod ManifoldOrientation.real) P :=
    hφ.prodMap (isOrientationPreserving_id _) (φ.mdifferentiable (by simp)) mdifferentiable_id
  have hCo : IsOrientationPreserving (F.orientation.prod ManifoldOrientation.real)
      M'.orientation C :=
    IsOrientationPreserving.comp hΦ
      (IsOrientationPreserving.comp (o' := N.middle.surface.orientation.prod
          ManifoldOrientation.real)
        N.middle.preservesOrientation hPo
        (hC.isLocalDiffeomorph.mdifferentiable (by simp)) hpd)
      (Φ.mdifferentiable (by simp)) fun q => (hC.isLocalDiffeomorph.mdifferentiable (by simp)
        (P q)).comp q (hpd q)
  have hlow : ∀ (p : F.carrier) (t : ℝ), t < 0 →
      N.middle.collar (φ p, t) ∈ closure N.middle.lowSide := fun p t ht =>
    subset_closure ((hC.mem_iff _ t).2 ht)
  have hhigh : ∀ (p : F.carrier) (t : ℝ), 0 < t →
      N.middle.collar (φ p, t) ∈ N.middle.lowSideᶜ := fun p t ht h =>
    absurd ((hC.mem_iff _ t).1 h) (not_lt.2 ht.le)
  have himg : ∀ s : Set F.carrier, (fun p => C (p, 0)) '' s =
      Φ '' ((fun p => N.middle.collar (φ p, 0)) '' s) := fun s => by
    rw [image_image]; rfl
  refine isKuperbergInvariant_of_isCurveValue hz hab (U := Φ '' closure N.middle.lowSide)
    (V := Φ '' N.middle.lowSideᶜ) hCl hCinj (fun p => hCo (p, 0)) (hs.image Φ.toHomeomorph) ?_
    (fun p t ht => mem_image_of_mem _ (hlow p t ht))
    (fun p t ht => mem_image_of_mem _ (hhigh p t ht)) ?_ ?_
  · rw [← image_inter (f := ⇑Φ) Φ.injective, ← hC.closure_inter_compl,
      ← φ.surjective.range_comp (fun p => N.middle.collar (p, 0))]
    exact range_comp Φ (fun p => N.middle.collar (φ p, 0))
  · have h := hU.imageHomeomorph Φ.toHomeomorph
    simp only [himg, ← image_inter (f := ⇑Φ) Φ.injective]
    exact h
  · have h := hV.imageHomeomorph Φ.toHomeomorph
    simp only [himg, ← image_inter (f := ⇑Φ) Φ.injective]
    exact h

end Kuperberg

end Canon

end
