import Canon.Other.Proofs.Lemmas.Skein.Stated.ClassSum
import Canon.Other.Proofs.Lemmas.Skein.FlatLift
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Assembly
import Canon.Other.Proofs.Lemmas.Skein.Reduced.Kernel
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.BoundaryChart
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.FlatLoop

import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Müller's basis of a surface without boundary

A surface without boundary has no corner arc, so its reduced stated skein algebra at `u` is its
skein algebra at `A = u²`, and Müller's diagrams are the simple diagrams. So Müller's basis theorem
for it is the basis theorem for skein modules of interval bundles at the thickened surface.

## Main results

* `Canon.Skein.ReducedStatedSkeinAlgebra.signedMullerBasis_of_boundary_eq_empty`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The framed point of a flat lift in `F × ℝ`. -/
lemma tangentMap_heightIncl_flatBand (c : SimpleClosedCurve (𝓡∂ 2) F) (t : ℝ) :
    tangentMap ((𝓡∂ 2).prod 𝓘(ℝ)) thickeningModel (heightIncl F) (c.flatBand t) =
      vertPoint (c t) (1 / 2) 1 :=
  tangentMap_heightIncl _

/-- An embedded diagram without arcs is isotopic to a tangle of the flat lift of its curves. -/
lemma exists_isIsotopic_isClosedLinkOf_flatLift {γ : StatedTangle F} (h0 : γ.numArcs = 0)
    (hd : γ.toTangle.IsEmbeddedDiagram) (D : SimpleDiagram (𝓡∂ 2) F)
    (e : Fin D.numComponents ≃ Fin γ.numLoops)
    (he : ∀ i t, D.component i t = (γ.loop (e i) t).proj.1) :
    ∃ β : StatedTangle F, γ.IsIsotopic β ∧ β.toTangle.IsClosedLinkOf D.flatLift := by
  have hv : γ.toTangle.IsVertical := ⟨hd.1, hd.2.1⟩
  set H := hd.middleHeights h0
  refine ⟨⟨H.tangle hv, γ.state⟩,
    .rel _ _ ⟨_, _, H.isotopicVia hv, fun a => (Fin.cast h0 a).elim0⟩, h0, e, fun i t => ?_⟩
  refine Eq.trans ?_ (tangentMap_heightIncl_flatBand (D.component i) t).symm
  refine (H.pointAt_tangle hv (.inl (e i, t))).trans ?_
  exact congrArg (fun x => vertPoint x (1 / 2) 1) (he i t).symm

/-- The tangle of a flat lift is a simple embedded diagram. -/
lemma isSimple_of_isClosedLinkOf_flatLift {T : Tangle F} (D : SimpleDiagram (𝓡∂ 2) F)
    (h : T.IsClosedLinkOf D.flatLift) : T.IsSimple := by
  obtain ⟨h0, e, he⟩ := h
  have hi : ∀ {P : Sort _}, Fin T.numArcs → P := fun i => (Fin.cast h0 i).elim0
  have hpt : ∀ i t, T.loop (e i) t = vertPoint (D.component i t) (1 / 2) 1 := fun i t =>
    (he i t).trans (tangentMap_heightIncl_flatBand (D.component i) t)
  refine ⟨⟨fun i t => ⟨1, one_pos, ?_⟩, fun i => hi i, fun i j s t hst => ?_, fun _ j => hi j,
    fun i => hi i⟩, fun i hb => ?_, fun i => hi i⟩
  · obtain ⟨i, rfl⟩ := e.surjective i
    rw [hpt]
    rfl
  · obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [hpt, hpt] at hst
    change D.component i s = D.component j t at hst
    obtain rfl : i = j := by
      by_contra hij
      exact Set.disjoint_left.1 (D.disjoint hij) ⟨s, rfl⟩ ⟨t, hst.symm⟩
    exact ⟨rfl, (D.component i).injective_mod s t hst⟩
  · obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨f, hf, hc⟩ := hb
    refine D.not_boundsDisc i ⟨f, hf, hc.trans (congrArg range (funext fun t => ?_))⟩
    rw [hpt]
    rfl

namespace ReducedStatedSkeinAlgebra

variable {S : MarkedSurface} {R : Type*} [CommRing R] {u : Rˣ}

/-- A surface without boundary has no bad arc. -/
lemma not_isBadArc_of_boundary_eq_empty (hS : S.boundary = ∅) (α : StatedTangle S.punctured) :
    ¬IsBadArc S α := by
  rintro ⟨⟨p, -, ψ, hψ, h0, -⟩, -⟩
  exact eq_empty_iff_forall_notMem.1 hS _
      (hψ.isBoundaryPoint (p := halfPlanePoint 0) (by simp [halfPlanePoint]))

/-- Müller's basis theorem for a surface without boundary. -/
theorem signedMullerBasis_of_boundary_eq_empty (hS : S.boundary = ∅) :
    LinearIndepOn R id (signedMullerBasis S u) ∧
      Submodule.span R (signedMullerBasis S u) = ⊤ := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    (Topology.IsEmbedding.subtypeVal
        (p := fun x : EuclideanSpace ℝ (Fin 2) => 0 ≤ x 0)).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier
  set o := S.puncturedOrientation
  have hint : ∀ x : S.punctured, (𝓡∂ 2).IsInteriorPoint x := fun x => by
    rw [ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val]
    exact ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint (x : S.carrier)).resolve_right
      (eq_empty_iff_forall_notMem.1 hS _)
  have h0 : ∀ α : StatedTangle S.punctured, α.numArcs = 0 := fun α =>
    α.toTangle.numArcs_eq_zero_of_isInteriorPoint hint
  obtain ⟨θ, hθ⟩ := exists_algEquiv_skeinAlgebra_stated o u (R := R) hint
  obtain ⟨g, hg⟩ := exists_comp_quotientMap_eq (S := S) (u := u)
    (f := AlgHom.id R (StatedSkeinAlgebra o u)) fun α h =>
      absurd h (not_isBadArc_of_boundary_eq_empty hS α)
  have hq : Bijective (quotientMap S u : StatedSkeinAlgebra o u → _) :=
    ⟨LeftInverse.injective fun x => DFunLike.congr_fun hg x, RingQuot.mkAlgHom_surjective R _⟩
  let π := θ.toLinearEquiv.trans (AlgEquiv.ofBijective (quotientMap S u) hq).toLinearEquiv
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hps := isIntervalBundleWithZeroSection_prod (𝓡∂ 2) S.punctured
  obtain ⟨b, hb⟩ := IsIntervalBundleWithZeroSection.exists_basis
    (o := Skein.thickeningOrientation o) (R := R) (A := u ^ 2)
    hE hps (c := fun q => (Quot.out q).flatLift) fun q =>
      ⟨Quot.out q, Quot.out_eq q, ⟨_, hps⟩, Equiv.refl _, fun _ _ => rfl⟩
  have hπ : ∀ L (α : StatedTangle S.punctured), α.toTangle.IsClosedLinkOf L →
      π (SkeinAlgebra.mk o R (u ^ 2) L) = mk S u α := fun L α h =>
    congrArg (quotientMap S u) (hθ L α h)
  have hlift : ∀ D : SimpleDiagram (𝓡∂ 2) S.punctured,
      SkeinAlgebra.mk o R (u ^ 2) D.flatLift =
        SkeinAlgebra.mk o R (u ^ 2) (Quot.out (Multicurve.mk D)).flatLift := by
    have key : ∀ {A B : SimpleDiagram (𝓡∂ 2) S.punctured},
        Relation.EqvGen SimpleDiagram.IsIsotopic A B →
          SkeinAlgebra.mk o R (u ^ 2) A.flatLift = SkeinAlgebra.mk o R (u ^ 2) B.flatLift := by
      intro A B h
      induction h with
      | rel _ _ h => exact SkeinAlgebra.mk_eq_of_isIsotopic o R _ h.flatLift
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact fun D => key (Quot.eq.1 (Quot.out_eq (Multicurve.mk D)).symm)
  let T := (show Module.Basis (Multicurve (𝓡∂ 2) S.punctured) R (SkeinAlgebra o R (u ^ 2)) from
      b).map π
  have hT : range T = signedMullerBasis S u := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, rfl⟩
      obtain ⟨α, hα⟩ := Tangle.exists_isClosedLinkOf_of_interior (Quot.out q).flatLift
        fun i t => hint _
      have hs := isSimple_of_isClosedLinkOf_flatLift _ hα
      refine ⟨⟨α, fun _ => 1⟩, ⟨hs, fun p => (Fin.cast hα.1 p.1).elim0,
        fun i _ _ => (Fin.cast hα.1 i).elim0, fun p => ⟨1, fun i _ _ => (Fin.cast hα.1 i).elim0⟩⟩,
            ?_⟩
      rw [Module.Basis.map_apply]
      exact (congrArg π (hb q)).trans (hπ _ ⟨α, fun _ => 1⟩ hα)
    · rintro _ ⟨α, ⟨hs, -, -, -⟩, rfl⟩
      choose c hc using hs.1.exists_curve
      have hr : ∀ i, (c i).range = range fun t => (α.loop i t).proj.1 := fun i =>
        congrArg range (funext (hc i))
      let D : SimpleDiagram (𝓡∂ 2) S.punctured :=
        { numComponents := α.numLoops
          component := c
          disjoint := fun i j hij => Set.disjoint_left.2 fun x hi hj => by
            obtain ⟨s, rfl⟩ := hi
            obtain ⟨t, ht⟩ := hj
            exact hij (hs.1.2.2.1 i j s t (by rw [← hc i s, ← hc j t]; exact ht.symm)).1
          not_boundsDisc := fun i ⟨f, hf, hb⟩ => hs.2.1 i ⟨f, hf, hb.trans (hr i)⟩ }
      obtain ⟨β, hαβ, hβ⟩ := exists_isIsotopic_isClosedLinkOf_flatLift (h0 α) hs.1 D
        (Equiv.refl _) fun i t => hc i t
      refine ⟨Multicurve.mk D, ?_⟩
      rw [Module.Basis.map_apply]
      refine (congrArg π ((hb _).trans (hlift D).symm)).trans ((hπ _ β hβ).trans ?_)
      exact (congrArg (quotientMap S u) (StatedSkeinAlgebra.mk_eq_of_isIsotopic hαβ)).symm
  rw [← hT]
  exact ⟨T.linearIndependent.linearIndepOn_id, T.span_eq⟩

end ReducedStatedSkeinAlgebra

end Canon.Skein

end
