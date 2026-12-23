import Canon.Other.Proofs.Lemmas.Skein.Stated.SkeinMap
import Canon.Other.Proofs.Skein.QuantumTrace.StateSum

/-!
# A gluing seen through diffeomorphisms of its pieces

The pieces of a glued surface can be replaced by diffeomorphic ones. A framed point of a new piece
projects where its image in the old piece does, so inverse images correspond.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

open Skein

namespace Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace (EuclideanHalfSpace 2) F']
  [IsManifold (𝓡∂ 2) ∞ F']

omit [IsManifold (𝓡∂ 2) ∞ F] [IsManifold (𝓡∂ 2) ∞ F'] in
lemma framedMap_symm_image (ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F') (A : Set (FramedPoint F')) :
    framedMap ψ.symm '' A = framedMap ψ ⁻¹' A := by
  ext q
  constructor
  · rintro ⟨a, ha, rfl⟩
    rwa [mem_preimage, framedMap_symm_apply]
  · exact fun hq => ⟨_, hq, framedMap_symm_apply ψ.symm q⟩

/-- The image of a stack with any states is the stack of the images of the factors. -/
lemma StatedTangle.stack_map_state (ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F') (β α : StatedTangle F)
    (s : (β.stack α).End → ℤˣ) :
    (⟨(β.stack α).toTangle.map ψ, s⟩ : StatedTangle F') =
      ((⟨β.toTangle, fun p => s (Fin.castAdd _ p.1, p.2)⟩ : StatedTangle F).map ψ).stack
        ((⟨α.toTangle, fun p => s (Fin.natAdd _ p.1, p.2)⟩ : StatedTangle F).map ψ) := by
  let α' : StatedTangle F := ⟨α.toTangle, fun p => s (Fin.natAdd _ p.1, p.2)⟩
  let β' : StatedTangle F := ⟨β.toTangle, fun p => s (Fin.castAdd _ p.1, p.2)⟩
  refine Eq.trans ?_ (StatedTangle.map_stack ψ β' α')
  refine congrArg (fun t => (⟨(β.stack α).toTangle.map ψ, t⟩ : StatedTangle F'))
    (funext fun p => ?_)
  obtain ⟨i, b⟩ := p
  induction i using Fin.addCases with
  | left i =>
    show _ = Fin.append (fun i b => β'.state (i, b)) (fun i b => α'.state (i, b)) _ b
    rw [Fin.append_left]
  | right i =>
    show _ = Fin.append (fun i b => β'.state (i, b)) (fun i b => α'.state (i, b)) _ b
    rw [Fin.append_right]

/-- The support of the image of a tangle. -/
lemma Tangle.support_map' (T : Tangle F) (ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F') :
    (T.map ψ).support = framedMap ψ '' T.support :=
  StatedTangle.support_map ψ ⟨T, fun _ => 1⟩

end Skein

namespace SurfaceGluing

variable {S : MarkedSurface} (G : SurfaceGluing S) (P : Fin G.numPieces → MarkedSurface)
  (ψ : ∀ k, (P k).punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (G.piece k).punctured)
  (ho : ∀ k, IsOrientationPreserving (P k).puncturedOrientation
    (G.piece k).puncturedOrientation (ψ k))

/-- The gluing with its pieces replaced by diffeomorphic ones. -/
def congrPieces : SurfaceGluing S where
  numPieces := G.numPieces
  piece := P
  numCuts := G.numCuts
  cutArc := G.cutArc
  cutArc_isInterior := G.cutArc_isInterior
  cutArc_disjoint := G.cutArc_disjoint
  proj k z := G.proj k (ψ k z)
  proj_contMDiff k := (G.proj_contMDiff k).comp (ψ k).contMDiff
  proj_orientation k := IsOrientationPreserving.comp (G.proj_orientation k) (ho k)
    ((G.proj_contMDiff k).mdifferentiable (by simp)) ((ψ k).contMDiff.mdifferentiable (by simp))
  isQuotientMap := G.isQuotientMap.comp
    (Topology.IsQuotientMap.of_inverse
      (g := fun z : (Σ k, (P k).punctured) => (⟨z.1, ψ z.1 z.2⟩ : Σ k, (G.piece k).punctured))
      (f := fun z => ⟨z.1, (ψ z.1).symm z.2⟩)
      (continuous_sigma fun k => (continuous_sigmaMk (σ := fun k => ↥(P k).punctured)
        (i := k)).comp
        (ψ k).symm.continuous)
      (continuous_sigma fun k => (continuous_sigmaMk (σ := fun k => ↥(G.piece k).punctured)
        (i := k)).comp
        (ψ k).continuous)
      fun z => Sigma.ext rfl (heq_of_eq ((ψ z.1).apply_symm_apply z.2)))
  injective_off_cut := by
    rintro ⟨k, x⟩ ⟨l, y⟩ h hc
    have e := G.injective_off_cut ⟨k, ψ k x⟩ ⟨l, ψ l y⟩ h hc
    obtain rfl : k = l := congrArg Sigma.fst e
    exact congrArg _ ((ψ k).injective (eq_of_heq (Sigma.mk.inj e).2))
  fibre_cut y hy := by
    obtain ⟨h₂, hb⟩ := G.fibre_cut y hy
    let e : (Σ k, (P k).punctured) ≃ (Σ k, (G.piece k).punctured) :=
      Equiv.sigmaCongrRight fun k => (ψ k).toEquiv
    refine ⟨?_, fun x hx => ?_⟩
    · exact Eq.trans (Set.ncard_preimage_of_injective_subset_range (f := e)
        (s := {x | G.proj x.1 x.2 = y}) e.injective fun z _ => e.surjective z) h₂
    · refine ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1 ?_
      exact (isBoundaryPoint_diffeomorph (ψ x.1) x.2).1
        (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2 (hb (e x) hx))

/-- A framed point of a new piece projects where its image in the old piece does. -/
lemma framedProj_congrPieces (k : Fin G.numPieces) (q : FramedPoint (P k).punctured) :
    (G.congrPieces P ψ ho).framedProj k q = G.framedProj k (framedMap (ψ k) q) :=
  congrFun (tangentMap_comp (g := G.thickProj k) (f := thickMap (ψ k))
    ((((G.proj_contMDiff k).comp contMDiff_fst).prodMk contMDiff_snd).mdifferentiable (by simp))
    ((contMDiff_thickMap (ψ k)).mdifferentiable (by simp))) q

/-- Inverse images correspond. -/
lemma isPreimage_congrPieces {α : Tangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured}
    (h : G.IsPreimage α β) :
    (G.congrPieces P ψ ho).IsPreimage α fun k => (β k).map (ψ k).symm := fun k => by
  refine ((β k).support_map' (ψ k).symm).trans ?_
  rw [framedMap_symm_image, h k]
  exact Set.ext fun q => (iff_of_eq
    (congrArg (· ∈ α.support) (G.framedProj_congrPieces P ψ ho k q))).symm

end SurfaceGluing

end Canon
