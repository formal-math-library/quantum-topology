import Canon.Other.Proofs.Lemmas.Manifold.TangentMapFamily
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinning.EdgeMotion
import Canon.Other.Proofs.Lemmas.Skein.TangleMap
import Canon.Other.Proofs.Skein.MarkedMulticurve

/-!
# Multicurves moved by families of diffeomorphisms

A smooth family of diffeomorphisms of the surface without its marked points that starts at the
identity carries a flat tangle through flat tangles, and so a multicurve to an isotopic one.

## Main results

* `Canon.MarkedSurface.FlatMulticurve.exists_isIsotopic_map`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {F' : Type*} [TopologicalSpace F']
  [ChartedSpace (EuclideanHalfSpace 2) F'] [IsManifold (𝓡∂ 2) ∞ F'] {T : Tangle F}

omit [IsManifold (𝓡∂ 2) ∞ F] [IsManifold (𝓡∂ 2) ∞ F'] in
lemma vector_map_of_vertical (ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F') {q : FramedPoint F} {c : ℝ}
    (h : q.vector = (0, c)) :
    FramedPoint.vector (tangentMap thickeningModel thickeningModel (thickMap ψ) q) = (0, c) := by
  show mfderiv thickeningModel thickeningModel (thickMap ψ) q.proj q.vector = _
  rw [h, mfderiv_thickMap]
  exact Prod.ext (map_zero _) rfl

/-- A diffeomorphism carries embedded diagrams to embedded diagrams. -/
lemma Tangle.IsEmbeddedDiagram.map (h : T.IsEmbeddedDiagram) (ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F') :
    (T.map ψ).IsEmbeddedDiagram := by
  obtain ⟨hl, ha, hll, hla, haa⟩ := h
  refine ⟨fun i t => ?_, fun i t ht => ?_, fun i j s t e => hll i j s t (ψ.injective e),
    fun i j s t ht e => hla i j s t ht (ψ.injective e),
    fun i j s hs t ht e => haa i j s hs t ht (ψ.injective e)⟩
  · obtain ⟨c, hc, e⟩ := hl i t
    exact ⟨c, hc, vector_map_of_vertical ψ e⟩
  · obtain ⟨c, hc, e⟩ := ha i t ht
    exact ⟨c, hc, vector_map_of_vertical ψ e⟩

/-- A loop whose image under a diffeomorphism bounds a disc bounds a disc. -/
lemma Tangle.IsTrivialLoop.of_map {ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F'} {i : Fin T.numLoops}
    (h : (T.map ψ).IsTrivialLoop i) : T.IsTrivialLoop i := by
  obtain ⟨f, hf, hrim⟩ := h
  refine ⟨ψ.symm ∘ f, ψ.symm.toHomeomorph.isEmbedding.comp hf, ?_⟩
  rw [image_comp, hrim, ← range_comp]
  exact congrArg range (funext fun t => ψ.symm_apply_apply _)

end Canon.Skein

namespace Canon.MarkedSurface

open Canon.Skein

variable {S : MarkedSurface} {Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured}
  (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun p : ℝ × S.punctured => Φ p.1 p.2)
  (h0 : ∀ y, Φ 0 y = y)
include hΦ h0

/-- The stages of a motion of a flat tangle with ends on circles with marked points are flat. -/
lemma IsFlat.map_family {T : Tangle S.punctured} (h : IsFlat T)
    (hT : ∀ p : T.End, HasMarkedCircle (T.endPoint p).proj.1) (a : ℝ) :
    IsFlat (T.map (Φ a)) := by
  refine ⟨h.1.map _, fun i hi => h.2.1 i (hi.of_map), fun p q hpq => h.2.2 p q ?_⟩
  have hs := sameBoundaryEdge_of_boundaryPrecedes hpq
  have hs' : SameBoundaryEdge (T.endPoint p).proj.1 (T.endPoint q).proj.1 :=
    (sameBoundaryEdge_family hΦ h0 a (T.isTangleBand.end_boundary p.1 p.2)).trans
      (hs.trans (sameBoundaryEdge_family hΦ h0 a (T.isTangleBand.end_boundary q.1 q.2)).symm)
  have hm : HasMarkedCircle (Φ a (T.endPoint p).proj.1) :=
    (hT p).of_sameBoundaryEdge
      (sameBoundaryEdge_family hΦ h0 a (T.isTangleBand.end_boundary p.1 p.2))
  have hne : (T.endPoint p).proj.1 ≠ (T.endPoint q).proj.1 := fun e =>
    not_boundaryPrecedes_self hm (by
      have := hpq
      rwa [show ((T.map (Φ a)).endPoint q).proj.1 = ((T.map (Φ a)).endPoint p).proj.1 from
        congrArg (Φ a) e.symm] at this)
  exact (boundaryPrecedes_or hs' hne).resolve_right fun hr =>
    not_boundaryPrecedes_symm hm hpq (boundaryPrecedes_family hΦ h0 a (hT q) hr)

/-- A motion carries links to links. -/
lemma IsLink.map_family {α : StatedTangle S.punctured} (h : S.IsLink α) (a : ℝ) :
    S.IsLink ⟨α.toTangle.map (Φ a), α.state⟩ :=
  ⟨h.1, fun p => Skein.HasMarkedCircle.of_sameBoundaryEdge (h.2 p)
    (sameBoundaryEdge_family hΦ h0 a (α.isTangleBand.end_boundary p.1 p.2))⟩

/-- A motion carries a multicurve to an isotopic one. -/
theorem FlatMulticurve.exists_isIsotopic_map (C : S.FlatMulticurve) :
    ∃ C' : S.FlatMulticurve, C.IsIsotopic C' ∧
      C'.link = ⟨C.link.toTangle.map (Φ 1), C.link.state⟩ := by
  refine ⟨⟨_, C.isLink.map_family hΦ h0 1, C.isFlat.map_family hΦ h0 C.isLink.2 1⟩, ?_, rfl⟩
  have hm : ContMDiff (𝓘(ℝ).prod thickeningModel) thickeningModel ∞
      fun p : ℝ × (S.punctured × ℝ) => thickMap (Φ p.1) p.2 :=
    (hΦ.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  have hid : ∀ q : FramedPoint S.punctured,
      tangentMap thickeningModel thickeningModel (thickMap (Φ 0)) q = q := fun q => by
    rw [show thickMap (Φ 0) = id from funext fun z => Prod.ext (h0 z.1) rfl, tangentMap_id]
    rfl
  refine ⟨fun i p => tangentMap thickeningModel thickeningModel (thickMap (Φ p.1))
      (C.link.loop i p.2),
    fun i p => tangentMap thickeningModel thickeningModel (thickMap (Φ p.1)) (C.link.arc i p.2),
    fun s => (C.link.toTangle.map (Φ s)).isTangleBand, fun i => ?_, fun i => ?_,
    fun s => C.isFlat.map_family hΦ h0 C.isLink.2 s, fun i t => hid _, fun i t _ => hid _, rfl⟩
  · exact (contMDiff_tangentMap_family (g := fun x => thickMap (Φ x)) hm).comp
      (contDiff_fst.contMDiff.prodMk ((C.link.isTangleBand.loops.smooth i).comp
        contDiff_snd.contMDiff))
  · exact (contMDiff_tangentMap_family (g := fun x => thickMap (Φ x)) hm).comp_contMDiffOn
      (contDiff_fst.contMDiff.contMDiffOn.prodMk ((C.link.isTangleBand.smooth i).comp
        contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2))

end Canon.MarkedSurface

end
