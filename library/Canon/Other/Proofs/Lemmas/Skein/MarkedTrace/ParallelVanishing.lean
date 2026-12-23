import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.ParallelSpan
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.ReducedSpanning
import Canon.Other.Proofs.Lemmas.Skein.MarkedTrace.Assembly
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.HalfDiscChain

/-!
# Links with an arc parallel to the boundary have no flat exponent

A link with an arc parallel to the boundary is a combination of multicurves with such an arc. A
multicurve with an arc parallel to the boundary moves, off the marked points and with its ends
fixed, to a diagram with a returning arc or to a normal one, whose colouring has a chain as the
moved arc is homotopic to the parallel one. So when the trace kills returning arcs and has no flat
exponent at normal diagrams with a chain, it has none at links with an arc parallel to the
boundary.

## Main results

* `Canon.MarkedSurface.hasBoundaryChain_of_motion`
* `Canon.MarkedSurface.not_isFlat_of_hasBoundaryParallelArc`
-/

noncomputable section

open Set Metric
open scoped Manifold

namespace Canon.MarkedSurface

open Skein TriangleGluing

variable {S : MarkedSurface}

section Motion

open scoped ContDiff

/-- A normal diagram that is the image, after a change of heights, of a diagram with a parallel
arc under a motion fixed on the boundary has a colouring with a chain. -/
theorem hasBoundaryChain_of_motion {T : IdealTriangulation S} (hG : T.gluing.HasNoEar)
    {α : Tangle S.punctured} {j : Fin α.numArcs} {g : closedBall (0 : ℂ) 1 → S.carrier}
    (hj : α.IsParallelArc j g) {Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun q : ℝ × S.punctured => Φ q.1 q.2)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦb : ∀ x : S.punctured, (x : S.carrier) ∈ S.boundary → ∀ s, Φ s x = x)
    (H : (α.map (Φ 1)).Heights) (hv : (α.map (Φ 1)).IsVertical)
    {c : Fin T.numFaces × Fin 3 → ℕ} (hn : T.IsNormalWithColour (H.tangle hv) c) :
    T.gluing.HasBoundaryChain c := by
  have hend : ∀ b s, Φ s (α.arc j (endTime b)).proj.1 = (α.arc j (endTime b)).proj.1 := fun b s =>
    hΦb _ ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 (α.isTangleBand.end_boundary j b)) s
  have hproj : ∀ u, (H.tangle hv).arcShadow j u = (Φ 1 (α.arc j u).proj.1 : S.carrier) :=
    fun u => rfl
  have hcont : ContinuousOn (fun q : ℝ × ℝ => Φ q.1 (α.arc j q.2).proj.1)
      (Icc 0 1 ×ˢ Icc 0 1) := by
    refine hΦ.continuous.comp_continuousOn (continuousOn_fst.prodMk ?_)
    exact (continuous_fst.comp_continuousOn (α.contMDiffOn_arcCurve j).continuousOn).comp
      continuousOn_snd fun q hq => hq.2
  refine hn.hasBoundaryChain_of_halfDisc hG j hj.isEmbedding hcont (fun u _ => (hproj u).symm)
    (fun v _ => ⟨?_, ?_⟩) (fun u hu w hw e => hj.injOn hu hw (by simpa [hΦ0] using e)) ?_ hj.lower
    hj.marked
  · simpa [endTime, hΦ0] using hend false v
  · simpa [endTime, hΦ0] using hend true v
  · simpa [hΦ0] using hj.upper

end Motion

variable {R : Type*} [CommRing R] {A : Rˣ} {T : IdealTriangulation S} {K : Type*} [Field K]
  {φ : R →+* K} {ω : Kˣ}

/-- **A link with an arc parallel to the boundary has no flat exponent** under a trace that kills
returning arcs and has none at normal diagrams with a chain. -/
theorem not_isFlat_of_hasBoundaryParallelArc (hG : T.gluing.HasNoEar)
    (f : S.MarkedSkeinAlgebra R A →+* T.gluing.ChekhovFockAlgebra ω)
    (hf : ∀ (r : R) a, f (r • a) = φ r • f a)
    (hback : ∀ α h, HasReturningArc α → f (MarkedSkeinAlgebra.mk R A α h) = 0)
    (hstate : ∀ α h c, α.toTangle.IsPositivelyOrdered → T.IsNormalWithColour α.toTangle c →
      T.gluing.HasBoundaryChain c → ∀ y, (BasedQuantumTorus.basis ω T.gluing.skewAdjacency).repr
        (f (MarkedSkeinAlgebra.mk R A α h)) y ≠ 0 → ¬T.gluing.IsFlat y)
    {α : StatedTangle S.punctured} {h : S.IsLink α}
    (hα : S.HasBoundaryParallelArc α)
    {y : Fin T.numEdges → ℤ} (hy : (BasedQuantumTorus.basis ω T.gluing.skewAdjacency).repr
      (f (MarkedSkeinAlgebra.mk R A α h)) y ≠ 0) :
    ¬T.gluing.IsFlat y := by
  intro hflat
  let V : Submodule R (S.MarkedSkeinAlgebra R A) :=
    { carrier := {v | (BasedQuantumTorus.basis ω T.gluing.skewAdjacency).repr (f v) y = 0}
      add_mem' := fun {v w} hv hw => show _ = _ by
        rw [map_add, map_add, Finsupp.add_apply, hv, hw, add_zero]
      zero_mem' := show _ = _ by rw [map_zero, map_zero, Finsupp.zero_apply]
      smul_mem' := fun r v hv => show _ = _ by
        rw [hf, map_smul, Finsupp.smul_apply, hv, smul_zero] }
  refine hy ((Submodule.span_le (p := V)).2 ?_ (mk_mem_span_parallelClasses R A h hα))
  rintro _ ⟨C, j, g, hj, rfl⟩
  obtain ⟨Φ, hΦ, hΦ0, hΦb, hiso, hr | ⟨H, hv, hp, c, hn⟩⟩ :=
    C.exists_motion_isNormalWithColour_or_returning T
  · show _ = _
    rw [MarkedSkeinAlgebra.mk_eq_of_isIsotopic C.isLink (C.isLink.of_isIsotopic hiso) hiso,
      hback _ _ hr, map_zero, Finsupp.zero_apply]
  · have hiso' : C.link.IsIsotopic ⟨H.tangle hv, C.link.state⟩ :=
      hiso.trans _ _ _ (Tangle.Heights.isIsotopic (C.link.map (Φ 1)) H hv)
    show _ = _
    rw [MarkedSkeinAlgebra.mk_eq_of_isIsotopic C.isLink (C.isLink.of_isIsotopic hiso') hiso']
    exact not_not.1 fun hne => hstate _ _ c hp hn
      (hasBoundaryChain_of_motion hG hj hΦ hΦ0 hΦb H hv hn) y hne hflat

end Canon.MarkedSurface

end
