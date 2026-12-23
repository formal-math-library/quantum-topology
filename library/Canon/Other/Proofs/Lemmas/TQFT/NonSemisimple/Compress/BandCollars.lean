import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.BandCobordism
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.TubeCollars

/-!
# The incoming collar of a surgered identity cylinder

The incoming collar of the surgered identity cylinder is carried over from times that the tube
misses, so it meets the graph in the carried vertical arcs only.

## Main results

* `Canon.DecoratedSurface.BandSurgery.hasAdaptedInCollar_cylinder`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedSurface.BandSurgery

open Canon.Manifold

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r} (B : S.BandSurgery)

/-- The heights of the shrunk collar. -/
private def height (z : EuclideanHalfSpace 1) : Icc (0 : ℝ) 1 :=
  intervalCollar (shrinkCoord B.shrink z)

private theorem height_mem_exterior (q : S.surface.carrier × EuclideanHalfSpace 1) :
    Prod.map id B.height q ∈ B.exterior := fun ⟨z, hz⟩ => by
  have h := (B.tube_mem (z, 0)).2.1
  rw [show B.tube (z, 0) = _ from hz] at h
  have h' := halfLineCoord_shrinkCoord_lt B.shrink_pos q.2
  change (1 / 4 : ℝ) < collarProfile (halfLineCoord (shrinkCoord B.shrink q.2)) at h
  rw [collarProfile_of_le (h'.le.trans B.shrink_le)] at h
  linarith [B.shrink_le]

/-- The incoming collar of the surgered identity cylinder is adapted. -/
theorem hasAdaptedInCollar_cylinder (U : UnrolledWeightModule r) (hU) :
    (B.cylinder U hU).HasAdaptedInCollar := by
  have hk : (0 : ℝ) < 2 * B.shrink := mul_pos two_pos B.shrink_pos
  have hF : ∀ s, HasDerivAt (fun u => collarProfile (2 * B.shrink * collarProfile (u / (2 *
      B.shrink)))) (deriv collarProfile (2 * B.shrink * collarProfile (s / (2 * B.shrink))) *
        (2 * B.shrink * (deriv collarProfile (s / (2 * B.shrink)) * (1 / (2 * B.shrink))))) s :=
    fun s => (differentiable_collarProfile _).hasDerivAt.comp s
      (((differentiable_collarProfile (s / (2 * B.shrink))).hasDerivAt.comp s
        ((hasDerivAt_id s).div_const _)).const_mul _)
  have hcol : (B.cylinder U hU).bordism.inCollar = B.glue ∘ Prod.map id B.height := by
    show B.manifold.inCollar = _
    rw [B.inCollar_eq]
    rfl
  refine DecoratedCobordism.hasAdaptedInCollar_of_tube (g := B.glue)
    (h := B.height) (f := fun u => collarProfile (2 * B.shrink * collarProfile (u / (2 *
      B.shrink))))
    (fun z => ((isLocalDiffeomorph_shrinkCoord B.shrink_pos) z).comp _ _
      (isLocalDiffeomorph_intervalCollar _))
    (fun s => (hF s).differentiableAt) (fun s => ?_) (fun z => ?_) (fun p hp => ?_) hcol id
    (fun _ _ _ => rfl) (fun _ => rfl) (fun e t ht hr => ?_) fun k => k.elim0
  · rw [(hF s).deriv]
    exact mul_pos (deriv_collarProfile_pos _) (mul_pos hk
      (mul_pos (deriv_collarProfile_pos _) (by positivity)))
  · show collarProfile (halfLineCoord (shrinkCoord B.shrink z)) = _
    rw [halfLineCoord_shrinkCoord B.shrink_pos]
  · obtain ⟨q, rfl⟩ := hp
    exact (B.isLocalDiffeomorphAt_glue (B.height_mem_exterior q)).mdifferentiableAt (by simp)
  · rw [hcol] at hr
    obtain ⟨q, hq⟩ := hr
    rcases e with l | i
    · exact absurd ⟨_, hq.symm⟩ (B.glue_notMem_core (B.height_mem_exterior q))
    · exact ⟨i, rfl, q, B.injOn_glue (B.height_mem_exterior q)
        (B.strandBand_mem_exterior i t) hq⟩

end Canon.DecoratedSurface.BandSurgery

end
