import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.HalfLine
import Canon.Other.Proofs.Lemmas.Manifold.GlueProd.Orientation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Recollar
import Canon.Other.Proofs.TQFT.NonSemisimple.Pants

/-!
# Collars run at another speed

A collar run at a positive constant multiple of its speed is a collar, and a planar cobordism or
a unit ball with other collars of the same parametrised boundary is again one.

## Main results

* `Canon.Bordism.areCollars_scale`;
* `Canon.DecoratedCobordism.IsPlanarIn.withCollars`,
  `Canon.DecoratedCobordism.IsUnitBall.withCollars`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

open Canon.Manifold
open HalfLineSum (scale scaleDiffeomorph contMDiff_scale isOrientationPreserving_scale)

private theorem scale_zero {a : ℝ} : scale a 0 = 0 :=
  halfLineMk_of_nonpos (by simp)

namespace Bordism

variable {X Y : ClosedOrientedManifold 2}

/-- The incoming collar and the outgoing one at `a` times its speed are collars. -/
theorem areCollars_scale (W : Bordism X Y) {a : ℝ} (ha : 0 < a) :
    W.AreCollars W.inCollar (W.outCollar ∘ Prod.map id (scale a)) where
  isOpenEmbedding_left := W.isOpenEmbedding_inCollar
  isOpenEmbedding_right := W.isOpenEmbedding_outCollar.comp
    ((Diffeomorph.refl (𝓡 2) Y.carrier ∞).prodCongr
      (scaleDiffeomorph a ha)).toHomeomorph.isOpenEmbedding
  isLocalDiffeomorph_left := W.isLocalDiffeomorph_inCollar
  isLocalDiffeomorph_right := fun q ↦
    (((Diffeomorph.refl (𝓡 2) Y.carrier ∞).prodCongr
      (scaleDiffeomorph a ha)).isLocalDiffeomorph q).comp (g := W.outCollar)
        (hg := W.isLocalDiffeomorph_outCollar _)
  isOrientationPreserving := W.isOrientationPreserving_inCollar
  isOrientationReversing :=
    IsOrientationPreserving.comp W.isOrientationReversing_outCollar
      (fun q : Y.Collar ↦ PreservesOrientationAt.prodMap (preservesOrientationAt_id q.1)
        (isOrientationPreserving_scale ha q.2) mdifferentiableAt_id
        ((contMDiff_scale ha.le).mdifferentiable (by simp) q.2))
      (W.isLocalDiffeomorph_outCollar.mdifferentiable (by simp))
      (((Diffeomorph.refl (𝓡 2) Y.carrier ∞).prodCongr (scaleDiffeomorph a ha)).mdifferentiable
        (by simp))
  disjoint := W.disjoint_collars.mono_right (range_comp_subset_range _ _)
  inFace_eq _ := rfl
  outFace_eq y := congrArg (fun z ↦ W.outCollar (y, z)) scale_zero

end Bordism

namespace DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {R S : DecoratedSurface r} {M : DecoratedCobordism R S}
  {cI : R.surface.Collar → M.Carrier} {cO : S.surface.Collar → M.Carrier}

/-- A planar cobordism with other collars is planar. -/
theorem IsPlanarIn.withCollars {D : Set (EuclideanSpace ℝ (Fin 3))}
    {ι : M.Carrier → EuclideanSpace ℝ (Fin 3)} (hpl : M.IsPlanarIn D ι)
    (h : M.bordism.AreCollars cI cO) : (M.withCollars h).IsPlanarIn D ι := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, himg, hband, hzero⟩ := hpl
  refine ⟨h₁, h₂, h₃, h₄, h₅, himg, hband, fun p q γ hp hq hγ ↦ ?_⟩
  have hbase : (M.withCollars h).basePoints = M.basePoints := by
    show _ ∪ _ = _
    rw [Bordism.inFace_withCollars h, Bordism.outFace_withCollars h]
  exact (RelativeCohomologyOne.pathValue_map _ _ γ hp hq _).trans
    (hzero _ _ _ (hbase.subset hp) (hbase.subset hq) hγ)

/-- The unit ball with other collars is one. -/
theorem IsUnitBall.withCollars {n : ℤ}
    {M : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.gradingSphere r n)}
    {cI : (DecoratedSurface.empty r).surface.Collar → M.Carrier}
    {cO : (DecoratedSurface.gradingSphere r n).surface.Collar → M.Carrier}
    (hX : M.IsUnitBall) (h : M.bordism.AreCollars cI cO) : (M.withCollars h).IsUnitBall := by
  obtain ⟨hn, hw, hl, hc, he, ι, hpl, hout, harc⟩ := hX
  exact ⟨hn, hw, hl, hc, he, ι, hpl.withCollars h,
    fun y ↦ (congrArg ι (congrFun (Bordism.outFace_withCollars h) y)).trans (hout y), harc⟩

end DecoratedCobordism

end Canon

end
