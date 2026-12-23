import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.Band
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.BandCobordism
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.CutSurface

/-!
# One step of the compression of a decorated surface

If every component has a point of no integral degree and one is not simply connected, a band can
be cut, and the new surface again has such points in every component.

## Main definitions

* `Canon.DecoratedSurface.HasNonintegralPoints`

## Main results

* `Canon.DecoratedSurface.HasNonintegralPoints.exists_isBandCut`
* `Canon.DecoratedSurface.hasNonintegralPoints_cutSurface`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Real

namespace Canon.DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo]

/-- Every component holds a point whose colour has no integral degree. -/
def HasNonintegralPoints (S : DecoratedSurface r) : Prop :=
  ∀ x, ∃ j, (S.point j).proj ∈ connectedComponent x ∧
    ∀ d, UnrolledWeightModule.weightDegree d (S.colour j) →
      ∀ n : ℤ, d ≠ QuotientAddGroup.mk (n : ℂ)

theorem natCard_connectedComponents (S : DecoratedSurface r) :
    Nat.card (ConnectedComponents S.surface.carrier) = S.numComponents :=
  (Nat.card_eq_of_bijective _ S.bijective_component).symm.trans (Nat.card_fin _)

variable {S : DecoratedSurface r}

namespace IsBandCut

variable {γ : SimpleClosedCurve (𝓡 2) S.surface.carrier} {c : γ.CutAndCap}
  {U : UnrolledWeightModule r} (h : S.IsBandCut c U)

include h

/-- Every component of the cut surface keeps a point of no integral degree. -/
theorem hasNonintegralPoints_cutSurface (hS : S.HasNonintegralPoints)
    (L : Submodule ℝ (RealFirstCohomology c.surface.carrier))
    (hL : IsLagrangian c.surface.cupForm L) :
    (h.cutSurface L hL).HasNonintegralPoints := by
  intro y
  obtain ⟨k, hk⟩ := h.bijective_component.2 (ConnectedComponents.mk y)
  obtain ⟨j, hj, hd⟩ := hS (S.basePoint k)
  refine ⟨Fin.castAdd 2 j, ?_, fun d hd' => hd d ?_⟩
  · show (h.point (Fin.castAdd 2 j)).proj ∈ connectedComponent y
    rw [h.point_castAdd, connectedComponent_eq (ConnectedComponents.coe_eq_coe'.1 hk)]
    exact ((h.isPreconnected_diff (S.basePoint k)).image c.toFun
      (c.contMDiffOn_toFun.continuousOn.mono fun x hx => hx.2)).subset_connectedComponent
        ⟨_, ⟨mem_connectedComponent, h.basePoint_mem_compl k⟩, rfl⟩
        ⟨_, ⟨hj, h.point_mem_compl j⟩, rfl⟩
  · have hcol : (h.cutSurface L hL).colour (Fin.castAdd 2 j) = S.colour j :=
      Fin.addCases_left (motive := fun _ => UnrolledWeightModule r) (left := S.colour)
        (right := fun _ => U) j
    exact hcol ▸ hd'

end IsBandCut

/-- A surface with a point of no integral degree in each component, one of them not simply
connected, has a band to cut: the class has no integral value on its core, and any colour of the
opposite degree can be put on the two new points. -/
theorem HasNonintegralPoints.exists_isBandCut (hS : S.HasNonintegralPoints)
    {x : S.surface.carrier} (hx : ¬ SimplyConnectedSpace ↥(connectedComponent x)) :
    ∃ (B : S.BandSurgery) (γ : SimpleClosedCurve (𝓡 2) S.surface.carrier) (c : γ.CutAndCap),
      c.band = B.band ∧
      (∀ n : ℤ, RelativeCohomologyOne.toHomologyHom S.omega (loopHomologyClass B.coreLoop) ≠
        QuotientAddGroup.mk (n : ℂ)) ∧
      ∀ U, UnrolledWeightModule.weightDegree
          (-RelativeCohomologyOne.toHomologyHom S.omega (loopHomologyClass B.coreLoop)) U →
        S.IsBandCut c U := by
  obtain ⟨j, hj, hd⟩ := hS x
  obtain ⟨e, he, hsub, hdiff, hval⟩ := S.exists_compressionBand hj hd hx
  obtain ⟨B, hB⟩ := BandSurgery.exists_of_band he fun y hy => (hsub hy).2
  obtain ⟨c, hc⟩ := (he.parallel 0).exists_cutAndCap_band he fun _ => rfl
  refine ⟨B, _, c, hc.trans hB.symm, hval _ fun t => by rw [B.coreLoop_exp, hB], fun U hU => ?_⟩
  refine ⟨fun y hy => (hsub (hc ▸ hy)).2, fun y => ?_, fun δ hδ => ?_⟩
  · by_cases hy : y ∈ connectedComponent x
    · rw [← connectedComponent_eq hy]
      exact hdiff
    · have hdisj : connectedComponent y \ (he.parallel 0).range = connectedComponent y :=
        sdiff_eq_left.2 (disjoint_left.2 fun z hz ⟨t, ht⟩ => hy (by
          rw [connectedComponent_eq (hsub ⟨(t, 0), ht⟩).1, ← connectedComponent_eq hz]
          exact mem_connectedComponent))
      rw [hdisj]
      exact isPreconnected_connectedComponent
  · have hδB : δ = B.coreLoop := ContinuousMap.ext fun w => Subtype.ext <| by
      obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * π * t) = w := by
        obtain ⟨a, rfl⟩ := Circle.exp_surjective w
        exact ⟨a / (2 * π), by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩
      rw [hδ, B.coreLoop_exp, hc, hB]
    exact hδB ▸ hU

end Canon.DecoratedSurface

end
