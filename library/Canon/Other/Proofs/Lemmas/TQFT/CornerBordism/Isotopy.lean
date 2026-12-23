import Canon.Other.Proofs.Lemmas.Manifold.LevelPreserving
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.TQFT.CornerBordism.MappingCylinder
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Isotopy invariance of mapping cylinders

Diffeomorphisms of bordisms relative to the boundary which are joined by a smooth family of such
diffeomorphisms, all agreeing with the collars on one neighbourhood of the boundary, have
equivalent mapping cylinders.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon.CornerBordism

open Canon.Manifold

variable {d : ℕ} {X Y : ClosedOrientedManifold d} {W W' : Bordism X Y}

/-- The two ends of a smooth family of diffeomorphisms relative to the boundary, agreeing with the
collars on a neighbourhood of the boundary independent of the time, have equivalent mapping
cylinders. -/
theorem isEquivalent_mappingCylinder_of_family (G : ℝ → Bordism.Iso W W')
    (hG : ContMDiff (𝓘(ℝ).prod (collarModel d)) (collarModel d) ∞
      fun p : ℝ × W.carrier ↦ (G p.1).toDiffeomorph p.2)
    (hin : ∀ x, ∀ᶠ p in 𝓝 (x, (0 : EuclideanHalfSpace 1)),
      ∀ t, (G t).toDiffeomorph (W.inCollar p) = W'.inCollar p)
    (hout : ∀ y, ∀ᶠ p in 𝓝 (y, (0 : EuclideanHalfSpace 1)),
      ∀ t, (G t).toDiffeomorph (W.outCollar p) = W'.outCollar p) :
    IsEquivalent (mappingCylinder_o (G 0)) (mappingCylinder_o (G 1)) := by
  refine IsEquivalent.symm ?_
  set β : Icc (0 : ℝ) 1 → ℝ := fun t ↦ Real.smoothTransition (3 * (t : ℝ) - 1) with hβdef
  have hβ : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ β :=
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff.comp
      contMDiff_subtypeVal_Icc
  have hβ0 : ∀ {t : Icc (0 : ℝ) 1}, (t : ℝ) ≤ 1 / 3 → β t = 0 := fun ht ↦
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hβ1 : ∀ {t : Icc (0 : ℝ) 1}, 2 / 3 ≤ (t : ℝ) → β t = 1 := fun ht ↦
    Real.smoothTransition.one_of_one_le (by linarith)
  let ψ (a : Icc (0 : ℝ) 1) : W.carrier ≃ₘ^∞⟮collarModel d, collarModel d⟯ W.carrier :=
    (G (β a)).toDiffeomorph.trans (G 0).toDiffeomorph.symm
  have hf : ContMDiff ((collarModel d).prod (𝓡∂ 1)) (collarModel d) ∞
      fun p : W.carrier × Icc (0 : ℝ) 1 ↦ ψ p.2 p.1 :=
    (G 0).toDiffeomorph.symm.contMDiff.comp
      (hG.comp ((hβ.comp contMDiff_snd).prodMk contMDiff_fst))
  obtain ⟨F, hF⟩ := exists_diffeomorph_levelPreserving hf (fun a ↦ (ψ a).bijective)
    fun a x ↦ ((ψ a).mfderivToContinuousLinearEquiv (by simp) x).bijective
  have hfix : ∀ p : W.carrier × Icc (0 : ℝ) 1, (p.2 : ℝ) ≤ 1 / 3 → F p = p := fun p hp ↦ by
    rw [hF]
    refine Prod.ext ?_ rfl
    show (G 0).toDiffeomorph.symm ((G (β p.2)).toDiffeomorph p.1) = p.1
    rw [hβ0 hp, Diffeomorph.symm_apply_apply]
  have hheight : ∀ {A : Type} [TopologicalSpace A] (a : A),
      ∀ᶠ p : A × EuclideanHalfSpace 1 in 𝓝 (a, 0),
        (intervalCollar p.2 : ℝ) ≤ 1 / 3 ∧ 2 / 3 ≤ (intervalFlip (intervalCollar p.2) : ℝ) := by
    intro A _ a
    have h0 : halfLineCoord ((a, (0 : EuclideanHalfSpace 1)) : A × _).2 < 1 / 16 := by
      rw [halfLineCoord_zero]; norm_num
    filter_upwards [(continuous_halfLineCoord.comp continuous_snd).continuousAt.eventually
      (eventually_lt_nhds h0)] with p (hp : halfLineCoord p.2 < 1 / 16)
    rw [coe_intervalFlip_apply, coe_intervalCollar, collarProfile_of_le hp.le]
    constructor <;> linarith
  have hside : ∀ {Z : ClosedOrientedManifold d} {c : Z.Collar → W.carrier}
      {c' : Z.Collar → W'.carrier},
      (∀ z, ∀ᶠ p in 𝓝 (z, 0), ∀ t, (G t).toDiffeomorph (c p) = c' p) →
      ∀ z : Z.carrier × Icc (0 : ℝ) 1, F ∘ cylinderSide c =ᶠ[𝓝 (z, 0)] cylinderSide c := by
    intro Z c c' hc z
    have ht : Tendsto (fun q : Z.SideCollar ↦ (q.1.1, q.2)) (𝓝 (z, 0)) (𝓝 (z.1, 0)) :=
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd).tendsto' _ _ rfl
    filter_upwards [ht.eventually (hc z.1)] with q hq
    rw [comp_apply, hF]
    refine Prod.ext ?_ rfl
    show (G 0).toDiffeomorph.symm ((G (β q.1.2)).toDiffeomorph (c (q.1.1, q.2))) = c (q.1.1, q.2)
    rw [hq, ← hq 0, Diffeomorph.symm_apply_apply]
  refine ⟨F, fun p ↦ ?_, fun w ↦ ?_, fun w ↦ ?_, hside hin, hside hout⟩
  · have : ConnectedSpace (Icc (0 : ℝ) 1) :=
      Subtype.connectedSpace (isConnected_Icc zero_le_one)
    have hev : (F : _ → _) =ᶠ[𝓝 (p.1, (0 : Icc (0 : ℝ) 1))] id := by
      filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt.eventually
        (eventually_le_nhds (show ((((p.1, (0 : Icc (0 : ℝ) 1)) :
          W.carrier × Icc (0 : ℝ) 1).2 : Icc (0 : ℝ) 1) : ℝ) < 1 / 3 by norm_num))] with q hq
      exact hfix q hq
    exact PreservesOrientationAt.of_isPreconnected
      (s := range fun t : Icc (0 : ℝ) 1 ↦ (p.1, t))
      (isPreconnected_range (continuous_const.prodMk continuous_id))
      (fun q _ ↦ (F.contMDiff.of_le (by simp)).contMDiffAt)
      (fun q _ ↦ bijective_differential (F.isLocalDiffeomorph q) (by simp))
      ⟨0, rfl⟩ ((preservesOrientationAt_id _).congr hev) ⟨p.2, rfl⟩
  · filter_upwards [hheight w] with q hq
    exact hfix _ hq.1
  · filter_upwards [hheight w] with q hq
    show F ((G 1).toDiffeomorph.symm q.1, intervalFlip (intervalCollar q.2)) =
      ((G 0).toDiffeomorph.symm q.1, intervalFlip (intervalCollar q.2))
    rw [hF]
    refine Prod.ext ?_ rfl
    show (G 0).toDiffeomorph.symm ((G (β _)).toDiffeomorph _) = _
    rw [hβ1 hq.2, Diffeomorph.apply_symm_apply]

end Canon.CornerBordism
