import Canon.Other.Proofs.Lemmas.Skein.Positivity.NullChains
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Trails

/-!
# Null chains depend only on the points of a diagram

A chain of a diagram lifts to a diagram with the same points as a chain with the same value, since
a lift cannot run around a whole loop within a chain.

## Main results

* `Canon.MarkedSurface.CurveDiagram.nullCrossings_eq_of_image_eq`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {D D' : CurveDiagram S}

private lemma nullCrossings_subset_of_image_eq (h : D.image = D'.image) :
    D.nullCrossings ⊆ D'.nullCrossings := by
  rintro _ ⟨i, s, hs, t, ht, ⟨hst, hts, he⟩, rfl, x₀, hrun, -, hval⟩
  have hin : Icc s t ⊆ innerDomain (D.isArc i) :=
    (isPreconnected_innerDomain _).ordConnected.out hs ht
  rw [uIcc_of_le hst.le] at hrun
  obtain ⟨k, w, hw, hmono, hl, hseg⟩ := exists_lift_Icc (D := D') hst hin
    fun r hr => h ▸ D.apply_mem_image i (innerDomain_subset _ (hin hr))
  have hs' : s ∈ Icc s t := left_mem_Icc.2 hst.le
  have ht' : t ∈ Icc s t := right_mem_Icc.2 hst.le
  have hne : w s ≠ w t := by
    rcases hmono with hm | hm
    · exact (hm hs' ht' hst).ne
    · exact (hm hs' ht' hst).ne'
  -- a lift running around a whole loop would pass the place at `s` again
  have hlt : |w t - w s| < 1 := by
    by_contra hge
    rw [not_lt] at hge
    have hA : D'.isArc k = false := by
      by_contra hA
      rw [Bool.not_eq_false] at hA
      have h1 := (hl s hs').1
      have h2 := (hl t ht').1
      rw [hA] at h1 h2
      rcases le_abs.1 hge with h' | h' <;> linarith [h1.1, h1.2, h2.1, h2.2]
    obtain ⟨z, hz, hzm⟩ : ∃ z : ℤ, z ≠ 0 ∧ w s + z ∈ uIcc (w s) (w t) := by
      rcases le_abs.1 hge with h' | h'
      · exact ⟨1, one_ne_zero,
          by push_cast; rw [uIcc_of_le (by linarith)]; constructor <;> linarith⟩
      · exact ⟨-1, by omega, by push_cast; rw [uIcc_of_ge (by linarith)]; constructor <;> linarith⟩
    obtain ⟨r, hr, hrw⟩ := intermediate_value_uIcc (uIcc_of_le hst.le ▸ hw) hzm
    rw [uIcc_of_le hst.le] at hr
    obtain ⟨ρ, hρ, hvs⟩ := exists_smul_velocity_lift hst hin hw hl hs'
    obtain ⟨σ, hσ, hvr⟩ := exists_smul_velocity_lift hst hin hw hl hr
    have hez : D'.curve k (w s + z) = D'.curve k (w s) :=
      D'.isTransverse.apply_add_int (by simp [hA]) _
    rw [hrw, hA, D'.curveVelocityWithin_add_int hA, ← hA] at hvr
    obtain ⟨-, y, -, hy⟩ := D.samePlace_of_velocity (hin hs') (hin hr)
      (show D.curve i s = D.curve i r by rw [← (hl s hs').2, ← (hl r hr).2, hrw, hez])
      (r := ρ * σ⁻¹) (by rw [hvs, hvr, smul_smul, mul_assoc, inv_mul_cancel₀ hσ, mul_one])
    have h1 : (y : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hr.2]
    have h2 : ((-1 : ℤ) : ℝ) < y := by push_cast; linarith [hr.1]
    rw [Int.cast_lt] at h1 h2
    obtain rfl : y = 0 := by omega
    rw [Int.cast_zero, add_zero] at hy
    rw [hy] at hrw
    exact hz (by exact_mod_cast (by linarith : (z : ℝ) = 0))
  -- the lifted chain has the value of the chain
  have hrun' : RunsIn x₀ (D'.curve k) (uIcc (w s) (w t)) := by
    have himg : uIcc (w s) (w t) ⊆ w '' Icc s t := by
      have := intermediate_value_uIcc (uIcc_of_le hst.le ▸ hw)
      rwa [uIcc_of_le hst.le] at this
    refine ⟨(D'.isTransverse.continuousOn k).mono fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨r, hr, rfl⟩ := himg hy; exact innerDomain_subset _ (hl r hr).1
    · obtain ⟨r, hr, rfl⟩ := himg hy; rw [(hl r hr).2]; exact hrun.2 r hr
  have hclosed : D'.curve k (w s) = D'.curve k (w t) := by rw [(hl s hs').2, (hl t ht').2, he]
  have hnull : IsNullSegment S.freePoints (D'.curve k) (w s) (w t) :=
    ⟨x₀, hrun', hclosed, (hseg x₀ hrun s hs' t ht').symm.trans hval⟩
  rw [abs_lt] at hlt
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact ⟨k, w s, (hl s hs').1, w t, (hl t ht').1, ⟨h', by linarith, hclosed⟩, (hl s hs').2, hnull⟩
  · exact ⟨k, w t, (hl t ht').1, w s, (hl s hs').1, ⟨h', by linarith, hclosed.symm⟩,
      (hl t ht').2.trans he.symm, hnull.swap⟩

/-- Diagrams with the same points have the same null crossings. -/
theorem nullCrossings_eq_of_image_eq (h : D.image = D'.image) :
    D.nullCrossings = D'.nullCrossings :=
  (nullCrossings_subset_of_image_eq h).antisymm (nullCrossings_subset_of_image_eq h.symm)

end Canon.MarkedSurface.CurveDiagram

end
