import Canon.Lemmas.Hyperbolic.LiftedHolonomy
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Covolume
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.GaugeExistence
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.StripCusp

/-!
# The deformed gauges at the complete structure

At the parameter zero the holonomy of the shapes is the inclusion, so a deformed gauge is a gauge
of every complete structure whose group is the figure-eight group.

## Main results

* `WRT.FigureEightAsymptotics.stripHolonomy_zero`
* `WRT.FigureEightAsymptotics.IsStripGauge.isGauge`
-/

noncomputable section

open Complex Matrix
open scoped MatrixGroups

namespace WRT.FigureEightAsymptotics

open Hyperbolic Hyperbolic.UpperHalfSpace
open SpineCalculus.InfinitesimalRigidity (IsCuspSystem)

/-- At the parameter zero the holonomy of the shapes is the inclusion. -/
theorem stripHolonomy_zero (x : complementGroup) : stripHolonomy 0 x = x.1 := by
  rw [stripHolonomy, Canon.UpperHalfSpace3.FigureEight.Parameters.ofStrip_zero,
    Canon.UpperHalfSpace3.FigureEight.Parameters.holonomy_regular]
  exact isometryGroupEquiv.symm_apply_apply x.1

/-- **A deformed gauge at zero is a gauge** of each structure with the figure-eight group. -/
theorem IsStripGauge.isGauge {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    (hS : S.Γ = complementGroup) {ht : Unit → ℝ}
    (hsys : IsCuspSystem complementGroup (fun _ : Unit => (1 : SL(2, ℂ))) ht) {U W : ℂ}
    {g : UpperHalfSpace → SL(2, ℂ)} (hg : IsStripGauge 0 U W g) : S.IsGauge g := by
  obtain ⟨hsm, heq, T, l, hT0, -, htri, -⟩ := hg
  refine ⟨hsm, fun γ hγ p => ?_, ?_⟩
  · rw [hS] at hγ
    have h := heq ⟨γ, hγ⟩ p
    rwa [stripHolonomy_zero] at h
  obtain ⟨K, hK, hcov⟩ := hsys.exists_isCompact_above fun _ => max T (ht ())
  refine ⟨K, hK, fun p hp => ?_⟩
  obtain ⟨γ, hγ, hK' | ⟨-, hi⟩⟩ := hcov p
  · exact absurd hK' (hp γ (hS ▸ hγ))
  obtain ⟨A, hA⟩ := complementGroup_le_orientationPreserving hγ
  set R := max T (ht ())
  have hR : 0 < R := hT0.trans_le (le_max_left _ _)
  set D : SL(2, ℂ) := dilationMatrix R hR with hD
  rw [map_one, inv_one] at hi
  refine ⟨A⁻¹ * D, ⟨D⁻¹ • A • p, ?_, ?_⟩, ?_⟩
  · have h1 := dilationMatrix_smul_t R hR (D⁻¹ • A • p)
    rw [← hD, smul_inv_smul] at h1
    have h2 : R < (A • p).t := by rw [← moebius_apply, hA]; exact hi
    show 1 < (D⁻¹ • A • p).t
    by_contra hle
    linarith [mul_le_of_le_one_right hR.le (not_lt.1 hle)]
  · show (A⁻¹ * D) • D⁻¹ • A • p = p
    rw [mul_smul, smul_inv_smul, inv_smul_smul]
  rintro _ ⟨x, hx, rfl⟩
  set q : UpperHalfSpace := (A⁻¹ * D) • x
  have hAq : A • q = D • x := by simp [q, mul_smul]
  have hlarge : T < (A • q).t := by
    rw [hAq, hD, dilationMatrix_smul_t]
    exact (le_max_left T (ht ())).trans_lt (lt_mul_of_one_lt_right hR hx)
  have hmoe : moebius (g (A • q)) = moebius (A * g q) := by
    rw [map_mul, hA]
    have h := heq ⟨γ, hγ⟩ q
    rw [stripHolonomy_zero] at h
    rw [← moebius_apply, hA]
    exact h
  have e : (A⁻¹ * D)⁻¹ * g q = D⁻¹ * (A * g q) := by group
  have hDv : (D⁻¹ : SL(2, ℂ)) 1 0 = 0 := by
    show adjugate (dilationMatrix R hR : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
    rw [adjugate_fin_two]
    simp [dilationMatrix]
  have h10 : (A * g q) 1 0 = 0 := by
    rcases eq_or_eq_neg_of_moebius_eq hmoe with h | h
    · exact h ▸ (htri _ hlarge).1
    · have := congrArg (fun B : SL(2, ℂ) => B 1 0) h
      simp [(htri _ hlarge).1] at this
      exact this
  rw [e]
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hDv, h10]
  simp

end WRT.FigureEightAsymptotics

end
