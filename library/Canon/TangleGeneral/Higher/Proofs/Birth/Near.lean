import Canon.CobordismGeneral.Generation.Proofs.Forms.BirthData
import Canon.Lemmas.TangleGeneral.AxisFamily

/-!
# The data on the axis near a birth

In coordinates of a smooth family the height is a smooth function with an axis, and the
differential of the times, the frame and the label vary continuously.  So the jets on the axis
vary continuously.

## Main results

* `TangleGeneral.Higher.continuousOn_axisJet`: the jets vary continuously.
-/

open Set Filter Canon.Bordism CobordismGeneral CobordismGeneral.Generation
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {n : ℕ} {p : Fin (n + 1)} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : (Fin (n + 1) → ℝ) × E → ℝ} {O : Set ((Fin (n + 1) → ℝ) × E)}
  {A : (Fin (n + 1) → ℝ) × E → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)}
  {M L : (Fin (n + 1) → ℝ) × E → Fin (n + 1) → Fin (n + 1) → ℝ}

/-- **The jets on the axis vary continuously** with the point, the parameter and the second
derivative along the axis, where the point of the axis lies in the set. -/
theorem continuousOn_axisJet (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) (hA : ContinuousOn A O)
    (hM : ContinuousOn M O) (hL : ContinuousOn L O) :
    ContinuousOn (fun z : ((Fin (n + 1) → ℝ) × E) × ℝ ↦
      axisJet (fun y ↦ F (y, z.1.2)) p (z.1.1 p) (A z.1) (M z.1) (L z.1) z.2)
      {z | z.1 ∈ O ∧ ((Pi.single p (z.1.1 p) : Fin (n + 1) → ℝ), z.1.2) ∈ O} := by
  set S := {z : ((Fin (n + 1) → ℝ) × E) × ℝ |
    z.1 ∈ O ∧ ((Pi.single p (z.1.1 p) : Fin (n + 1) → ℝ), z.1.2) ∈ O}
  have hS : MapsTo Prod.fst S O := fun z hz ↦ hz.1
  have hax : ContinuousOn (fun z : ((Fin (n + 1) → ℝ) × E) × ℝ ↦ (z.1.1 p, z.1.2)) S :=
    (((continuous_apply p).comp continuous_fst.fst).prodMk continuous_fst.snd).continuousOn
  have hder : ∀ i, ContinuousOn (fun z : ((Fin (n + 1) → ℝ) × E) × ℝ ↦
      iteratedDeriv i (axisRestriction (fun y ↦ F (y, z.1.2)) p) (z.1.1 p)) S := fun i ↦
    ((contDiffOn_iteratedDeriv_axisRestriction hO hF i).continuousOn.comp hax fun z hz ↦ hz.2 :)
  have hsmooth : IsSmoothAlongFibres F O := IsSmoothAlongFibres.of_contDiffOn_prod hO hF
  have haxis : ContinuousOn (fun z : ((Fin (n + 1) → ℝ) × E) × ℝ ↦
      ((Pi.single p (z.1.1 p) : Fin (n + 1) → ℝ), z.1.2)) S :=
    (((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).comp
      ((continuous_apply p).comp continuous_fst.fst)).prodMk continuous_fst.snd).continuousOn
  have hD₂ : ContinuousOn (fun z : ((Fin (n + 1) → ℝ) × E) × ℝ ↦
      fderiv ℝ (fderiv ℝ fun y ↦ F (y, z.1.2)) (Pi.single p (z.1.1 p))) S :=
    (((hsmooth.fibreDeriv hO).fibreDeriv hO).continuousOn.comp haxis fun z (hz : z ∈ S) ↦ hz.2 :)
  have hM' : ContinuousOn (fun z : ((Fin (n + 1) → ℝ) × E) × ℝ ↦ frameMap (M z.1)) S :=
    (continuous_finsetSum _ fun i _ ↦
      ((ContinuousLinearMap.smulRightL ℝ (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ)
        (ContinuousLinearMap.proj i : (Fin (n + 1) → ℝ) →L[ℝ] ℝ)).continuous.comp
          (continuous_apply i))).comp_continuousOn (hM.comp continuous_fst.continuousOn hS)
  have hπ : ContinuousOn (fun z : ((Fin (n + 1) → ℝ) × E) × ℝ ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) p).comp
        (frameMap (M z.1))) S :=
    continuousOn_const.clm_comp hM'
  have hsq : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {g : ((Fin (n + 1) → ℝ) × E) × ℝ → V}, ContinuousOn g S →
      ContinuousOn (fun z ↦ ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (n + 1) ↦ ℝ) p).comp (frameMap (M z.1))).smulRight (g z)) S :=
    fun hg ↦ ((ContinuousLinearMap.smulRightL ℝ (Fin (n + 1) → ℝ) _).continuous.comp_continuousOn
      hπ).clm_apply hg
  have hdd : ContinuousOn (fun z : ((Fin (n + 1) → ℝ) × E) × ℝ ↦
      deriv (deriv (axisRestriction (fun y ↦ F (y, z.1.2)) p)) (z.1.1 p)) S :=
    (hder 2).congr fun z _ ↦ by simp [iteratedDeriv_succ]
  refine ContinuousOn.prodMk (ContinuousOn.add ?_ ((continuous_snd.continuousOn.sub hdd).smul
    (hsq hπ))) (((hder 3).smul (hsq (hsq hπ))).prodMk
      (((hA.comp continuous_fst.continuousOn hS).clm_comp hM').prodMk
        (hL.comp continuous_fst.continuousOn hS)))
  exact ((((ContinuousLinearMap.compL ℝ (Fin (n + 1) → ℝ) ((Fin (n + 1) → ℝ) →L[ℝ] ℝ)
    ((Fin (n + 1) → ℝ) →L[ℝ] ℝ)).continuous.comp_continuousOn
      (((ContinuousLinearMap.compL ℝ (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ) ℝ).flip.continuous
        |>.comp_continuousOn hM'))).clm_apply (hD₂.clm_comp hM')).congr
    fun z _ ↦ ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦ by simp)

end TangleGeneral.Higher
