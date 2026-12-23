import Canon.Other.Proofs.Lemmas.Skein.SpinSign.ModelCut
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.RootLift
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The cut-out function of the model circle

The constant `1` cuts out the empty model. A function that is `x² + y² + z² - 1/4 + iz` on a
ball containing the model circle, and `1` near the faces of the cube, cuts out the circle; its
derivative along the vertical framing is `i`.
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Canon.Skein

/-- Functions that cut out the empty model and the model circle and agree near the faces of the
cube, with roots along the vertical framing that do not jump. -/
theorem exists_modelCut_unknot :
    ∃ (f g : EuclideanSpace ℝ (Fin 3) → ℂ) (q r : EuclideanSpace ℝ (Fin 3) → Circle),
      IsModelCut ∅ f q ∅ ∧ IsModelCut unknotModel g r ∅ ∧ EqOn f g (modelBox \ innerCube) := by
  let S : EuclideanSpace ℝ (Fin 3) → ℝ := fun p => p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2
  let χ : EuclideanSpace ℝ (Fin 3) → ℝ := fun p =>
    Real.smoothTransition ((4 / 5 - S p) / (3 / 10))
  let z : EuclideanSpace ℝ (Fin 3) → ℂ := fun p => ↑(S p - 1 / 4) + Complex.I * ↑(p 2)
  let g : EuclideanSpace ℝ (Fin 3) → ℂ := fun p => 1 + (χ p : ℂ) * (z p - 1)
  have hp : ∀ i, ContDiff ℝ 1 fun p : EuclideanSpace ℝ (Fin 3) => p i :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hS : ContDiff ℝ 1 S := (((hp 0).pow 2).add ((hp 1).pow 2)).add ((hp 2).pow 2)
  have hχ : ContDiff ℝ 1 χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub hS).div_const _)
  have hz : ContDiff ℝ 1 z := (Complex.ofRealCLM.contDiff.comp (hS.sub contDiff_const)).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hp 2)))
  have hg : ContDiff ℝ 1 g := contDiff_const.add
    ((Complex.ofRealCLM.contDiff.comp hχ).mul (hz.sub contDiff_const))
  have hone : ∀ p, S p ≤ 1 / 2 → χ p = 1 := fun p h =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hsphere : ∀ p ∈ unknotModel, S p = 1 / 4 := fun p h => by
    simp only [S, h.1, h.2]; norm_num
  have hderiv : ∀ p ∈ unknotModel, ∀ v : EuclideanSpace ℝ (Fin 3), fderiv ℝ g p v =
      ↑(2 * (p 0 * v 0 + p 1 * v 1)) + Complex.I * ↑(v 2) := by
    intro p h v
    have hev : g =ᶠ[𝓝 p] z := by
      filter_upwards [hS.continuous.continuousAt.eventually
        (isOpen_Iio.mem_nhds (show S p < 1 / 2 by rw [hsphere p h]; norm_num))] with y hy
      simp [g, hone y (mem_Iio.1 hy).le]
    have hd : ∀ i, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q i)
        (EuclideanSpace.proj (𝕜 := ℝ) i) p := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have hzd : HasFDerivAt z _ p :=
      (Complex.ofRealCLM.hasFDerivAt.comp p
        (((((hd 0).pow 2).add ((hd 1).pow 2)).add ((hd 2).pow 2)).sub_const (1 / 4))).add
      ((Complex.ofRealCLM.hasFDerivAt.comp p (hd 2)).const_mul Complex.I)
    rw [hev.fderiv_eq, hzd.fderiv]
    simp [h.2]
    ring
  refine ⟨fun _ => 1, g, fun _ => 1, fun _ => halfTurn Complex.I,
    ⟨contDiff_const, fun p _ => by simp, fun p _ h => h.elim, by simp, fun p _ h => h.elim,
      fun p _ h => h.elim, by simp⟩,
    ⟨hg, fun p _ => ⟨fun h => ?_, fun h => ?_⟩, fun p _ h w => ?_, by simp, fun p _ h => ?_,
      fun p _ _ _ => continuousWithinAt_const, by simp⟩, fun p ⟨_, hp⟩ => ?_⟩
  · obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h
    simp [g, z] at h1 h2
    rcases h2 with h2 | h2
    · simp [h2] at h1
    · have hS' : S p ≤ 1 / 2 := by
        by_contra! hlt
        have h3 : 0 ≤ χ p := Real.smoothTransition.nonneg _
        have h4 : χ p ≤ 1 := Real.smoothTransition.le_one _
        nlinarith
      rw [hone p hS'] at h1
      simp only [S, h2] at h1
      exact ⟨by linarith, h2⟩
  · simp [g, z, hone p (by rw [hsphere p h]; norm_num), hsphere p h, h.2]
  · refine ⟨!₂[2 * w.re * p 0, 2 * w.re * p 1, w.im], ?_⟩
    rw [hderiv p h]
    refine Complex.ext ?_ ?_
    · simp
      linear_combination (4 * w.re) * h.1
    · simp
  · rw [halfTurn_sq, hderiv p h]
    simp [vertical]
  · obtain ⟨i, hi⟩ := not_forall.1 hp
    rw [not_le] at hi
    have h1 : (24 / 25 : ℝ) ^ 2 < p i ^ 2 := by
      rw [← sq_abs (p i)]; exact pow_lt_pow_left₀ hi (by norm_num) two_ne_zero
    have h2 : 4 / 5 ≤ S p := by
      fin_cases i <;> simp [S] at h1 ⊢ <;>
        nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
    have h3 : χ p = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
    simp [g, h3]

end Canon.Skein
