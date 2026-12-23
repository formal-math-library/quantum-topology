/-
The distance from the centre in the shell of the S-move.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Flow
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Press

/-!
# The rays of the shell

In every direction the distance from the centre grows strictly with the height of the shell, from
`1/8` at the bottom to the boundary of the cylinder at the top, and stays below the boundary in
between.  The boundary is met in a face exactly by the directions with `|d₃| ≥ √3/2`.

## Main results

* `BordismPresentation.ModularFunctor.strictMonoOn_shellRadius`.
* `BordismPresentation.ModularFunctor.shellRadius_zero`, `shellRadius_one`.
* `BordismPresentation.ModularFunctor.dirGauge_eq_faceDist`.
-/

open Set Function RibbonGraphB
open scoped Topology

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The factor which carries a direction to the boundary, inverted. -/
def dirGauge (d : ℝ × ℝ × ℝ) : ℝ :=
  max (axisDist d) (faceDist d)

theorem exitFactor_eq (d : ℝ × ℝ × ℝ) : exitFactor d = (dirGauge d)⁻¹ :=
  rfl

theorem continuous_dirGauge : Continuous dirGauge :=
  continuous_axisDist.max continuous_faceDist

theorem sq_axisDist (d : ℝ × ℝ × ℝ) : axisDist d ^ 2 = d.1 ^ 2 + d.2.1 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem sq_faceDist (d : ℝ × ℝ × ℝ) : faceDist d ^ 2 = d.2.2 ^ 2 / 3 := by
  rw [faceDist, div_pow, sq_abs, Real.sq_sqrt (by norm_num)]

section Unit

variable {d : ℝ × ℝ × ℝ}

theorem dirGauge_mem (hd : d ∈ unitDirs) : 1 / 2 ≤ dirGauge d ∧ dirGauge d ≤ 1 := by
  have h : d.1 ^ 2 + d.2.1 ^ 2 + d.2.2 ^ 2 = 1 := hd
  have h1 := sq_axisDist d
  have h2 := sq_faceDist d
  have ha : axisDist d ^ 2 ≤ dirGauge d ^ 2 :=
    pow_le_pow_left₀ (axisDist_nonneg d) (le_max_left _ _) 2
  have hb : faceDist d ^ 2 ≤ dirGauge d ^ 2 :=
    pow_le_pow_left₀ (faceDist_nonneg d) (le_max_right _ _) 2
  have hg : 0 ≤ dirGauge d := le_max_of_le_left (axisDist_nonneg d)
  refine ⟨by nlinarith, max_le ?_ ?_⟩ <;>
    nlinarith [axisDist_nonneg d, faceDist_nonneg d, sq_nonneg d.1, sq_nonneg d.2.1,
      sq_nonneg d.2.2]

theorem dirGauge_pos (hd : d ∈ unitDirs) : 0 < dirGauge d :=
  lt_of_lt_of_le (by norm_num) (dirGauge_mem hd).1

/-- The directions to the faces. -/
theorem dirGauge_eq_faceDist (hd : d ∈ unitDirs) (h : √3 / 2 ≤ |d.2.2|) :
    dirGauge d = faceDist d := by
  have he : d.1 ^ 2 + d.2.1 ^ 2 + d.2.2 ^ 2 = 1 := hd
  refine max_eq_right ((sq_le_sq₀ (axisDist_nonneg d) (faceDist_nonneg d)).1 ?_)
  rw [sq_axisDist, sq_faceDist]
  have := pow_le_pow_left₀ (by positivity) h 2
  rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num)] at this
  linarith

theorem faceShare_mem (d : ℝ × ℝ × ℝ) : 0 ≤ faceShare d ∧ faceShare d ≤ 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  have e : |d.2.2| * exitFactor d / √3 = faceDist d / dirGauge d := by
    rw [exitFactor_eq, faceDist]
    ring
  have h : faceDist d / dirGauge d ≤ 1 :=
    div_le_one_of_le₀ (le_max_right _ _) (le_max_of_le_left (axisDist_nonneg d))
  linarith [e]

theorem faceProfile_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 / 4 ≤ faceProfile t ∧ faceProfile t ≤ 1 := by
  have hw := one_le_bandWidth
  have h3 : √3 ≤ 7 / 4 := Real.sqrt_le_iff.2 (by norm_num)
  have h3' : (0 : ℝ) < √3 := by positivity
  rw [faceProfile, le_div_iff₀ h3', div_le_one h3']
  constructor
  · refine le_trans ?_ (Real.self_le_sinh_iff.2 (by nlinarith [ht.1, ht.2]))
    nlinarith [ht.1, ht.2]
  · calc Real.sinh (bandWidth / 2 * (1 - (1 - t) / 64))
        ≤ Real.sinh (bandWidth / 2) := Real.sinh_le_sinh.2 (by nlinarith [ht.2])
      _ = √3 := by
        rw [show bandWidth / 2 = bandWidth * bandHeight √3 by rw [bandHeight_sqrt_three]; ring,
          bandHeight, mul_div_cancel₀ _ bandWidth_pos.ne', Real.sinh_arsinh]

theorem sideProfile_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 / 4 ≤ sideProfile t ∧ sideProfile t ≤ 1 :=
  ⟨le_trans (by linarith [ht.1]) (Real.add_one_le_exp _),
    Real.exp_le_one_iff.2 (by linarith [ht.2])⟩

/-- The fraction of the way to the boundary once the rays have been rescaled. -/
def boundaryProfile (t : ℝ) (d : ℝ × ℝ × ℝ) : ℝ :=
  faceShare d * faceProfile t + (1 - faceShare d) * sideProfile t

theorem shellRadius_eq (t : ℝ) (d : ℝ × ℝ × ℝ) :
    shellRadius t d = (1 - smoothStep (1 / 8) (3 / 16) t) * ((1 + t) / 8) +
      smoothStep (1 / 8) (3 / 16) t * (boundaryProfile t d * (dirGauge d)⁻¹) :=
  rfl

theorem boundaryProfile_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (d : ℝ × ℝ × ℝ) :
    1 / 4 ≤ boundaryProfile t d ∧ boundaryProfile t d ≤ 1 := by
  obtain ⟨a, b⟩ := faceShare_mem d
  obtain ⟨c, e⟩ := faceProfile_mem ht
  obtain ⟨f, g⟩ := sideProfile_mem ht
  unfold boundaryProfile
  constructor <;> nlinarith

theorem boundaryProfile_lt {t t' : ℝ} (h : t < t') (d : ℝ × ℝ × ℝ) :
    boundaryProfile t d < boundaryProfile t' d := by
  obtain ⟨a, b⟩ := faceShare_mem d
  have h1 : faceProfile t < faceProfile t' :=
    div_lt_div_of_pos_right (Real.sinh_lt_sinh.2 (by nlinarith [bandWidth_pos])) (by positivity)
  have h2 : sideProfile t < sideProfile t' := Real.exp_lt_exp.2 (by linarith)
  unfold boundaryProfile
  rcases a.eq_or_lt with e | e
  · rw [← e]
    linarith
  · nlinarith [mul_lt_mul_of_pos_left h1 e, mul_le_mul_of_nonneg_left h2.le (sub_nonneg.2 b)]

theorem one_le_inv_dirGauge (hd : d ∈ unitDirs) : 1 ≤ (dirGauge d)⁻¹ :=
  (one_le_inv₀ (dirGauge_pos hd)).2 (dirGauge_mem hd).2

theorem one_quarter_le_target (hd : d ∈ unitDirs) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 / 4 ≤ boundaryProfile t d * (dirGauge d)⁻¹ :=
  le_trans (boundaryProfile_mem ht d).1
    (le_mul_of_one_le_right (by linarith [(boundaryProfile_mem ht d).1]) (one_le_inv_dirGauge hd))

theorem shellRadius_mem (hd : d ∈ unitDirs) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 / 8 ≤ shellRadius t d ∧ shellRadius t d * dirGauge d ≤ 1 := by
  set c := smoothStep (1 / 8) (3 / 16) t
  have c0 : 0 ≤ c := smoothStep_nonneg _ _ _
  have c1 : c ≤ 1 := smoothStep_le_one _ _ _
  have h1 := one_quarter_le_target hd ht
  obtain ⟨g0, g1⟩ := dirGauge_mem hd
  rw [shellRadius_eq]
  constructor
  · nlinarith [ht.1]
  · rw [add_mul, mul_assoc, mul_assoc, mul_assoc, inv_mul_cancel₀ (dirGauge_pos hd).ne', mul_one]
    nlinarith [(boundaryProfile_mem ht d).2,
      mul_le_one₀ (show (1 + t) / 8 ≤ 1 by linarith [ht.2]) (by linarith) g1]

/-- **The distance grows strictly with the height.** -/
theorem strictMonoOn_shellRadius (hd : d ∈ unitDirs) :
    StrictMonoOn (fun t => shellRadius t d) (Icc 0 1) := by
  intro t ht t' ht' h
  have hc : smoothStep (1 / 8) (3 / 16) t ≤ smoothStep (1 / 8) (3 / 16) t' :=
    monotone_smoothStep (by norm_num) h.le
  have c0 := smoothStep_nonneg (1 / 8) (3 / 16) t'
  have c1 := smoothStep_le_one (1 / 8) (3 / 16) t'
  have h1 := one_quarter_le_target hd ht
  have h2 := mul_lt_mul_of_pos_right (boundaryProfile_lt h d) (inv_pos.2 (dirGauge_pos hd))
  simp only [shellRadius_eq]
  have h3 : 0 ≤ (smoothStep (1 / 8) (3 / 16) t' - smoothStep (1 / 8) (3 / 16) t) *
      (boundaryProfile t d * (dirGauge d)⁻¹ - (1 + t) / 8) :=
    mul_nonneg (sub_nonneg.2 hc) (by linarith [ht.2])
  rcases c0.eq_or_lt with e | e
  · rw [← e] at h3 hc ⊢
    nlinarith
  · nlinarith [mul_lt_mul_of_pos_left h2 e]

theorem shellRadius_zero (d : ℝ × ℝ × ℝ) : shellRadius 0 d = 1 / 8 := by
  rw [shellRadius, smoothStep_of_le (by norm_num : (1 / 8 : ℝ) < 3 / 16)
    (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  simp

theorem shellRadius_one (d : ℝ × ℝ × ℝ) : shellRadius 1 d = (dirGauge d)⁻¹ := by
  have h : Real.sinh (bandWidth / 2) = √3 := by
    rw [show bandWidth / 2 = bandWidth * bandHeight √3 by rw [bandHeight_sqrt_three]; ring,
      bandHeight, mul_div_cancel₀ _ bandWidth_pos.ne', Real.sinh_arsinh]
  rw [shellRadius, smoothStep_of_ge (by norm_num : (1 / 8 : ℝ) < 3 / 16)
    (by norm_num : (3 / 16 : ℝ) ≤ 1)]
  simp [faceProfile, sideProfile, h, exitFactor_eq]

theorem continuousOn_shellRadius :
    ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => shellRadius p.1 p.2) (univ ×ˢ unitDirs) := by
  have hs := (contDiff_smoothStep (1 / 8) (3 / 16)).continuous
  have hg : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => exitFactor p.2) (univ ×ˢ unitDirs) :=
    (continuous_dirGauge.comp continuous_snd).continuousOn.inv₀
      fun p hp => (dirGauge_pos hp.2).ne'
  have hshare : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => faceShare p.2) (univ ×ˢ unitDirs) := by
    have h := (((continuous_snd.snd.snd.abs).continuousOn.mul hg).div_const (√3)).const_smul
      (2 : ℝ)
    exact continuousOn_const.sup (h.sub continuousOn_const)
  unfold shellRadius faceProfile sideProfile
  have hf : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      Real.sinh (bandWidth / 2 * (1 - (1 - p.1) / 64)) / √3 := by fun_prop
  have hp : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Real.exp (-((1 - p.1) / 64)) := by fun_prop
  exact (ContinuousOn.mul (by fun_prop) (by fun_prop)).add
    ((hs.comp continuous_fst).continuousOn.mul
    (((hshare.mul hf.continuousOn).add ((continuousOn_const.sub hshare).mul hp.continuousOn)).mul
      hg))

end Unit

end BordismPresentation.ModularFunctor

end
