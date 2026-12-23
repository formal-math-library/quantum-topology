/-
The shell about the ball in the solid torus of the S-move.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.Disc
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Halves
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Ray

/-!
# The shell of the S-move

The shell runs from the sphere of radius `1/8` to the boundary of the cylinder and is a bijection
onto what lies between.  At the top the sphere without the discs of the two glued circles goes to
the side in the moved coordinates of the band and the two discs go to the faces, reflected into
one another, so in the 3-sphere the shell identifies exactly the glued points.

## Main results

* `BordismPresentation.ModularFunctor.continuousOn_hopfShell`, `injOn_hopfShell`,
  `image_hopfShell`, `hopfShell_zero`.
* `BordismPresentation.ModularFunctor.hopfShell_one_band`, `hopfShell_reflect`.
* `BordismPresentation.ModularFunctor.solidPoint_hopfShell_eq_iff`.
-/

open Set Function RibbonGraphB
open scoped Topology ComplexConjugate

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The open ball about the centre at which the shell begins. -/
def shellBall : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < (1 / 8) ^ 2}

theorem smoothStep_shell_mem (t : ℝ) : smoothStep (1 / 32) (1 / 16) t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩

theorem hopfShell_eq (Θ : ℝ → ℂ → ℂ) (x : OnePoint ℂ) (t : ℝ) : hopfShell Θ x t =
    pressMap (shellRadius t (hopfDir Θ (smoothStep (1 / 32) (1 / 16) t) x) •
      hopfDir Θ (smoothStep (1 / 32) (1 / 16) t) x) :=
  rfl

theorem sqSum_smul (r : ℝ) {d : ℝ × ℝ × ℝ} (hd : d ∈ unitDirs) :
    (r • d).1 ^ 2 + (r • d).2.1 ^ 2 + (r • d).2.2 ^ 2 = r ^ 2 := by
  have h : d.1 ^ 2 + d.2.1 ^ 2 + d.2.2 ^ 2 = 1 := hd
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination r ^ 2 * h

theorem dirGauge_smul {r : ℝ} (hr : 0 ≤ r) (d : ℝ × ℝ × ℝ) :
    dirGauge (r • d) = r * dirGauge d := by
  rw [dirGauge, dirGauge, mul_max_of_nonneg _ _ hr]
  congr 1
  · rw [axisDist, axisDist, Prod.smul_fst, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, smul_eq_mul,
      show (r * d.1) ^ 2 + (r * d.2.1) ^ 2 = r ^ 2 * (d.1 ^ 2 + d.2.1 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  · simp [faceDist, abs_mul, abs_of_nonneg hr, mul_div_assoc]

theorem mem_solidCylinder_iff_dirGauge {p : ℝ × ℝ × ℝ} :
    p ∈ solidCylinder ↔ dirGauge p ≤ 1 :=
  mem_solidCylinder_iff.trans max_le_iff.symm

theorem smul_mem_solidCylinder {d : ℝ × ℝ × ℝ} (hd : d ∈ unitDirs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : shellRadius t d • d ∈ solidCylinder := by
  rw [mem_solidCylinder_iff_dirGauge, dirGauge_smul (by linarith [(shellRadius_mem hd ht).1])]
  exact (shellRadius_mem hd ht).2

/-- The rays fill the cylinder outside the ball. -/
theorem image_ray :
    (fun p : ℝ × ℝ × ℝ × ℝ => shellRadius p.1 p.2 • p.2) '' (Icc 0 1 ×ˢ unitDirs) =
      solidCylinder \ shellBall := by
  refine subset_antisymm ?_ fun p hp => ?_
  · rintro _ ⟨⟨t, d⟩, ⟨ht, hd⟩, rfl⟩
    refine ⟨smul_mem_solidCylinder hd ht, fun h => ?_⟩
    rw [shellBall, mem_ofPred_eq, sqSum_smul _ hd] at h
    nlinarith [(shellRadius_mem hd ht).1]
  obtain ⟨hp1, hp2⟩ := hp
  rw [shellBall, mem_ofPred_eq, not_lt] at hp2
  set r := √(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)
  have hr8 : 1 / 8 ≤ r := Real.le_sqrt_of_sq_le hp2
  have hr : 0 < r := by linarith
  set d : ℝ × ℝ × ℝ := r⁻¹ • p with hd'
  have hd : d ∈ unitDirs := by
    show d.1 ^ 2 + d.2.1 ^ 2 + d.2.2 ^ 2 = 1
    simp only [hd', Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, ← mul_add]
    rw [← Real.sq_sqrt (by positivity : 0 ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2), inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')
  have hp : p = r • d := by rw [hd', smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rw [mem_solidCylinder_iff_dirGauge, hp, dirGauge_smul hr.le, ← le_div_iff₀ (dirGauge_pos hd),
    one_div] at hp1
  obtain ⟨t, ht, htr⟩ := intermediate_value_Icc zero_le_one
    (continuousOn_shellRadius.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ _ => ⟨mem_univ _, hd⟩)
    (show r ∈ Icc (shellRadius 0 d) (shellRadius 1 d) by
      rw [shellRadius_zero, shellRadius_one]
      exact ⟨hr8, hp1⟩)
  refine ⟨(t, d), ⟨ht, hd⟩, ?_⟩
  show shellRadius t d • d = p
  rw [show shellRadius t d = r from htr, hp]

theorem injOn_ray :
    InjOn (fun p : ℝ × ℝ × ℝ × ℝ => shellRadius p.1 p.2 • p.2) (Icc 0 1 ×ˢ unitDirs) := by
  rintro ⟨t, d⟩ ⟨ht, hd⟩ ⟨t', d'⟩ ⟨ht', hd'⟩ h
  simp only at h ht hd ht' hd'
  have hr : 0 < shellRadius t d := by linarith [(shellRadius_mem hd ht).1]
  have hr' : 0 < shellRadius t' d' := by linarith [(shellRadius_mem hd' ht').1]
  have hs := congrArg (fun p : ℝ × ℝ × ℝ => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) h
  simp only [sqSum_smul _ hd, sqSum_smul _ hd'] at hs
  have e := (pow_left_inj₀ hr.le hr'.le two_ne_zero).1 hs
  rw [← e] at h
  obtain rfl : d = d' := smul_right_injective _ hr.ne' h
  rw [(strictMonoOn_shellRadius hd).injOn ht ht' e]

theorem pressMap_of_mem_shellBall {p : ℝ × ℝ × ℝ} (h : p ∈ shellBall) :
    p ∈ solidCylinder ∧ pressMap p = p := by
  rw [shellBall, mem_ofPred_eq] at h
  have ha : axisDist p ≤ 1 / 8 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [sq_nonneg p.2.2]⟩
  have hb : faceDist p ≤ 1 / 8 := by
    refine (sq_le_sq₀ (faceDist_nonneg p) (by norm_num)).1 ?_
    rw [sq_faceDist]
    nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
  exact ⟨mem_solidCylinder_iff.2 ⟨by linarith, by linarith⟩,
    pressMap_of_inner (by linarith) (by linarith)⟩

theorem image_pressMap_diff :
    pressMap '' (solidCylinder \ shellBall) = solidCylinder \ shellBall := by
  rw [bijOn_pressMap.injOn.image_sdiff_subset fun p hp => (pressMap_of_mem_shellBall hp).1,
    bijOn_pressMap.image_eq, image_congr fun p hp => (pressMap_of_mem_shellBall hp).2, image_id']

variable {Θ : ℝ → ℂ → ℂ} (hΘ : Manifold.IsSupportedFamily holeSquare Θ)
include hΘ

/-- **The shell is continuous.** -/
theorem continuousOn_hopfShell :
    ContinuousOn (fun p : OnePoint ℂ × ℝ => hopfShell Θ p.1 p.2) (univ ×ˢ Icc 0 1) := by
  have hd : Continuous fun p : OnePoint ℂ × ℝ =>
      hopfDir Θ (smoothStep (1 / 32) (1 / 16) p.2) p.1 :=
    (continuous_hopfDir hΘ).comp
      (((contDiff_smoothStep _ _).continuous.comp continuous_snd).prodMk continuous_fst)
  have hR : ContinuousOn (fun p : OnePoint ℂ × ℝ =>
      shellRadius p.2 (hopfDir Θ (smoothStep (1 / 32) (1 / 16) p.2) p.1)) (univ ×ˢ Icc 0 1) :=
    continuousOn_shellRadius.comp (f := fun p : OnePoint ℂ × ℝ =>
      (p.2, hopfDir Θ (smoothStep (1 / 32) (1 / 16) p.2) p.1))
      (continuous_snd.prodMk hd).continuousOn fun p _ => ⟨mem_univ _, hopfDir_mem _ _⟩
  simp only [hopfShell_eq]
  exact continuous_pressMap.comp_continuousOn (hR.smul hd.continuousOn)

/-- **The shell is injective.** -/
theorem injOn_hopfShell :
    InjOn (fun p : OnePoint ℂ × ℝ => hopfShell Θ p.1 p.2) (univ ×ˢ Icc 0 1) := by
  rintro ⟨x, t⟩ ⟨-, ht⟩ ⟨x', t'⟩ ⟨-, ht'⟩ h
  simp only [hopfShell_eq] at h
  have hd := hopfDir_mem (Θ := Θ) (smoothStep (1 / 32) (1 / 16) t) x
  have hd' := hopfDir_mem (Θ := Θ) (smoothStep (1 / 32) (1 / 16) t') x'
  have e := injOn_ray (mk_mem_prod ht hd) (mk_mem_prod ht' hd')
    (bijOn_pressMap.injOn (smul_mem_solidCylinder hd ht) (smul_mem_solidCylinder hd' ht') h)
  obtain ⟨rfl, e2⟩ := Prod.mk.inj e
  rw [(bijOn_hopfDir hΘ (smoothStep_shell_mem t)).injOn (mem_univ x) (mem_univ x') e2]

/-- **The shell fills the cylinder outside the ball.** -/
theorem image_hopfShell :
    (fun p : OnePoint ℂ × ℝ => hopfShell Θ p.1 p.2) '' (univ ×ˢ Icc 0 1) =
      solidCylinder \ shellBall := by
  rw [← image_pressMap_diff, ← image_ray, image_image]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨(t, hopfDir Θ (smoothStep (1 / 32) (1 / 16) t) x), ⟨ht, hopfDir_mem _ _⟩, rfl⟩
  · rintro _ ⟨⟨t, d⟩, ⟨ht, hd⟩, rfl⟩
    obtain ⟨x, -, rfl⟩ := (bijOn_hopfDir hΘ (smoothStep_shell_mem t)).surjOn hd
    exact ⟨(x, t), ⟨mem_univ _, ht⟩, rfl⟩

theorem hopfShell_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : OnePoint ℂ) :
    hopfShell Θ x t ∈ solidCylinder :=
  ((image_hopfShell hΘ).subset (mem_image_of_mem _ (mk_mem_prod (mem_univ x) ht))).1

/-- At the bottom the shell is the sphere of radius `1/8`. -/
theorem hopfShell_zero (x : OnePoint ℂ) :
    hopfShell Θ x 0 = (1 / 8 : ℝ) • x.elim (1, 0, 0) holeDir := by
  rw [hopfShell_eq, smoothStep_of_le (by norm_num : (1 / 32 : ℝ) < 1 / 16) (by norm_num),
    hopfDir_zero hΘ, shellRadius_zero]
  have hd : x.elim (1, 0, 0) holeDir ∈ unitDirs := bijOn_elim_holeDir.mapsTo (mem_univ x)
  have hg := dirGauge_smul (by norm_num : (0 : ℝ) ≤ 1 / 8) (x.elim (1, 0, 0) holeDir)
  have h1 := (dirGauge_mem hd).2
  exact pressMap_of_inner ((le_max_left _ _).trans (hg.trans_le (by linarith)))
    ((le_max_right _ _).trans (hg.trans_le (by linarith)))

omit hΘ in
/-- At the top the shell is the boundary in the direction of the point. -/
theorem hopfShell_one (x : OnePoint ℂ) :
    hopfShell Θ x 1 = (dirGauge (hopfDir Θ 1 x))⁻¹ • hopfDir Θ 1 x := by
  rw [hopfShell_eq, smoothStep_of_ge (by norm_num : (1 / 32 : ℝ) < 1 / 16) (by norm_num),
    shellRadius_one]
  have hd := hopfDir_mem (Θ := Θ) 1 x
  have hg : dirGauge ((dirGauge (hopfDir Θ 1 x))⁻¹ • hopfDir Θ 1 x) = 1 := by
    rw [dirGauge_smul (inv_nonneg.2 (dirGauge_pos hd).le), inv_mul_cancel₀ (dirGauge_pos hd).ne']
  refine pressMap_of_boundary (mem_solidCylinder_iff_dirGauge.2 hg.le) ?_
  exact (max_choice _ _).imp (fun e => e.symm.trans hg) fun e => e.symm.trans hg

omit hΘ

/-- Where a point is lifted to the side. -/
theorem inv_dirGauge_smul_bandDir {y : ℂ} (hy : |y.re| ≤ 1 / 2) :
    (dirGauge (bandDir y))⁻¹ • bandDir y = sidePoint 1 y := by
  have hc := Real.cosh_pos (bandWidth * y.re)
  have hb : bandDir y = (Real.cosh (bandWidth * y.re))⁻¹ • sidePoint 1 y := by
    simp [bandDir, sidePoint]
  have hg : dirGauge (sidePoint 1 y) = 1 := by
    refine (max_eq_left ?_).trans ?_
    · rw [axisDist, sidePoint_fst_sq_add, one_pow, Real.sqrt_one, faceDist,
        div_le_one (by positivity), ← sinh_half_bandWidth, sidePoint, Real.abs_sinh, abs_mul,
        abs_of_pos bandWidth_pos]
      exact Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left hy bandWidth_pos.le)
    · rw [axisDist, sidePoint_fst_sq_add, one_pow, Real.sqrt_one]
  rw [hb, dirGauge_smul (inv_pos.2 hc).le, hg, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hc.ne',
    one_smul]

include hΘ

theorem abs_re_le_of_isSupported (t : ℝ) {y : ℂ} (hy : |y.re| ≤ 1 / 2) :
    |(Θ t y).re| ≤ 1 / 2 := by
  by_cases h : y ∈ holeSquare
  · have := hΘ.mapsTo t h
    simp only [holeSquare, mem_ofPred_eq] at this
    exact this.1.le
  · rwa [hΘ.eq_of_notMem t h]

/-- The directions to the faces are not moved. -/
theorem flowDir_of_face {d : ℝ × ℝ × ℝ} (hd : d ∈ unitDirs) (hf : √3 / 2 ≤ |d.2.2|) (t : ℝ) :
    flowDir Θ t d = d := by
  by_cases h : 0 < d.1
  · rw [flowDir, if_pos h, hΘ.eq_of_notMem t, bandDir_dirCoord hd h]
    intro hy
    simp only [holeSquare, mem_ofPred_eq] at hy
    have hr : 0 < axisDist d := Real.sqrt_pos.2 (by positivity)
    have hle : √3 ≤ |d.2.2 / axisDist d| := by
      rw [abs_div, abs_of_pos hr, le_div_iff₀ hr]
      have e := dirGauge_eq_faceDist hd hf
      have : axisDist d ≤ faceDist d := e ▸ le_max_left _ _
      rw [faceDist, le_div_iff₀ (by positivity)] at this
      linarith
    have h2 : 1 / 2 ≤ |bandHeight (d.2.2 / axisDist d)| := by
      rcases le_abs.1 hle with h3 | h3
      · exact le_abs.2 (Or.inl (bandHeight_sqrt_three ▸ strictMono_bandHeight.monotone h3))
      · refine le_abs.2 (Or.inr ?_)
        rw [← bandHeight_neg, ← bandHeight_sqrt_three]
        exact strictMono_bandHeight.monotone h3
    exact absurd hy.1 (not_lt.2 h2)
  · rw [flowDir, if_neg h]

omit hΘ

theorem bandPole_sub_four : bandPole - 4 = -(bandZero - 2) := by
  rw [bandPole, bandZero]
  ring

theorem norm_six_sub_conj (z : ℂ) : ‖6 - conj z - 4‖ = ‖z - 2‖ ∧ ‖6 - conj z - 2‖ = ‖z - 4‖ := by
  constructor
  · rw [← Complex.norm_conj, ← norm_neg]
    congr 1
    simp only [map_sub, map_ofNat, Complex.conj_conj]
    ring
  · rw [← Complex.norm_conj, ← norm_neg]
    congr 1
    simp only [map_sub, map_ofNat, Complex.conj_conj]
    ring

/-- The push commutes with the reflection in the line between the two discs. -/
theorem pullHole_reflect (t : ℝ) (z : ℂ) : pullHole t (6 - conj z) = 6 - conj (pullHole t z) := by
  obtain ⟨h1, h2⟩ := norm_six_sub_conj z
  simp only [pullHole, h1, h2, bandPole_sub_four, map_add, Complex.conj_ofReal]
  push_cast
  ring

/-- The directions of reflected points differ in the sign of the height. -/
theorem holeDir_reflect (z : ℂ) :
    holeDir (6 - conj z) = ((holeDir z).1, (holeDir z).2.1, -(holeDir z).2.2) := by
  rw [holeDir_apply, holeDir_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat, Complex.conj_re,
    Complex.conj_im, Prod.smul_mk, smul_eq_mul, bandZero, bandPole]
  ring_nf

/-- The disc about `2` is the set of the directions to the lower face. -/
theorem holeDir_le_iff (z : ℂ) : (holeDir z).2.2 ≤ -(√3 / 2) ↔ ‖z - 2‖ ≤ 1 / 2 := by
  obtain ⟨h1, -⟩ := normSq_limit_sub z
  have hN := normSq_add_normSq_pos z
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h3' : √3 < 2 := by
    rw [Real.sqrt_lt' two_pos]
    norm_num
  have hk1 : 0 < 1 - bandRadius ^ 2 := by nlinarith [bandRadius_pos, bandRadius_lt_one]
  simp only [holeDir, Prod.smul_snd, smul_eq_mul, inv_mul_eq_div, div_le_iff₀ hN]
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm]
  simp only [bandZero, bandPole] at hN ⊢
  set A := Complex.normSq (z - ((3 - limitOffset : ℝ) : ℂ))
  set B := Complex.normSq (z - ((3 + limitOffset : ℝ) : ℂ))
  have hk : bandRadius ^ 2 * (2 + √3) = 2 - √3 := by
    rw [bandRadius]
    linear_combination (-2 + √3) * h3
  constructor
  · intro h
    have hkB : bandRadius ^ 2 * (2 + √3) * B = (2 - √3) * B := by rw [hk]
    have : (2 + √3) * (A - bandRadius ^ 2 * B) ≤ 0 := by linarith
    nlinarith [Real.sqrt_nonneg 3]
  · intro h
    have h4 : A - bandRadius ^ 2 * B ≤ 0 := by
      rw [h1]
      exact mul_nonpos_of_nonneg_of_nonpos hk1.le (by linarith)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 2 + √3) h4]

/-- The push keeps the disc about `2`. -/
theorem norm_pullHole_sub_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : ‖z - 2‖ ≤ 1 / 2) :
    ‖pullHole t z - 2‖ ≤ 1 / 2 := by
  have h4 : pullWeight ‖z - 4‖ = 0 := pullWeight_of_ge (by
    have := norm_sub_le_norm_sub_add_norm_sub (4 : ℂ) z 2
    rw [show (4 : ℂ) - 2 = 2 by norm_num, Complex.norm_ofNat, norm_sub_rev (4 : ℂ) z] at this
    linarith)
  have hw : pullWeight ‖z - 2‖ ≤ 4 * (1 / 2 - ‖z - 2‖) :=
    max_le (by linarith) ((min_le_right _ _).trans_eq (mul_comm _ _))
  obtain ⟨w0, -⟩ := pullWeight_mem ‖z - 2‖
  rw [pullHole, h4, zero_mul, add_zero, add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg w0]
  have := bandShift_mem.1
  nlinarith [ht.2, abs_nonneg (bandZero - 2), mul_nonneg w0 (abs_nonneg (bandZero - 2))]

theorem norm_pullHole_sub_le' {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : ‖z - 4‖ ≤ 1 / 2) :
    ‖pullHole t z - 4‖ ≤ 1 / 2 := by
  have h := norm_pullHole_sub_le ht (z := 6 - conj z) ((norm_six_sub_conj z).2.trans_le hz)
  rwa [pullHole_reflect, (norm_six_sub_conj _).2] at h

/-- Outside the two discs the push rests. -/
theorem pullHole_of_mem (t : ℝ) {z : ℂ} (h2 : 1 / 2 ≤ ‖z - 2‖) (h4 : 1 / 2 ≤ ‖z - 4‖) :
    pullHole t z = z := by
  simp [pullHole, pullWeight_of_ge h2, pullWeight_of_ge h4]

include hΘ

/-- In a disc about `2` the direction is to the lower face at every time. -/
theorem hopfDir_of_disc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : ‖z - 2‖ ≤ 1 / 2) :
    hopfDir Θ t (z : OnePoint ℂ) = holeDir (pullHole t z) ∧
      hopfDir Θ t ((6 - conj z : ℂ) : OnePoint ℂ) = ((hopfDir Θ t (z : OnePoint ℂ)).1,
        (hopfDir Θ t (z : OnePoint ℂ)).2.1, -(hopfDir Θ t (z : OnePoint ℂ)).2.2) := by
  have hlow := (holeDir_le_iff _).2 (norm_pullHole_sub_le ht hz)
  have habs : √3 / 2 ≤ |(holeDir (pullHole t z)).2.2| := le_abs.2 (Or.inr (by linarith))
  have e : hopfDir Θ t (z : OnePoint ℂ) = holeDir (pullHole t z) :=
    flowDir_of_face hΘ (sqRadius_holeDir _) habs t
  refine ⟨e, ?_⟩
  rw [e, hopfDir_coe, pullHole_reflect, holeDir_reflect]
  refine flowDir_of_face hΘ ?_ (by simpa using habs) t
  simpa [unitDirs] using sqRadius_holeDir (pullHole t z)

omit hΘ

theorem shell_reflect (t : ℝ) (d : ℝ × ℝ × ℝ) :
    pressMap (shellRadius t (d.1, d.2.1, -d.2.2) • ((d.1, d.2.1, -d.2.2) : ℝ × ℝ × ℝ)) =
      ((pressMap (shellRadius t d • d)).1, (pressMap (shellRadius t d • d)).2.1,
        -(pressMap (shellRadius t d • d)).2.2) := by
  have e : shellRadius t (d.1, d.2.1, -d.2.2) = shellRadius t d := by
    simp [shellRadius, faceShare, exitFactor]
  simp [e, pressMap, facePress, sidePress]

include hΘ

/-- **Reflected points of the two discs go to reflected points.** -/
theorem hopfShell_reflect (t : ℝ) {z : ℂ} (hz : ‖z - 2‖ ≤ 1 / 2) :
    hopfShell Θ ((6 - conj z : ℂ) : OnePoint ℂ) t = ((hopfShell Θ (z : OnePoint ℂ) t).1,
      (hopfShell Θ (z : OnePoint ℂ) t).2.1, -(hopfShell Θ (z : OnePoint ℂ) t).2.2) := by
  rw [hopfShell_eq, hopfShell_eq, (hopfDir_of_disc hΘ (smoothStep_shell_mem t) hz).2]
  exact shell_reflect t _

/-- **The top of the band lies on the side in the moved coordinates.** -/
theorem hopfShell_one_band {x : OnePoint ℂ} (hx : x ∈ twoHoled) :
    hopfShell Θ x 1 = sidePoint 1 (Θ 1 ⟨Real.log ‖sphereBand x‖ / bandWidth,
      Complex.arg (sphereBand x) / (2 * Real.pi)⟩) := by
  have hw := mapsTo_sphereBand hx
  set y : ℂ := ⟨Real.log ‖sphereBand x‖ / bandWidth,
    Complex.arg (sphereBand x) / (2 * Real.pi)⟩ with hy
  have hre : |y.re| ≤ 1 / 2 := abs_log_norm_le hw
  have him : y.im ∈ Ioc (-(1 / 2) : ℝ) (1 / 2) := by
    have h := Complex.arg_mem_Ioc (sphereBand x)
    constructor
    · rw [show y.im = Complex.arg (sphereBand x) / (2 * Real.pi) from rfl,
        lt_div_iff₀ Real.two_pi_pos]
      linarith [h.1]
    · rw [show y.im = Complex.arg (sphereBand x) / (2 * Real.pi) from rfl,
        div_le_iff₀ Real.two_pi_pos]
      linarith [h.2]
  have hd : (OnePoint.map (pullHole 1) x).elim (1, 0, 0) holeDir = bandDir y := by
    induction x using OnePoint.rec with
    | infty =>
      simp [hy, sphereBand, bandDir]
    | coe z =>
      obtain ⟨h2, h4⟩ := coe_mem_twoHoled.1 hx
      show holeDir (pullHole 1 z) = _
      rw [pullHole_of_mem 1 h2 h4]
      refine holeDir_eq_bandDir (fun e => ?_) fun e => ?_
      · exact ne_zero_of_mem_closedBand hw (by simp [sphereBand, bandMap_eq, e])
      · exact sub_limit_ne_zero hx (sub_eq_zero.2 e)
  have hflow : flowDir Θ 1 (bandDir y) = bandDir (Θ 1 y) := by
    by_cases h : 0 < (bandDir y).1
    · have hlt : y.im ≠ 1 / 2 := fun e => by
        rw [bandDir, Prod.smul_fst, smul_eq_mul, e,
          show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi] at h
        linarith [inv_pos.2 (Real.cosh_pos (bandWidth * y.re))]
      rw [flowDir, if_pos h, dirCoord_bandDir ⟨him.1, lt_of_le_of_ne him.2 hlt⟩]
    · rw [flowDir, if_neg h, hΘ.eq_of_notMem 1]
      intro hs
      simp only [holeSquare, mem_ofPred_eq] at hs
      exact h (bandDir_fst_pos hs.2)
  rw [hopfShell_one, hopfDir_eq, hd, hflow]
  exact inv_dirGauge_smul_bandDir (abs_re_le_of_isSupported hΘ 1 hre)

/-- A point of the lower face comes from the top of the disc about `2`. -/
theorem eq_disc_of_hopfShell_face {x : OnePoint ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : (hopfShell Θ x t).2.2 = -√3) : t = 1 ∧ ∃ z : ℂ, ‖z - 2‖ ≤ 1 / 2 ∧ x = z := by
  set d := hopfDir Θ (smoothStep (1 / 32) (1 / 16) t) x with hd'
  have hd : d ∈ unitDirs := hopfDir_mem _ _
  have hp := hopfShell_mem hΘ ht x
  have hf : faceDist (hopfShell Θ x t) = 1 := by
    rw [faceDist, h, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < √3),
      div_self (by positivity)]
  have hq : shellRadius t d • d = hopfShell Θ x t :=
    bijOn_pressMap.injOn (smul_mem_solidCylinder hd ht) hp
      (pressMap_of_boundary hp (Or.inr hf)).symm
  have hr : 0 < shellRadius t d := by linarith [(shellRadius_mem hd ht).1]
  have hg : shellRadius t d * dirGauge d = 1 := by
    refine le_antisymm (shellRadius_mem hd ht).2 ?_
    rw [← dirGauge_smul hr.le, hq, ← hf]
    exact le_max_right _ _
  have ht1 : t = 1 := by
    refine (strictMonoOn_shellRadius hd).injOn ht (right_mem_Icc.2 zero_le_one) ?_
    show shellRadius t d = shellRadius 1 d
    rw [shellRadius_one]
    exact eq_inv_of_mul_eq_one_left hg
  refine ⟨ht1, ?_⟩
  subst ht1
  have hd1 : d = hopfDir Θ 1 x := by
    rw [hd', smoothStep_of_ge (by norm_num : (1 / 32 : ℝ) < 1 / 16) (by norm_num)]
  have hz : d.2.2 * (dirGauge d)⁻¹ = -√3 := by
    rw [← h, ← hq, ← shellRadius_one d]
    simp [mul_comm]
  rw [mul_inv_eq_iff_eq_mul₀ (dirGauge_pos hd).ne'] at hz
  have hlow : d.2.2 ≤ -(√3 / 2) := by
    rw [hz]
    nlinarith [(dirGauge_mem hd).1, Real.sqrt_nonneg 3]
  have hflow : flowDir Θ 1 d = d :=
    flowDir_of_face hΘ hd (le_abs.2 (Or.inr (by linarith))) 1
  rw [hd1, hopfDir_eq] at hflow
  have he := (bijOn_flowDir hΘ 1).injOn (bijOn_elim_holeDir.mapsTo (mem_univ _))
    (flowDir_mem (bijOn_elim_holeDir.mapsTo (mem_univ _)) 1) hflow.symm
  rw [hd1, hopfDir_eq, ← he] at hlow
  induction x using OnePoint.rec with
  | infty =>
    simp at hlow
    linarith [show (0 : ℝ) < √3 by positivity]
  | coe z =>
    refine ⟨z, ?_, rfl⟩
    have hw := (holeDir_le_iff (pullHole 1 z)).1 hlow
    by_contra hz2
    have h4 : ¬ ‖pullHole 1 z - 4‖ ≤ 1 / 2 := fun h4 => by
      have := norm_sub_le_norm_sub_add_norm_sub (4 : ℂ) (pullHole 1 z) 2
      rw [show (4 : ℂ) - 2 = 2 by norm_num, Complex.norm_ofNat,
        norm_sub_rev (4 : ℂ) (pullHole 1 z)] at this
      linarith
    by_cases hz4 : ‖z - 4‖ ≤ 1 / 2
    · exact h4 (norm_pullHole_sub_le' (right_mem_Icc.2 zero_le_one) hz4)
    · rw [pullHole_of_mem 1 (not_le.1 hz2).le (not_le.1 hz4).le] at hw
      exact hz2 hw

/-- The height of the top of the disc about `2`. -/
theorem hopfShell_one_disc {z : ℂ} (hz : ‖z - 2‖ ≤ 1 / 2) :
    (hopfShell Θ (z : OnePoint ℂ) 1).2.2 = -√3 := by
  obtain ⟨e, -⟩ := hopfDir_of_disc hΘ (right_mem_Icc.2 zero_le_one) hz
  have hlow := (holeDir_le_iff _).2 (norm_pullHole_sub_le (right_mem_Icc.2 zero_le_one) hz)
  set d := holeDir (pullHole 1 z)
  have hneg : d.2.2 < 0 := by linarith [show (0 : ℝ) < √3 / 2 by positivity]
  have hg := dirGauge_eq_faceDist (d := d) (sqRadius_holeDir _)
    (by rw [abs_of_neg hneg]; linarith)
  rw [hopfShell_one, e, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, hg, faceDist,
    abs_of_neg hneg, inv_div]
  field_simp [hneg.ne]

/-- **In the 3-sphere the shell identifies exactly the glued points of the top.** -/
theorem solidPoint_hopfShell_eq_iff {x x' : OnePoint ℂ} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) :
    solidPoint (hopfShell Θ x t) = solidPoint (hopfShell Θ x' t') ↔
      x = x' ∧ t = t' ∨ t = 1 ∧ t' = 1 ∧ ∃ z : ℂ, ‖z - 2‖ ≤ 1 / 2 ∧
        ((x = z ∧ x' = ((6 - conj z : ℂ) : OnePoint ℂ)) ∨
          (x' = z ∧ x = ((6 - conj z : ℂ) : OnePoint ℂ))) := by
  have key : ∀ (a b : OnePoint ℂ) (u v : ℝ), u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      (hopfShell Θ a u).1 = (hopfShell Θ b v).1 →
      (hopfShell Θ a u).2.1 = (hopfShell Θ b v).2.1 →
      bandHeight (hopfShell Θ b v).2.2 = bandHeight (hopfShell Θ a u).2.2 + 1 →
      u = 1 ∧ v = 1 ∧ ∃ z : ℂ, ‖z - 2‖ ≤ 1 / 2 ∧ a = z ∧
        b = ((6 - conj z : ℂ) : OnePoint ℂ) := by
    intro a b u v hu hv h0 h1 hn
    have hp := abs_le.1 (hopfShell_mem hΘ hu a).2
    have hq := abs_le.1 (hopfShell_mem hΘ hv b).2
    have e1 : bandHeight (-√3) ≤ bandHeight (hopfShell Θ a u).2.2 :=
      strictMono_bandHeight.monotone hp.1
    have e2 : bandHeight (hopfShell Θ b v).2.2 ≤ bandHeight (√3) :=
      strictMono_bandHeight.monotone hq.2
    rw [bandHeight_neg, bandHeight_sqrt_three] at e1
    rw [bandHeight_sqrt_three] at e2
    have ha : (hopfShell Θ a u).2.2 = -√3 := strictMono_bandHeight.injective (by
      rw [bandHeight_neg, bandHeight_sqrt_three]; linarith)
    have hb : (hopfShell Θ b v).2.2 = √3 := strictMono_bandHeight.injective (by
      rw [bandHeight_sqrt_three]; linarith)
    obtain ⟨rfl, z, hz, rfl⟩ := eq_disc_of_hopfShell_face hΘ hu ha
    have e := injOn_hopfShell hΘ (mk_mem_prod (mem_univ b) hv)
      (mk_mem_prod (mem_univ ((6 - conj z : ℂ) : OnePoint ℂ)) hu)
      (show hopfShell Θ b v = hopfShell Θ ((6 - conj z : ℂ) : OnePoint ℂ) 1 by
        rw [hopfShell_reflect hΘ 1 hz]
        exact Prod.ext h0.symm (Prod.ext h1.symm (by rw [hb, ha, neg_neg])))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨rfl, rfl, z, hz, rfl, rfl⟩
  constructor
  · intro h
    obtain ⟨h0, h1, n, hn⟩ := solidPoint_eq_iff.1 h
    have hp := abs_le.1 (hopfShell_mem hΘ ht x).2
    have hq := abs_le.1 (hopfShell_mem hΘ ht' x').2
    have b1 := strictMono_bandHeight.monotone hp.1
    have b2 := strictMono_bandHeight.monotone hp.2
    have b3 := strictMono_bandHeight.monotone hq.1
    have b4 := strictMono_bandHeight.monotone hq.2
    rw [bandHeight_neg, bandHeight_sqrt_three] at b1 b3
    rw [bandHeight_sqrt_three] at b2 b4
    have hn' : n = -1 ∨ n = 0 ∨ n = 1 := by
      have : -1 ≤ n ∧ n ≤ 1 := ⟨by exact_mod_cast (by linarith : (-1 : ℝ) ≤ n),
        by exact_mod_cast (by linarith : (n : ℝ) ≤ 1)⟩
      omega
    rcases hn' with rfl | rfl | rfl <;> push_cast at hn
    · obtain ⟨hu, hv, z, hz, e, e'⟩ := key x' x t' t ht' ht h0.symm h1.symm (by linarith)
      exact Or.inr ⟨hv, hu, z, hz, Or.inr ⟨e, e'⟩⟩
    · exact Or.inl (Prod.mk.inj (injOn_hopfShell hΘ (mk_mem_prod (mem_univ x) ht)
        (mk_mem_prod (mem_univ x') ht')
        (Prod.ext h0 (Prod.ext h1 (strictMono_bandHeight.injective (by linarith))))))
    · obtain ⟨hu, hv, z, hz, e, e'⟩ := key x x' t t' ht ht' h0 h1 hn
      exact Or.inr ⟨hu, hv, z, hz, Or.inl ⟨e, e'⟩⟩
  · have seam : ∀ z : ℂ, ‖z - 2‖ ≤ 1 / 2 → solidPoint (hopfShell Θ (z : OnePoint ℂ) 1) =
        solidPoint (hopfShell Θ ((6 - conj z : ℂ) : OnePoint ℂ) 1) := fun z hz => by
      rw [hopfShell_reflect hΘ 1 hz]
      refine solidPoint_eq_iff.2 ⟨rfl, rfl, 1, ?_⟩
      show bandHeight (-(hopfShell Θ (z : OnePoint ℂ) 1).2.2) = _
      rw [hopfShell_one_disc hΘ hz, neg_neg, bandHeight_neg, bandHeight_sqrt_three]
      norm_num
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, z, hz, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    exacts [rfl, seam z hz, (seam z hz).symm]

end BordismPresentation.ModularFunctor

end
