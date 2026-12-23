/-
The directions of the points of a sphere with three holes in the picture of the S-move.
-/
import Canon.Lemmas.RibbonGraph.Det3
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Picture

/-!
# Directions

The direction of a point of the plane is the stereographic image of its value under the band map.
It is a bijection of the plane with a point at infinity onto the unit sphere of space, positive
for the outward normal, and in the band it is given by the band coordinates.

## Main results

* `BordismPresentation.ModularFunctor.existsUnique_holeDir_eq`, `continuous_elim_holeDir`.
* `BordismPresentation.ModularFunctor.holeDir_eq_bandDir`, `bandDir_dirCoord`,
  `dirCoord_bandDir`.
* `BordismPresentation.ModularFunctor.det3_holeDir_pos`.
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Set Filter RibbonGraphB

noncomputable section

namespace BordismPresentation.ModularFunctor

theorem bandZero_lt_bandPole : bandZero < bandPole := by
  rw [bandZero, bandPole]
  linarith [limitOffset_mem.1]

theorem bandMap_eq (z : ℂ) : bandMap z = (z - bandZero) / (z - bandPole) :=
  rfl

/-- The sum of the squared distances to the two limit points. -/
theorem normSq_add_normSq_pos (z : ℂ) :
    0 < Complex.normSq (z - bandZero) + Complex.normSq (z - bandPole) := by
  refine (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)).lt_of_ne fun h => ?_
  obtain ⟨h0, h1⟩ := (add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _)
    (Complex.normSq_nonneg _)).1 h.symm
  rw [Complex.normSq_eq_zero, sub_eq_zero] at h0 h1
  exact bandZero_lt_bandPole.ne (by simpa using h0.symm.trans h1)

theorem holeDir_apply (z : ℂ) : holeDir z =
    ((z.re - bandZero) ^ 2 + z.im ^ 2 + ((z.re - bandPole) ^ 2 + z.im ^ 2))⁻¹ •
      (2 * ((z.re - bandZero) * (z.re - bandPole) + z.im ^ 2),
        2 * (bandPole - bandZero) * z.im, (z.re - bandZero) ^ 2 - (z.re - bandPole) ^ 2) := by
  simp only [holeDir, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im]
  congr 1
  · ring
  · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

theorem contDiff_holeDir : ContDiff ℝ ∞ holeDir := by
  have hre : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
  rw [funext holeDir_apply]
  have hN : ContDiff ℝ ∞ fun z : ℂ =>
      (z.re - bandZero) ^ 2 + z.im ^ 2 + ((z.re - bandPole) ^ 2 + z.im ^ 2) :=
    (((hre.sub contDiff_const).pow 2).add (him.pow 2)).add
      (((hre.sub contDiff_const).pow 2).add (him.pow 2))
  refine (hN.inv fun z => ?_).smul
    ((contDiff_const.mul (((hre.sub contDiff_const).mul (hre.sub contDiff_const)).add
      (him.pow 2))).prodMk ((contDiff_const.mul him).prodMk
        (((hre.sub contDiff_const).pow 2).sub ((hre.sub contDiff_const).pow 2))))
  simpa [Complex.normSq_apply, sq] using (normSq_add_normSq_pos z).ne'

/-- Directions are unit vectors. -/
theorem sqRadius_holeDir (z : ℂ) :
    (holeDir z).1 ^ 2 + (holeDir z).2.1 ^ 2 + (holeDir z).2.2 ^ 2 = 1 := by
  have h := (normSq_add_normSq_pos z).ne'
  simp only [holeDir, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  ring

/-- Off the pole the direction is the stereographic image of the band map. -/
theorem holeDir_eq {z : ℂ} (hz : z ≠ (bandPole : ℂ)) :
    holeDir z = (1 + Complex.normSq (bandMap z))⁻¹ •
      (2 * (bandMap z).re, -(2 * (bandMap z).im), Complex.normSq (bandMap z) - 1) := by
  have hB : z - (bandPole : ℂ) ≠ 0 := sub_ne_zero.2 hz
  have hn : Complex.normSq (z - bandPole) ≠ 0 := (Complex.normSq_pos.2 hB).ne'
  set B := z - (bandPole : ℂ) with hB'
  have hA : z - (bandZero : ℂ) = bandMap z * B := by
    rw [bandMap_eq, ← hB', div_mul_cancel₀ _ hB]
  simp only [holeDir, hA, ← hB', map_mul]
  generalize bandMap z = w
  have hm : conj w * conj B * B = ((Complex.normSq B : ℝ) : ℂ) * conj w := by
    rw [Complex.normSq_eq_conj_mul_self]
    ring
  have hd : (1 : ℝ) + Complex.normSq w ≠ 0 := (add_pos_of_pos_of_nonneg one_pos
    (Complex.normSq_nonneg w)).ne'
  rw [hm, show Complex.normSq w * Complex.normSq B + Complex.normSq B =
      Complex.normSq B * (1 + Complex.normSq w) by ring]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Only the point at infinity has the direction `(1, 0, 0)`. -/
theorem holeDir_ne (z : ℂ) : holeDir z ≠ (1, 0, 0) := by
  intro h
  have hz : z ≠ (bandPole : ℂ) := by
    rintro rfl
    have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
    simp [holeDir, sub_eq_zero, bandZero_lt_bandPole.ne'] at h3
  rw [holeDir_eq hz] at h
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hd := (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg (bandMap z))).ne'
  have him : (bandMap z).im = 0 := by simpa [hd] using h2
  have hre : (bandMap z).re = 1 := by
    field_simp at h1 h3
    linarith
  have hw : bandMap z = 1 := Complex.ext hre him
  rw [bandMap_eq, div_eq_one_iff_eq (sub_ne_zero.2 hz), sub_right_inj, Complex.ofReal_inj] at hw
  exact bandZero_lt_bandPole.ne hw

/-- A unit vector other than `(1, 0, 0)` is the direction of exactly one point. -/
theorem existsUnique_holeDir_eq {d : ℝ × ℝ × ℝ} (hd : d.1 ^ 2 + d.2.1 ^ 2 + d.2.2 ^ 2 = 1)
    (hne : d ≠ (1, 0, 0)) : ∃! z, holeDir z = d := by
  have huniq : ∀ z, z ≠ (bandPole : ℂ) → holeDir z = d →
      bandMap z = ⟨d.1 / (1 - d.2.2), -d.2.1 / (1 - d.2.2)⟩ := fun z hz h => by
    subst h
    rw [holeDir_eq hz]
    have hd' := (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg (bandMap z))).ne'
    apply Complex.ext <;> simp only [Prod.smul_mk, smul_eq_mul] <;> field_simp <;> ring
  have hpole : holeDir (bandPole : ℂ) = (0, 0, 1) := by
    have h : (bandPole : ℂ) - (bandZero : ℂ) ≠ 0 := by
      rw [sub_ne_zero, Ne, Complex.ofReal_inj]
      exact bandZero_lt_bandPole.ne'
    simp [holeDir, h]
  by_cases htop : d.2.2 = 1
  · have h2 : d = (0, 0, 1) := by
      obtain ⟨a, b, c⟩ := d
      simp only at htop hd
      subst htop
      have ha : a = 0 := by nlinarith [sq_nonneg b]
      have hb : b = 0 := by nlinarith [sq_nonneg a]
      rw [ha, hb]
    refine ⟨(bandPole : ℂ), hpole.trans h2.symm, fun z hz => by_contra fun hzp => ?_⟩
    have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) ((holeDir_eq hzp).symm.trans hz)
    simp only [Prod.smul_mk, smul_eq_mul, htop] at h3
    field_simp [(add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg (bandMap z))).ne'] at h3
    linarith
  have hs : 1 - d.2.2 ≠ 0 := sub_ne_zero.2 (Ne.symm htop)
  set w : ℂ := ⟨d.1 / (1 - d.2.2), -d.2.1 / (1 - d.2.2)⟩ with hw
  have hw1 : w - 1 ≠ 0 := sub_ne_zero.2 fun h => hne <| by
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [hw, Complex.one_re, Complex.one_im] at h1 h2
    field_simp at h1 h2
    have hb : d.2.1 = 0 := by linarith
    have hc : d.2.2 = 0 := by
      rcases mul_eq_zero.1 (show d.2.2 * (d.2.2 - 1) = 0 by rw [hb, h1] at hd; nlinarith) with h | h
      · exact h
      · exact absurd (sub_eq_zero.1 h) htop
    exact Prod.ext (by linarith) (Prod.ext hb hc)
  set z : ℂ := ((bandPole : ℂ) * w - (bandZero : ℂ)) / (w - 1) with hz
  have hzp : z - (bandPole : ℂ) = ((bandPole : ℂ) - bandZero) / (w - 1) := by
    rw [hz, div_sub' hw1]
    ring
  have hne' : z ≠ (bandPole : ℂ) := by
    rw [← sub_ne_zero, hzp]
    refine div_ne_zero (sub_ne_zero.2 ?_) hw1
    exact fun h => bandZero_lt_bandPole.ne' (Complex.ofReal_inj.1 h)
  have hmap : bandMap z = w := by
    rw [bandMap_eq, div_eq_iff (sub_ne_zero.2 hne'), hzp, hz, ← mul_div_assoc, div_sub' hw1]
    ring
  refine ⟨z, ?_, ?_⟩
  · show holeDir z = d
    rw [holeDir_eq hne', hmap]
    have hn : Complex.normSq w = (1 + d.2.2) / (1 - d.2.2) := by
      rw [hw, Complex.normSq_mk]
      field_simp
      linear_combination hd
    rw [hn, hw]
    simp only [Prod.smul_mk, smul_eq_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> field_simp <;> ring
  · intro z' hz'
    have hp' : z' ≠ (bandPole : ℂ) := by
      rintro rfl
      rw [hpole] at hz'
      exact htop (hz' ▸ rfl)
    have h := (huniq z' hp' hz').trans (hw.symm.trans hmap.symm)
    rw [bandMap_eq, bandMap_eq, div_eq_div_iff (sub_ne_zero.2 hp') (sub_ne_zero.2 hne')] at h
    refine mul_left_cancel₀ (sub_ne_zero.2 fun e => bandZero_lt_bandPole.ne
      (Complex.ofReal_inj.1 e)) (?_ : ((bandZero : ℂ) - bandPole) * z' = _ * z)
    linear_combination h

theorem injective_holeDir : Function.Injective holeDir := fun z _ h =>
  (existsUnique_holeDir_eq (sqRadius_holeDir z) (holeDir_ne z)).unique rfl h.symm

/-- Far out the direction tends to `(1, 0, 0)`. -/
theorem tendsto_holeDir : Tendsto holeDir (cocompact ℂ) (𝓝 (1, 0, 0)) := by
  have hi : Tendsto (fun z : ℂ => (z - bandPole)⁻¹) (cocompact ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1
      (tendsto_atTop_mono (fun z => norm_sub_norm_le z (bandPole : ℂ))
        (tendsto_atTop_add_const_right _ _ tendsto_norm_cocompact_atTop)))
  have hb : Tendsto bandMap (cocompact ℂ) (𝓝 1) := by
    refine Tendsto.congr' ?_
      (by simpa using (tendsto_const_nhds (x := (1 : ℂ))).add (hi.const_mul
        ((bandPole : ℂ) - bandZero)))
    filter_upwards [isCompact_singleton.compl_mem_cocompact] with z (hz : z ≠ (bandPole : ℂ))
    rw [bandMap_eq]
    field_simp [sub_ne_zero.2 hz]
    ring
  have hg : ContinuousAt (fun w : ℂ => ((1 + Complex.normSq w)⁻¹ : ℝ) •
      ((2 * w.re, -(2 * w.im), Complex.normSq w - 1) : ℝ × ℝ × ℝ)) (1 : ℂ) := by
    have hs : ContinuousAt (fun w : ℂ => (1 + Complex.normSq w)⁻¹) 1 :=
      (continuousAt_const.add Complex.continuous_normSq.continuousAt).inv₀ (by norm_num)
    refine hs.smul ?_
    · exact (continuousAt_const.mul Complex.continuous_re.continuousAt).prodMk
        ((continuousAt_const.mul Complex.continuous_im.continuousAt).neg.prodMk
          (Complex.continuous_normSq.continuousAt.sub continuousAt_const))
  have h : Tendsto (fun z => (1 + Complex.normSq (bandMap z))⁻¹ •
      ((2 * (bandMap z).re, -(2 * (bandMap z).im), Complex.normSq (bandMap z) - 1) : ℝ × ℝ × ℝ))
      (cocompact ℂ) (𝓝 (1, 0, 0)) := by
    convert hg.tendsto.comp hb using 2 <;> norm_num
  refine h.congr' ?_
  filter_upwards [isCompact_singleton.compl_mem_cocompact] with z (hz : z ≠ (bandPole : ℂ))
  exact (holeDir_eq hz).symm

/-- With the point at infinity sent to `(1, 0, 0)` the directions depend continuously. -/
theorem continuous_elim_holeDir :
    Continuous fun z : OnePoint ℂ => z.elim (1, 0, 0) holeDir :=
  (OnePoint.continuous_iff _).2 ⟨by rw [coclosedCompact_eq_cocompact]; exact tendsto_holeDir,
    contDiff_holeDir.continuous⟩

/-- In the band the direction has the coordinates of the band. -/
theorem holeDir_eq_bandDir {z : ℂ} (h₀ : z ≠ (bandZero : ℂ)) (h₁ : z ≠ (bandPole : ℂ)) :
    holeDir z = bandDir ⟨Real.log ‖bandMap z‖ / bandWidth,
      Complex.arg (bandMap z) / (2 * Real.pi)⟩ := by
  have hw : bandMap z ≠ 0 := by
    rw [bandMap_eq]
    exact div_ne_zero (sub_ne_zero.2 h₀) (sub_ne_zero.2 h₁)
  rw [holeDir_eq h₁]
  generalize bandMap z = w at hw
  have hn := norm_pos_iff.2 hw
  have hpi := Real.pi_ne_zero
  simp only [bandDir, mul_div_cancel₀ _ bandWidth_pos.ne',
    mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0), Real.cosh_log hn,
    Real.sinh_log hn, Complex.cos_arg hw, Complex.sin_arg, Complex.normSq_eq_norm_sq,
    Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The coordinates of a direction with positive first coordinate give it back. -/
theorem bandDir_dirCoord {d : ℝ × ℝ × ℝ} (hd : d.1 ^ 2 + d.2.1 ^ 2 + d.2.2 ^ 2 = 1)
    (ha : 0 < d.1) : bandDir (dirCoord d) = d := by
  set z : ℂ := ⟨d.1, d.2.1⟩ with hz
  have hz0 : z ≠ 0 := fun h => ha.ne' (congrArg Complex.re h)
  have hr : √(d.1 ^ 2 + d.2.1 ^ 2) = ‖z‖ := by
    rw [Complex.norm_def, hz, Complex.normSq_mk]
    ring_nf
  have hn := norm_pos_iff.2 hz0
  have hch : √(1 + (d.2.2 / ‖z‖) ^ 2) = ‖z‖⁻¹ := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (inv_nonneg.2 hn.le)]
    field_simp
    rw [← hr, Real.sq_sqrt (by positivity)]
    linarith
  have hpi := Real.pi_ne_zero
  simp only [bandDir, dirCoord, ← hz, hr, bandHeight, mul_div_cancel₀ _ bandWidth_pos.ne',
    Real.cosh_arsinh, Real.sinh_arsinh, hch, mul_div_cancel₀ _
    (by positivity : (2 * Real.pi : ℝ) ≠ 0), Real.cos_neg, Real.sin_neg, Complex.cos_arg hz0,
    Complex.sin_arg, neg_neg, inv_inv, Prod.smul_mk, smul_eq_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> field_simp [hn.ne'] <;> simp [hz]

/-- The coordinates of the direction with given coordinates are these, within a turn. -/
theorem dirCoord_bandDir {y : ℂ} (hy : y.im ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    dirCoord (bandDir y) = y := by
  have hc := Real.cosh_pos (bandWidth * y.re)
  have hsq : √((bandDir y).1 ^ 2 + (bandDir y).2.1 ^ 2) = (Real.cosh (bandWidth * y.re))⁻¹ := by
    rw [← Real.sqrt_sq (inv_nonneg.2 hc.le)]
    congr 1
    simp only [bandDir, Prod.smul_mk, smul_eq_mul]
    linear_combination (Real.cosh (bandWidth * y.re))⁻¹ ^ 2 *
      Real.cos_sq_add_sin_sq (2 * Real.pi * y.im)
  have harg : Complex.arg ⟨(bandDir y).1, (bandDir y).2.1⟩ = -(2 * Real.pi * y.im) := by
    have h : (⟨(bandDir y).1, (bandDir y).2.1⟩ : ℂ) = ((Real.cosh (bandWidth * y.re))⁻¹ : ℝ) *
        (Real.cos (-(2 * Real.pi * y.im)) + Real.sin (-(2 * Real.pi * y.im)) * Complex.I) := by
      apply Complex.ext <;>
        simp [bandDir, -Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_cosh,
          -Complex.ofReal_inv]
    rw [h, Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.arg_mul_cos_add_sin_mul_I (inv_pos.2 hc)]
    constructor <;> nlinarith [Real.pi_pos, hy.1, hy.2]
  rw [dirCoord, hsq, harg]
  apply Complex.ext
  · simp only [bandDir, Prod.smul_mk, smul_eq_mul, bandHeight]
    rw [div_inv_eq_mul, mul_comm _ (Real.sinh _), mul_assoc, inv_mul_cancel₀ hc.ne', mul_one,
      Real.arsinh_sinh, mul_div_cancel_left₀ _ bandWidth_pos.ne']
  · field_simp

/-- Scaling a frame and adding multiples of its first vector to the others scales the
determinant by the cube. -/
theorem det3_scale (r a b : ℝ) (M X Y : ℝ × ℝ × ℝ) :
    det3 (r • M) (r • X + a • M) (r • Y + b • M) = r ^ 3 * det3 M X Y := by
  simp [det3]
  ring

/-- The directions turn positively about the outward normal. -/
theorem det3_holeDir_pos (z : ℂ) :
    0 < det3 (holeDir z) (fderiv ℝ holeDir z 1) (fderiv ℝ holeDir z Complex.I) := by
  set p := bandZero
  set q := bandPole
  set N : ℂ → ℝ := fun w => (w.re - p) ^ 2 + w.im ^ 2 + ((w.re - q) ^ 2 + w.im ^ 2)
  set m : ℂ → ℝ × ℝ × ℝ := fun w =>
    (2 * ((w.re - p) * (w.re - q) + w.im ^ 2), 2 * (q - p) * w.im,
      (w.re - p) ^ 2 - (w.re - q) ^ 2)
  have hform : holeDir = fun w => (N w)⁻¹ • m w := funext holeDir_apply
  have hN : 0 < N z := by
    have := normSq_add_normSq_pos z
    simpa [N, p, q, Complex.normSq_apply, sq] using this
  have hre := Complex.reCLM.hasFDerivAt (x := z)
  have him := Complex.imCLM.hasFDerivAt (x := z)
  have h1 := (((hre.sub_const p).mul (hre.sub_const q)).add (him.mul him)).const_mul (2 : ℝ)
  have h2 := him.const_mul (2 * (q - p))
  have h3 := ((hre.sub_const p).mul (hre.sub_const p)).sub
    ((hre.sub_const q).mul (hre.sub_const q))
  have hm : HasFDerivAt m _ z :=
    ((h1.prodMk (h2.prodMk h3)).congr_of_eventuallyEq
      (Eventually.of_forall fun w => by simp [m, sq]))
  obtain ⟨N', hN'⟩ : ∃ N', HasFDerivAt (fun w => (N w)⁻¹) N' z :=
    ⟨_, ((ContDiff.inv (by fun_prop : ContDiff ℝ ∞ N) fun w => by
      have := normSq_add_normSq_pos w
      simpa [N, p, q, Complex.normSq_apply, sq] using this.ne').differentiable
        (by simp) z).hasFDerivAt⟩
  have hpos : 0 < (N z)⁻¹ ^ 3 * (4 * (q - p) ^ 2 * N z) := by
    have : 0 < q - p := sub_pos.2 bandZero_lt_bandPole
    positivity
  refine hpos.trans_eq ?_
  rw [hform, show fderiv ℝ (fun w => (N w)⁻¹ • m w) z = _ from (hN'.smul hm).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply]
  rw [det3_scale]
  congr 1
  simp [det3, m, N]
  ring

end BordismPresentation.ModularFunctor

end
