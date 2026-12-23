/-
The ribbons of the picture of the S-move on the cones and on the axes of the cylinder.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.PictureCharts
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Legs

/-!
# The zones of the legs

Up to the height `9/8` of a slab its chart is a cone on moving directions; in the middle plane
`x = 1/2` these lie in the plane of the page over the drawing and over the holes.  From the height
`17/16` on the lines over the holes run along the axes of the cylinder, outwards with positive
speed.  The framing `(1, 0, 0)` leaves the page; over the first hole it is turned by the motion
of the band.

## Main results

* `BordismPresentation.ModularFunctor.hopfSpace_eq_ray`.
* `BordismPresentation.ModularFunctor.hopfSpace_axis`, `hopfSpace_equator`.
* `BordismPresentation.ModularFunctor.deriv_axisRadius_pos`.
* `BordismPresentation.ModularFunctor.hasDerivAt_hopfSpace_cone`, `hasDerivAt_hopfSpace_ray`,
  `hasDerivAt_hopfSpace_ray_first`, `hasDerivAt_hopfSpace_axis`,
  `hasDerivAt_hopfSpace_equator`.
-/

open scoped ContDiff Topology ComplexConjugate
open Set Filter RibbonGraphB Manifold

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {Θ : ℝ → ℂ → ℂ}

/-- The direction of a point of the slab from the centre of the cylinder, as far as its rays are
straight. -/
def slabDir (Θ : ℝ → ℂ → ℂ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  hopfDir Θ (smoothStep (1 / 32) (1 / 16) (p.2.2 - 1)) (holePlane (p.1, p.2.1) : OnePoint ℂ)

theorem slabDir_mem (p : ℝ × ℝ × ℝ) : slabDir Θ p ∈ unitDirs :=
  hopfDir_mem _ _

/-- **Up to the height `9/8` the slab is a cone on the moving directions.** -/
theorem hopfSpace_eq_ray (hΘ : Manifold.IsSupportedFamily holeSquare Θ) {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 ≤ 9 / 8) : hopfSpace Θ p = (p.2.2 / 8) • slabDir Θ p := by
  rw [hopfSpace]
  split_ifs with h1
  · rw [slabDir, smoothStep_of_le (by norm_num) (by linarith), hopfDir_zero hΘ]
    rfl
  rw [hopfShell_eq, shellRadius,
    smoothStep_of_le (by norm_num : (1 / 8 : ℝ) < 3 / 16) (by linarith), sub_zero, one_mul,
    zero_mul, add_zero, show (1 + (p.2.2 - 1)) / 8 = p.2.2 / 8 by ring]
  have hg := dirGauge_smul (show 0 ≤ p.2.2 / 8 by linarith) (slabDir Θ p)
  have h2 := (dirGauge_mem (slabDir_mem (Θ := Θ) p)).2
  exact pressMap_of_inner ((le_max_left _ _).trans (hg.trans_le (by nlinarith)))
    ((le_max_right _ _).trans (hg.trans_le (by nlinarith)))

theorem slabDir_of_le (hΘ : Manifold.IsSupportedFamily holeSquare Θ) {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 ≤ 33 / 32) : slabDir Θ p = holeDir (holePlane (p.1, p.2.1)) := by
  rw [slabDir, smoothStep_of_le (by norm_num) (by linarith), hopfDir_zero hΘ]
  rfl

section Places

/-- The middle line of the face lies over the real axis of the plane. -/
theorem holePlane_middle (y : ℝ) :
    holePlane (1 / 2, y) = ((wordPlacement 3).profileHomeo.symm (y - 1 / 2) : ℝ) := by
  simp [holePlane_eq]

theorem profileHomeo_symm_pos {k : ℕ} (hk : k < 3) :
    (wordPlacement 3).profileHomeo.symm (holePlace k - 1 / 2) = 2 * (k : ℝ) := by
  rw [Homeomorph.symm_apply_eq, Placement.profileHomeo_apply,
    (wordPlacement 3).profile_eq_line_of_abs hk (x := 2 * (k : ℝ)) (by norm_num), holePlace]
  ring

theorem holePlane_holePlace {k : ℕ} (hk : k < 3) (a : ℝ) :
    holePlane (a, holePlace k) = 2 * (k : ℂ) + ((1 / 2 - a : ℝ) : ℂ) * Complex.I / 2 := by
  rw [holePlane_eq, profileHomeo_symm_pos hk]
  push_cast
  ring

/-- Over a real point the direction is in the page and the imaginary direction leaves it. -/
theorem hasDerivAt_holeDir_vertical (x : ℝ) : ∃ c > (0 : ℝ),
    HasDerivAt (fun s : ℝ => holeDir ((x : ℂ) + (s : ℂ) * Complex.I)) (0, c, 0) 0 := by
  set A := (x - bandZero) ^ 2 + (x - bandPole) ^ 2 with hA
  have hA0 : 0 < A := by
    have := normSq_add_normSq_pos (x : ℂ)
    simpa [hA, Complex.normSq_apply, sq] using this
  have hN : HasDerivAt (fun s : ℝ => (A + 2 * s ^ 2)⁻¹) 0 0 := by
    have h : HasDerivAt (fun s : ℝ => A + 2 * s ^ 2) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 2).const_add A
    simpa using h.fun_inv (by simpa using hA0.ne')
  have h1 : HasDerivAt (fun s : ℝ => (2 * ((x - bandZero) * (x - bandPole) + s ^ 2),
      2 * (bandPole - bandZero) * s, (x - bandZero) ^ 2 - (x - bandPole) ^ 2))
      ((0, 2 * (bandPole - bandZero), 0) : ℝ × ℝ × ℝ) 0 := by
    refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ (hasDerivAt_const _ _))
    · simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_add ((x - bandZero) * (x - bandPole))).const_mul
        (2 : ℝ)
    · simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * (bandPole - bandZero))
  refine ⟨A⁻¹ * (2 * (bandPole - bandZero)), mul_pos (inv_pos.2 hA0)
    (by linarith [bandZero_lt_bandPole]), ?_⟩
  refine (HasDerivAt.congr_of_eventuallyEq (hN.fun_smul h1) (Eventually.of_forall
    fun s => ?_)).congr_deriv (by simp)
  rw [holeDir_apply]
  simp only [hA, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  refine congrArg₂ (· • ·) ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring_nf

theorem holeDir_ofReal_middle (x : ℝ) : (holeDir (x : ℂ)).2.1 = 0 := by
  simp [holeDir_apply]

/-- The derivative of the directions of the band over the real axis. -/
theorem fderiv_bandDir_real {y : ℂ} (hy : y.im = 0) (v : ℂ) :
    fderiv ℝ bandDir y v =
      (-(bandWidth * v.re * Real.sinh (bandWidth * y.re)) / Real.cosh (bandWidth * y.re) ^ 2,
        -(2 * Real.pi * v.im) / Real.cosh (bandWidth * y.re),
        bandWidth * v.re / Real.cosh (bandWidth * y.re) ^ 2) := by
  have hre : HasFDerivAt (fun z : ℂ => bandWidth * z.re) (bandWidth • Complex.reCLM) y :=
    Complex.reCLM.hasFDerivAt.const_mul _
  have him : HasFDerivAt (fun z : ℂ => 2 * Real.pi * z.im) ((2 * Real.pi) • Complex.imCLM) y :=
    Complex.imCLM.hasFDerivAt.const_mul _
  have hc := (Real.cosh_pos (bandWidth * y.re)).ne'
  have hr : HasFDerivAt (fun z : ℂ => (Real.cosh (bandWidth * z.re))⁻¹) _ y :=
    (hasDerivAt_inv hc).comp_hasFDerivAt y hre.cosh
  have hm : HasFDerivAt (fun z : ℂ => ((Real.cos (2 * Real.pi * z.im),
      -Real.sin (2 * Real.pi * z.im), Real.sinh (bandWidth * z.re)) : ℝ × ℝ × ℝ)) _ y :=
    him.cos.prodMk (him.sin.neg.prodMk hre.sinh)
  have h : HasFDerivAt bandDir _ y := hr.fun_smul hm
  rw [h.fderiv]
  have hcs := Real.cosh_sq_sub_sinh_sq (bandWidth * y.re)
  simp [hy]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · field_simp
    linear_combination (bandWidth * v.re) * hcs

/-- At the centre of the first disc the coordinates turn the imaginary axis over. -/
theorem fderiv_holeCoord_zero_I :
    ∃ e < (0 : ℝ), fderiv ℝ holeCoord 0 Complex.I = e • Complex.I := by
  obtain ⟨c, hc, hD⟩ := hasDerivAt_holeDir_vertical 0
  set F := fderiv ℝ holeCoord 0 Complex.I
  have hline : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
  have hB : HasDerivAt (fun s : ℝ => bandDir (holeCoord ((s : ℂ) * Complex.I)))
      (fderiv ℝ bandDir (holeCoord 0) F) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => holeCoord ((s : ℂ) * Complex.I)) F 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        ((contDiffAt_holeCoord (w := 0) (by simp)).differentiableAt (by simp)).hasFDerivAt hline
        (by simp)
    exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((contDiff_bandDir.differentiable (by simp) _).hasFDerivAt) h1 (by simp)
  have hD2 : HasDerivAt (fun s : ℝ => bandDir (holeCoord ((s : ℂ) * Complex.I)))
      ((2 : ℝ)⁻¹ • (0, c, 0)) 0 := by
    have hh : HasDerivAt (fun s : ℝ => s / 2) (2 : ℝ)⁻¹ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).div_const 2
    refine (HasDerivAt.scomp_of_eq (0 : ℝ) hD hh (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with s hs
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hs
    show bandDir _ = holeDir _
    rw [← holeDir_half (by simpa using hs)]
    congr 1
    push_cast
    ring
  have e := hB.unique hD2
  rw [fderiv_bandDir_real holeCoord_zero_im] at e
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq] at e
  obtain ⟨-, e2, e3⟩ := e
  have hch := Real.cosh_pos (bandWidth * (holeCoord 0).re)
  have hre : F.re = 0 := by simpa [bandWidth_pos.ne', hch.ne'] using e3
  refine ⟨F.im, ?_, Complex.ext (by simp [hre]) (by simp)⟩
  rw [div_eq_iff hch.ne'] at e2
  have : 0 < (2 : ℝ)⁻¹ * c * Real.cosh (bandWidth * (holeCoord 0).re) := by positivity
  by_contra hF
  nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (not_lt.1 hF)]

end Places

section Directions

/-- Over the first hole the direction follows the motion of the centre. -/
theorem slabDir_first (a r : ℝ) (ha : |1 / 2 - a| ≤ 1) :
    slabDir Θ (a, holePlace 0, r) = bandDir (Θ (smoothStep (1 / 32) (1 / 16) (r - 1))
      (holeCoord (((1 / 2 - a : ℝ) : ℂ) * Complex.I))) := by
  rw [← hopfDir_first (Θ := Θ) _ (w := ((1 / 2 - a : ℝ) : ℂ) * Complex.I)
    (by rwa [norm_mul, Complex.norm_I, mul_one, Complex.norm_real])]
  rw [slabDir, holePlane_holePlace (k := 0) (by norm_num)]
  simp

/-- Over the second and third holes the direction is that of the pushed centre. -/
theorem slabDir_hole (hΘ : Manifold.IsSupportedFamily holeSquare Θ) {k : ℕ} (hk : k = 1 ∨ k = 2)
    (a r : ℝ) (ha : |1 / 2 - a| ≤ 1 / 2) :
    slabDir Θ (a, holePlace k, r) =
      holeDir (((2 * k + smoothStep (1 / 32) (1 / 16) (r - 1) *
        (if k = 1 then bandZero - 2 else bandPole - 4) : ℝ) : ℂ) +
          (((1 / 2 - a) / 2 : ℝ) : ℂ) * Complex.I) := by
  have hw : ‖((1 / 2 - a : ℝ) : ℂ) * Complex.I‖ ≤ 1 / 2 := by
    rwa [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
  rw [slabDir]
  rcases hk with rfl | rfl
  · rw [holePlane_holePlace (by norm_num)]
    rw [show (2 : ℂ) * ((1 : ℕ) : ℂ) = 2 by norm_num, hopfDir_two hΘ (smoothStep_shell_mem _) hw,
      if_pos rfl]
    congr 1
    push_cast
    ring
  · rw [holePlane_holePlace (by norm_num)]
    rw [show (2 : ℂ) * ((2 : ℕ) : ℂ) = 4 by norm_num, hopfDir_four hΘ (smoothStep_shell_mem _) hw,
      if_neg (by norm_num)]
    congr 1
    push_cast
    ring

/-- **The cone on the middle line lies in the page.** -/
theorem slabDir_middle_cone (hΘ : Manifold.IsSupportedFamily holeSquare Θ) (y : ℝ) {r : ℝ}
    (hr : r ≤ 33 / 32) : (slabDir Θ (1 / 2, y, r)).2.1 = 0 := by
  rw [slabDir_of_le hΘ hr, holePlane_middle, holeDir_ofReal_middle]

/-- **The lines over the holes lie in the page.** -/
theorem slabDir_middle_hole (hΘ : Manifold.IsSupportedFamily holeSquare Θ)
    (him : ∀ s, (Θ s (holeCoord 0)).im = 0) {k : ℕ} (hk : k < 3) (r : ℝ) :
    (slabDir Θ (1 / 2, holePlace k, r)).2.1 = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · rw [slabDir_first _ _ (by norm_num)]
    simp [bandDir, him]
  · rw [slabDir_hole hΘ (by omega) _ _ (by norm_num)]
    simp only [sub_self, zero_div, Complex.ofReal_zero, zero_mul, add_zero, holeDir_ofReal_middle]

/-- Below the lower rim and above the upper one, seen over the second and third holes. -/
theorem slabDir_hole_polar (hΘ : Manifold.IsSupportedFamily holeSquare Θ) (r : ℝ) :
    (slabDir Θ (1 / 2, holePlace 1, r)).2.2 ≤ -(√3 / 2) ∧
      √3 / 2 ≤ (slabDir Θ (1 / 2, holePlace 2, r)).2.2 := by
  have hs := smoothStep_shell_mem (r - 1)
  have key : ∀ δ : ℝ, |δ| ≤ 7 / 50 →
      ‖((2 + smoothStep (1 / 32) (1 / 16) (r - 1) * δ : ℝ) : ℂ) - 2‖ ≤ 1 / 2 := fun δ hδ => by
    rw [show ((2 + smoothStep (1 / 32) (1 / 16) (r - 1) * δ : ℝ) : ℂ) - 2 =
      ((smoothStep (1 / 32) (1 / 16) (r - 1) * δ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1]
    nlinarith [hs.2, abs_nonneg δ]
  rw [slabDir_hole hΘ (Or.inl rfl) _ _ (by norm_num),
    slabDir_hole hΘ (Or.inr rfl) _ _ (by norm_num)]
  simp only [sub_self, zero_div, Complex.ofReal_zero, zero_mul, add_zero, if_true,
    show ((2 : ℕ) = 1) = False by simp, if_false]
  refine ⟨(holeDir_le_iff _).2 ?_, ?_⟩
  · simpa using key _ bandShift_mem.1
  · have h := (holeDir_le_iff (6 - conj (((4 + smoothStep (1 / 32) (1 / 16) (r - 1) *
      (bandPole - 4) : ℝ)) : ℂ))).2 ?_
    · rw [holeDir_reflect] at h
      norm_num at h ⊢
      linarith
    · rw [(norm_six_sub_conj _).2]
      have h := key _ bandShift_mem.2
      convert h using 2
      push_cast
      ring

end Directions

section Framing

/-- Over the drawing the framing leaves the page. -/
theorem hasDerivAt_hopfSpace_cone (hΘ : Manifold.IsSupportedFamily holeSquare Θ) (y : ℝ) {r : ℝ}
    (hr0 : 0 < r) (hr : r < 33 / 32) : ∃ c > (0 : ℝ),
    HasDerivAt (fun a => hopfSpace Θ (a, y, r)) (0, -c, 0) (1 / 2) := by
  set x := (wordPlacement 3).profileHomeo.symm (y - 1 / 2)
  obtain ⟨c, hc, hD⟩ := hasDerivAt_holeDir_vertical x
  refine ⟨r / 8 * (c / 2), by positivity, ?_⟩
  have hh : HasDerivAt (fun a : ℝ => (1 / 2 - a) / 2) (-1 / 2 : ℝ) (1 / 2) :=
    ((hasDerivAt_id (1 / 2 : ℝ)).const_sub (1 / 2)).div_const 2
  refine ((((HasDerivAt.scomp_of_eq (1 / 2 : ℝ) hD hh (by norm_num)).const_smul
    (r / 8)).congr_of_eventuallyEq (Eventually.of_forall fun a => ?_))).congr_deriv ?_
  · show hopfSpace Θ (a, y, r) = _
    rw [hopfSpace_eq_ray hΘ (show r ≤ 9 / 8 by linarith), slabDir_of_le hΘ hr.le, holePlane_eq]
    rfl
  · simp
    ring

/-- Over the second and third holes the framing leaves the page, as far as the rays are
straight. -/
theorem hasDerivAt_hopfSpace_ray (hΘ : Manifold.IsSupportedFamily holeSquare Θ) {k : ℕ}
    (hk : k = 1 ∨ k = 2) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 9 / 8) : ∃ c > (0 : ℝ),
    HasDerivAt (fun a => hopfSpace Θ (a, holePlace k, r)) (0, -c, 0) (1 / 2) := by
  set x := 2 * (k : ℝ) + smoothStep (1 / 32) (1 / 16) (r - 1) *
    (if k = 1 then bandZero - 2 else bandPole - 4)
  obtain ⟨c, hc, hD⟩ := hasDerivAt_holeDir_vertical x
  refine ⟨r / 8 * (c / 2), by positivity, ?_⟩
  have hh : HasDerivAt (fun a : ℝ => (1 / 2 - a) / 2) (-1 / 2 : ℝ) (1 / 2) :=
    ((hasDerivAt_id (1 / 2 : ℝ)).const_sub (1 / 2)).div_const 2
  refine ((((HasDerivAt.scomp_of_eq (1 / 2 : ℝ) hD hh (by norm_num)).const_smul
    (r / 8)).congr_of_eventuallyEq ?_)).congr_deriv ?_
  · filter_upwards [Metric.closedBall_mem_nhds (1 / 2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)]
      with a ha
    rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm] at ha
    rw [hopfSpace_eq_ray hΘ hr, slabDir_hole hΘ hk a r ha]
    rfl
  · simp
    ring

/-- Over the first hole the framing is turned with the motion of the band. -/
theorem hasDerivAt_slabDir_first (hΘ : Manifold.IsSupportedFamily holeSquare Θ) (r : ℝ) :
    ∃ e > (0 : ℝ), HasDerivAt (fun a => slabDir Θ (a, holePlace 0, r))
      (e • fderiv ℝ bandDir (Θ (smoothStep (1 / 32) (1 / 16) (r - 1)) (holeCoord 0))
        (fderiv ℝ (Θ (smoothStep (1 / 32) (1 / 16) (r - 1))) (holeCoord 0) Complex.I))
      (1 / 2) := by
  obtain ⟨e, he, hF⟩ := fderiv_holeCoord_zero_I
  set s := smoothStep (1 / 32) (1 / 16) (r - 1)
  refine ⟨-e, by linarith, ?_⟩
  have hline : HasDerivAt (fun a : ℝ => ((1 / 2 - a : ℝ) : ℂ) * Complex.I) (-Complex.I)
      (1 / 2) :=
    ((((hasDerivAt_id (1 / 2 : ℝ)).const_sub (1 / 2)).ofReal_comp).mul_const
      Complex.I).congr_deriv (by simp)
  have h1 : HasDerivAt (fun a : ℝ => holeCoord (((1 / 2 - a : ℝ) : ℂ) * Complex.I))
      (fderiv ℝ holeCoord 0 (-Complex.I)) (1 / 2) :=
    HasFDerivAt.comp_hasDerivAt_of_eq (1 / 2 : ℝ)
      ((contDiffAt_holeCoord (w := 0) (by simp)).differentiableAt (by simp)).hasFDerivAt hline
      (by simp)
  have h2 := HasFDerivAt.comp_hasDerivAt_of_eq (1 / 2 : ℝ)
    (((hΘ.contDiff s).differentiable (by simp) (holeCoord 0)).hasFDerivAt) h1 (by simp)
  have h3 := HasFDerivAt.comp_hasDerivAt_of_eq (1 / 2 : ℝ)
    ((contDiff_bandDir.differentiable (by simp) (Θ s (holeCoord 0))).hasFDerivAt) h2 (by simp)
  refine (h3.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Metric.closedBall_mem_nhds (1 / 2 : ℝ) one_pos] with a ha
    rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm] at ha
    exact slabDir_first a r ha
  · rw [map_neg, hF, ← neg_smul, map_smul, map_smul]

/-- Over the first hole the framing is turned with the motion, as far as the rays are
straight. -/
theorem hasDerivAt_hopfSpace_ray_first (hΘ : Manifold.IsSupportedFamily holeSquare Θ) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 9 / 8) : ∃ e > (0 : ℝ),
    HasDerivAt (fun a => hopfSpace Θ (a, holePlace 0, r))
      (e • fderiv ℝ bandDir (Θ (smoothStep (1 / 32) (1 / 16) (r - 1)) (holeCoord 0))
        (fderiv ℝ (Θ (smoothStep (1 / 32) (1 / 16) (r - 1))) (holeCoord 0) Complex.I))
      (1 / 2) := by
  obtain ⟨e, he, h⟩ := hasDerivAt_slabDir_first hΘ r
  refine ⟨r / 8 * e, by positivity, ((h.const_smul (r / 8)).congr_of_eventuallyEq
    (Eventually.of_forall fun a => hopfSpace_eq_ray hΘ hr)).congr_deriv (smul_smul _ _ _)⟩

end Framing

section Axes

/-- The distance from the centre on the axis of the cylinder at the height `τ` of the shell. -/
def axisRadius (τ : ℝ) : ℝ :=
  shellRadius τ (0, 0, 1)

/-- The distance from the centre on the equator at the height `τ` of the shell. -/
def equatorRadius (τ : ℝ) : ℝ :=
  shellRadius τ (1, 0, 0)

theorem axisRadius_neg (τ : ℝ) : shellRadius τ (0, 0, -1) = axisRadius τ := by
  simp [axisRadius, shellRadius, faceShare, exitFactor]

theorem axisRadius_eq_of_ge {τ : ℝ} (hτ : 3 / 16 ≤ τ) : axisRadius τ = √3 * faceProfile τ := by
  have hf : faceDist ((0, 0, 1) : ℝ × ℝ × ℝ) = (√3)⁻¹ := by simp [faceDist]
  rw [axisRadius, shellRadius_of_face (by simp [axisDist, faceDist]) (by rw [hf]; positivity),
    smoothStep_of_ge (by norm_num) hτ, hf, div_inv_eq_mul]
  ring

theorem shellRadius_pos {d : ℝ × ℝ × ℝ} (hd : d ∈ unitDirs) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 < shellRadius τ d := by
  rw [shellRadius_eq, boundaryProfile]
  obtain ⟨a0, a1⟩ := faceShare_mem d
  obtain ⟨f, g⟩ := nine_tenths_le_profiles hτ
  have c0 := smoothStep_nonneg (1 / 8) (3 / 16) τ
  have c1 := smoothStep_le_one (1 / 8) (3 / 16) τ
  have hT : 9 / 10 ≤ (faceShare d * faceProfile τ + (1 - faceShare d) * sideProfile τ) *
      (dirGauge d)⁻¹ := by
    refine le_trans ?_ (le_mul_of_one_le_right (by nlinarith) (one_le_inv_dirGauge hd))
    nlinarith
  nlinarith

/-- **The axis is run through outwards with positive speed.** -/
theorem deriv_axisRadius_pos {τ : ℝ} (hτ : 0 ≤ τ) : 0 < deriv axisRadius τ := by
  rcases le_or_gt τ 1 with h | h
  · exact deriv_shellRadius_pos (by simp [unitDirs]) ⟨hτ, h⟩
  · have he : axisRadius =ᶠ[𝓝 τ] fun s => √3 * faceProfile s := by
      filter_upwards [lt_mem_nhds (show 3 / 16 < τ by linarith)] with s hs
      exact axisRadius_eq_of_ge hs.le
    rw [he.deriv_eq, ((hasDerivAt_faceProfile τ).const_mul (√3)).deriv]
    have := bandWidth_pos
    have := Real.cosh_pos (bandWidth / 2 * (1 - (1 - τ) / 64))
    positivity

theorem deriv_equatorRadius_pos {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : 0 < deriv equatorRadius τ :=
  deriv_shellRadius_pos (by simp [unitDirs]) hτ

theorem pressMap_vertical (h : ℝ) : pressMap (0, 0, h) = (0, 0, h) := by
  rw [pressMap, sidePress_of_far (by simp [axisDist] : axisDist ((0, 0, h) : ℝ × ℝ × ℝ) / 2 ≤ |h|)]
  simp

theorem pressMap_equator {ρ : ℝ} (hρ : 0 ≤ ρ) : pressMap (ρ, 0, 0) = (ρ, 0, 0) := by
  rw [pressMap, facePress_of_far (by simpa [axisDist, faceDist, Real.sqrt_sq hρ] using hρ)]
  simp

theorem slabDir_axis (hΘ : Manifold.IsSupportedFamily holeSquare Θ) {r : ℝ} (hr : 17 / 16 ≤ r) :
    slabDir Θ (1 / 2, holePlace 1, r) = (0, 0, -1) ∧
      slabDir Θ (1 / 2, holePlace 2, r) = (0, 0, 1) := by
  rw [slabDir_hole hΘ (Or.inl rfl) _ _ (by norm_num),
    slabDir_hole hΘ (Or.inr rfl) _ _ (by norm_num),
    shellTime_of_ge (by linarith)]
  norm_num [holeDir_bandZero, holeDir_bandPole]

theorem slabDir_equator (hc : Θ 1 (holeCoord 0) = 0) {r : ℝ} (hr : 17 / 16 ≤ r) :
    slabDir Θ (1 / 2, holePlace 0, r) = (1, 0, 0) := by
  rw [slabDir_first _ _ (by norm_num), shellTime_of_ge (by linarith)]
  simp [hc, bandDir]

theorem hopfSpace_eq_shell {p : ℝ × ℝ × ℝ} (hp : 1 < p.2.2) :
    hopfSpace Θ p = pressMap (shellRadius (p.2.2 - 1) (slabDir Θ p) • slabDir Θ p) := by
  rw [hopfSpace, if_neg (not_le.2 hp)]
  rfl

/-- **From the height `17/16` on the lines over the glued holes run along the axis.** -/
theorem hopfSpace_axis (hΘ : Manifold.IsSupportedFamily holeSquare Θ) {r : ℝ} (hr : 17 / 16 ≤ r) :
    hopfSpace Θ (1 / 2, holePlace 1, r) = (0, 0, -axisRadius (r - 1)) ∧
      hopfSpace Θ (1 / 2, holePlace 2, r) = (0, 0, axisRadius (r - 1)) := by
  obtain ⟨h1, h2⟩ := slabDir_axis hΘ hr
  rw [hopfSpace_eq_shell (show 1 < r by linarith), hopfSpace_eq_shell (show 1 < r by linarith),
    h1, h2, axisRadius_neg]
  simp [pressMap_vertical, axisRadius]

/-- **From the height `17/16` on the line over the first hole runs along the equator's radius.** -/
theorem hopfSpace_equator (hc : Θ 1 (holeCoord 0) = 0) {r : ℝ} (hr : 17 / 16 ≤ r) :
    hopfSpace Θ (1 / 2, holePlace 0, r) = (equatorRadius (r - 1), 0, 0) := by
  rw [hopfSpace_eq_shell (show 1 < r by linarith), slabDir_equator hc hr]
  have h := shellRadius_pos (d := ((1, 0, 0) : ℝ × ℝ × ℝ)) (by simp [unitDirs])
    (show 0 ≤ r - 1 by linarith)
  simp [equatorRadius, pressMap_equator h.le]

/-- A radius times directions, followed by a map with a diagonal derivative. -/
theorem hasDerivAt_diag_smul {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ} {R : ℝ → ℝ} {R' : ℝ} {d : ℝ → ℝ × ℝ × ℝ}
    {d' : ℝ × ℝ × ℝ} {x a b : ℝ} (hΦ : HasFDerivAt Φ L (R x • d x))
    (hL : ∀ v, L v = (a * v.1, a * v.2.1, b * v.2.2)) (hR : HasDerivAt R R' x)
    (hd : HasDerivAt d d' x) :
    HasDerivAt (fun t => Φ (R t • d t)) (a * (R x * d'.1 + R' * (d x).1),
      a * (R x * d'.2.1 + R' * (d x).2.1), b * (R x * d'.2.2 + R' * (d x).2.2)) x := by
  refine (HasFDerivAt.comp_hasDerivAt_of_eq x hΦ (hR.fun_smul hd) rfl).congr_deriv ?_
  simp [hL]

/-- A line of directions through an axis in the page, pressed. -/
theorem hasDerivAt_pressedRay {d : ℝ → ℝ × ℝ × ℝ} {d' : ℝ × ℝ × ℝ} {x τ : ℝ} (hτ : 0 ≤ τ)
    (hd : HasDerivAt d d' x) (hu : d x ∈ unitDirs) (h2 : (d x).2.1 = 0)
    (hax : (d x).1 = 0 ∨ (d x).2.2 = 0) :
    ∃ v, HasDerivAt (fun a => pressMap (shellRadius τ (d a) • d a)) v x ∧
      ∃ α > (0 : ℝ), v.2.1 = α * d'.2.1 ∧
        ((d x).2.2 = 0 → ∃ β > (0 : ℝ), v.2.2 = β * d'.2.2) := by
  have he : (d x).1 ^ 2 + (d x).2.1 ^ 2 + (d x).2.2 ^ 2 = 1 := hu
  have hR := shellRadius_pos hu hτ
  have hcone : d x ∈ axisCones := by
    rcases hax with h | h
    · left
      rw [show axisDist (d x) = 0 by simp [axisDist, h, h2], mul_zero]
      refine div_pos (abs_pos.2 fun h0 => ?_) (by positivity)
      norm_num [h, h2, h0] at he
    · right
      rw [h, abs_zero, mul_zero]
      rw [h] at he
      exact Real.sqrt_pos.2 (by linarith)
  have hp : (shellRadius τ (d x) • d x).1 = 0 ∧ (shellRadius τ (d x) • d x).2.1 = 0 ∧
      (shellRadius τ (d x) • d x).2.2 ≠ 0 ∨
      (shellRadius τ (d x) • d x).2.2 = 0 ∧ 0 < axisDist (shellRadius τ (d x) • d x) := by
    rcases hax with h | h
    · refine Or.inl ⟨by simp [h], by simp [h2], ?_⟩
      simp only [Prod.smul_snd, smul_eq_mul]
      refine mul_ne_zero hR.ne' fun h0 => ?_
      norm_num [h, h2, h0] at he
    · refine Or.inr ⟨by simp [h], ?_⟩
      rw [axisDist_smul hR.le]
      rw [h] at he
      exact mul_pos hR (Real.sqrt_pos.2 (by linarith))
  obtain ⟨-, L, a, b, ha, hb, hL, hL'⟩ := contDiffAt_pressMap_axes hp
  have hS : DifferentiableAt ℝ (fun a => shellRadius τ (d a)) x :=
    DifferentiableAt.comp (g := fun q : ℝ × ℝ × ℝ × ℝ => shellRadius q.1 q.2)
      (f := fun a => (τ, d a)) x
      ((contDiffAt_shellRadius (p := (τ, d x)) hcone).differentiableAt (by simp))
      ((differentiableAt_const τ).prodMk hd.differentiableAt)
  refine ⟨_, hasDerivAt_diag_smul (R := fun a => shellRadius τ (d a)) hL hL' hS.hasDerivAt hd,
    a * shellRadius τ (d x), mul_pos ha hR, ?_,
    fun h => ⟨b * shellRadius τ (d x), mul_pos hb hR, ?_⟩⟩
  · simp only [h2, mul_zero, add_zero, mul_assoc]
  · simp only [h, mul_zero, add_zero, mul_assoc]

/-- On the axis the framing leaves the page. -/
theorem hasDerivAt_hopfSpace_axis (hΘ : Manifold.IsSupportedFamily holeSquare Θ) {k : ℕ}
    (hk : k = 1 ∨ k = 2) {r : ℝ} (hr : 17 / 16 ≤ r) :
    ∃ v, HasDerivAt (fun a => hopfSpace Θ (a, holePlace k, r)) v (1 / 2) ∧ v.2.1 < 0 := by
  set x := 2 * (k : ℝ) + smoothStep (1 / 32) (1 / 16) (r - 1) *
    (if k = 1 then bandZero - 2 else bandPole - 4)
  obtain ⟨c, hc, hD⟩ := hasDerivAt_holeDir_vertical x
  have hh : HasDerivAt (fun a : ℝ => (1 / 2 - a) / 2) (-1 / 2 : ℝ) (1 / 2) :=
    ((hasDerivAt_id (1 / 2 : ℝ)).const_sub (1 / 2)).div_const 2
  have hd : HasDerivAt (fun a => slabDir Θ (a, holePlace k, r))
      ((-1 / 2 : ℝ) • (0, c, 0)) (1 / 2) := by
    refine (HasDerivAt.scomp_of_eq (1 / 2 : ℝ) hD hh (by norm_num)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.closedBall_mem_nhds (1 / 2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)]
      with a ha
    rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm] at ha
    rw [slabDir_hole hΘ hk a r ha]
    rfl
  obtain ⟨h1, h2⟩ := slabDir_axis hΘ hr
  obtain ⟨v, hv, α, hα, hv2, -⟩ := hasDerivAt_pressedRay (τ := r - 1) (by linarith) hd
    (slabDir_mem _) (by rcases hk with rfl | rfl; exacts [by rw [h1], by rw [h2]])
    (Or.inl (by rcases hk with rfl | rfl; exacts [by rw [h1], by rw [h2]]))
  refine ⟨v, hv.congr_of_eventuallyEq (Eventually.of_forall fun a =>
    hopfSpace_eq_shell (show 1 < r by linarith)), ?_⟩
  rw [hv2]
  simp
  nlinarith

/-- On the equator's radius the framing is turned as at the last stage of the motion. -/
theorem hasDerivAt_hopfSpace_equator (hΘ : Manifold.IsSupportedFamily holeSquare Θ)
    (hc : Θ 1 (holeCoord 0) = 0) {r : ℝ} (hr : 17 / 16 ≤ r) :
    ∃ v, HasDerivAt (fun a => hopfSpace Θ (a, holePlace 0, r)) v (1 / 2) ∧
      ∃ α > (0 : ℝ), ∃ β > (0 : ℝ),
        v.2.1 = -(α * (fderiv ℝ (Θ 1) (holeCoord 0) Complex.I).im) ∧
          v.2.2 = β * (fderiv ℝ (Θ 1) (holeCoord 0) Complex.I).re := by
  obtain ⟨e, he, hd⟩ := hasDerivAt_slabDir_first hΘ r
  rw [shellTime_of_ge (show 1 / 16 ≤ r - 1 by linarith), hc, fderiv_bandDir_real (y := 0) rfl] at hd
  have h0 := slabDir_equator hc hr
  obtain ⟨v, hv, α, hα, hv2, hv3⟩ := hasDerivAt_pressedRay (τ := r - 1) (by linarith) hd
    (slabDir_mem _) (by rw [h0]) (Or.inr (by rw [h0]))
  obtain ⟨β, hβ, hv3⟩ := hv3 (by rw [h0])
  refine ⟨v, hv.congr_of_eventuallyEq (Eventually.of_forall fun a =>
    hopfSpace_eq_shell (show 1 < r by linarith)),
    α * e * (2 * Real.pi), by positivity, β * e * bandWidth,
    mul_pos (mul_pos hβ he) bandWidth_pos, ?_, ?_⟩
  · rw [hv2]
    simp
    ring
  · rw [hv3]
    simp
    ring

end Axes

end BordismPresentation.ModularFunctor

end
