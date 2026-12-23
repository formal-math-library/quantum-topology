import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.NetEnds
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.StraightEnds

/-!
# The ends of the arcs of the net are radial

An arc of the net starts or ends on the square, or at one of the small spheres along a radius of
the shell, or at the large sphere along a radius of space.

## Main results

* `Canon.PantsShell.netArc_ends`
-/

noncomputable section

open Set Filter Function Complex
open scoped ContDiff Topology ComplexConjugate

namespace Canon.PantsShell

open Bordism (endTime)
open RoundPants (slice)

theorem planePos_eq_smul (u w w' : ℝ) :
    planePos u w' = Real.exp (w' - w) • planePos u w := by
  rw [planePos, planePos, Complex.real_smul, ← mul_assoc, ← ofReal_mul, ← Real.exp_add,
    sub_add_cancel]

/-- A lane followed by the height `g` is a ray, followed by the ratio of the exponentials. -/
private theorem ray_of_height {i : Fin 6} {b : Fin 2} {c : ℝ} {g : ℝ → ℝ} {d : ℝ}
    (hg : ContDiff ℝ ∞ g) (hd : HasDerivAt g d 0)
    (hev : ∀ᶠ u in 𝓝 (0 : ℝ), shellArc i (endTime b u) = planePos c (g u)) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f 0 = 1 ∧ deriv f 0 = d ∧
      ∀ᶠ u in 𝓝 (0 : ℝ), shellArc i (endTime b u) = f u • shellArc i (b : ℕ) := by
  refine ⟨fun u ↦ Real.exp (g u - g 0), (hg.sub contDiff_const).exp, by simp,
    ((hd.sub_const (g 0)).exp.congr_deriv (by simp)).deriv, ?_⟩
  have h0 := hev.self_of_nhds
  rw [Bordism.endTime_zero] at h0
  filter_upwards [hev] with u hu
  rw [hu, h0, ← planePos_eq_smul]

/-- The outer arc leaves the right sphere along a ray. -/
private theorem rightOuter_eq_smul {t : ℝ} (ht : t ≤ 1 / 4) :
    rightOuter t = (outerHeight t / outerHeight 0) • rightOuter 0 := by
  have h0 : outerHeight 0 ≠ 0 := (show (0 : ℝ) < outerHeight 0 by
    linarith [(outerHeight_bounds 0).1]).ne'
  have hb : bend 0 = 0 := bend_of_le (by norm_num)
  apply Complex.ext <;> simp [rightOuter, bend_of_le ht, hb] <;> field_simp

/-- The outer arc meets the large sphere along a radius of space. -/
private theorem netArc_two_eq_smul {t : ℝ} (ht : 3 / 4 ≤ t) :
    netArc 2 t = (5 / 12 * (netArc 2 t).im) • (⟨16 / 5, 12 / 5⟩ : ℂ) := by
  have hR : √(25 / 9 - (outerHeight t - 4 / 3) ^ 2) ^ 2 = 25 / 9 - (outerHeight t - 4 / 3) ^ 2 :=
    Real.sq_sqrt (radicand_pos t).le
  have hre : (rightOuter t).re = -√(25 / 9 - (outerHeight t - 4 / 3) ^ 2) := by
    simp [rightOuter, bend_of_ge ht]
  have hd : normSq (rightOuter t + 1) ≠ 0 := fun e ↦
    (im_rightOuter_pos t).ne' (by simpa using congrArg Complex.im (normSq_eq_zero.1 e))
  have key : 3 * (netArc 2 t).re = 4 * (netArc 2 t).im := by
    show 3 * (√3 * (rightOuter t - 1) / (rightOuter t + 1)).re =
      4 * (√3 * (rightOuter t - 1) / (rightOuter t + 1)).im
    simp only [div_re, div_im, mul_re, mul_im, sub_re, sub_im, add_re, add_im, one_re, one_im,
      ofReal_re, ofReal_im, im_rightOuter, hre]
    generalize √(25 / 9 - (outerHeight t - 4 / 3) ^ 2) = R at hR ⊢
    field_simp
    linear_combination (3 * √3) * hR
  apply Complex.ext <;> simp <;> linarith

private theorem outer_two_one : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f 0 = 1 ∧ deriv f 0 < 0 ∧
    ∀ᶠ u in 𝓝 (0 : ℝ), netArc 2 (1 - u) = f u • netArc 2 1 := by
  obtain ⟨a, ha, hda⟩ := deriv_netArc_outer.2
  have h := ((contDiff_netArc (i := 2) (by decide)).differentiable (by simp) (1 - 0)).hasDerivAt
  have hf : HasDerivAt (fun u : ℝ ↦ 5 / 12 * (netArc 2 (1 - u)).im) _ 0 :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (h.scomp 0 ((hasDerivAt_id' (0 : ℝ)).const_sub 1))).const_mul (5 / 12)
  refine ⟨fun u ↦ 5 / 12 * (netArc 2 (1 - u)).im, contDiff_const.mul (Complex.imCLM.contDiff.comp
    ((contDiff_netArc (by decide)).comp (contDiff_const.sub contDiff_id))),
    by norm_num [netArc_outer_end.2], ?_, ?_⟩
  · rw [hf.deriv, sub_zero, hda]
    simp
    linarith
  · filter_upwards [eventually_le_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with u hu
    rw [netArc_outer_end.2]
    exact netArc_two_eq_smul (by linarith)

/-- An end of an arc is on the square, or radial in the shell at a small sphere, or radial in
space at the large one. -/
theorem netArc_ends {i : Fin 6} (hi : i ≠ 3) (b : Fin 2) :
    netArc i (b : ℕ) ∈ slice ∨
    (‖netArc i (b : ℕ)‖ ≠ 4 ∧ ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f 0 = 1 ∧
      (netArc i (b : ℕ)).re * deriv f 0 < 0 ∧
      ∀ᶠ u in 𝓝 (0 : ℝ), shellArc i (endTime b u) = f u • shellArc i (b : ℕ)) ∨
    ‖netArc i (b : ℕ)‖ = 4 ∧ ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f 0 = 1 ∧ deriv f 0 < 0 ∧
      ∀ᶠ u in 𝓝 (0 : ℝ), netArc i (endTime b u) = f u • netArc i (b : ℕ) := by
  obtain ⟨⟨m₀, m₁⟩, l₁, r₁⟩ := netArc_lane_end
  obtain ⟨o₀, o₁⟩ := netArc_outer_end
  have hH := sphereHeight_mem.1
  have hn : ∀ q : ℂ, normSq q < 16 → ‖q‖ ≠ 4 := fun q hq e ↦ by
    rw [← Complex.sq_norm, e] at hq; norm_num at hq
  have hn4 : ∀ q : ℂ, normSq q = 16 → ‖q‖ = 4 := fun q hq ↦ by
    rw [Complex.norm_def, hq, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsmall : ∀ᶠ u in 𝓝 (0 : ℝ), u ≤ 1 / 12 :=
    eventually_le_nhds (show (0 : ℝ) < 1 / 12 by norm_num)
  obtain ⟨h, hneg, hh⟩ := exists_hasDerivAt_outerHeight (left_mem_Icc.2 (zero_le_one' ℝ))
  have hH0 : 0 < outerHeight 0 := by linarith [(outerHeight_bounds 0).1]
  have hlin : ∀ c d : ℝ, HasDerivAt (fun u : ℝ ↦ c + d * u) d 0 := fun c d ↦
    (((hasDerivAt_id' (0 : ℝ)).const_mul d).const_add c).congr_deriv (mul_one d)
  obtain rfl | rfl | rfl | rfl | rfl | rfl := RoundPants.fin_six i <;> fin_cases b <;>
    simp only [Fin.mk_one, Fin.zero_eta, Nat.cast_zero, Nat.cast_one, ne_eq] at hi ⊢
  · -- the left outer arc at the large sphere
    obtain ⟨f, hf, f0, hfd, hev⟩ := outer_two_one
    refine .inr (.inr ⟨hn4 _ ?_, f, hf, f0, hfd, ?_⟩)
    · rw [netArc_zero_eq, sub_zero, o₁]; norm_num [normSq_apply]
    filter_upwards [hev] with u hu
    rw [show endTime 0 u = u from if_pos rfl, netArc_zero_eq, netArc_zero_eq, hu, sub_zero,
      Complex.real_smul, map_mul, conj_ofReal, ← Complex.real_smul, smul_neg]
  · -- the left outer arc at the left sphere
    refine .inr (.inl ⟨hn _ ?_, fun u ↦ outerHeight 0 / outerHeight u,
      contDiff_const.div contDiff_outerHeight fun u ↦ ?_, div_self hH0.ne', ?_, ?_⟩)
    · rw [netArc_zero_eq, sub_self, o₀]; norm_num [normSq_apply]
    · exact (by linarith [(outerHeight_bounds u).1] : 0 < outerHeight u).ne'
    · rw [netArc_zero_eq, sub_self, o₀,
        (show HasDerivAt (fun u ↦ outerHeight 0 / outerHeight u) _ 0 from
          (hasDerivAt_const (0 : ℝ) (outerHeight 0)).div hh hH0.ne').deriv]
      simp only [zero_mul, zero_sub, neg_re, conj_re]
      have : 0 < -(outerHeight 0 * h) / outerHeight 0 ^ 2 :=
        div_pos (neg_pos.2 (mul_neg_of_pos_of_neg hH0 hneg)) (pow_pos hH0 2)
      nlinarith
    filter_upwards [hsmall] with u hu
    rw [show endTime 1 u = 1 - u from if_neg (by decide), shellArc_zero_apply, shellArc_zero_apply,
      sub_sub_cancel, sub_self, rightOuter_eq_smul (by linarith), Complex.real_smul, map_mul,
      conj_ofReal, mul_inv, Complex.real_smul]
    push_cast
    rw [inv_div]
  · obtain ⟨f, hf, f0, hfd, hev⟩ := ray_of_height (i := 1) (b := 0) (c := middleLane)
      (g := fun u ↦ -sphereHeight + 2 * sphereHeight * u) (by fun_prop) (hlin _ _)
      (.of_forall fun u ↦ rfl)
    refine .inr (.inl ⟨hn _ ?_, f, hf, f0, ?_, by simpa using hev⟩) <;> rw [m₀]
    · norm_num [normSq_apply]
    · rw [hfd]; norm_num; linarith
  · obtain ⟨f, hf, f0, hfd, hev⟩ := ray_of_height (i := 1) (b := 1) (c := middleLane)
      (g := fun u ↦ sphereHeight + -(2 * sphereHeight) * u) (by fun_prop) (hlin _ _)
      (.of_forall fun u ↦ by
        show planePos middleLane (-sphereHeight + 2 * sphereHeight * (1 - u)) = _
        congr 1; ring)
    refine .inr (.inl ⟨hn _ ?_, f, hf, f0, ?_, by simpa using hev⟩) <;> rw [m₁]
    · norm_num [normSq_apply]
    · rw [hfd]; norm_num; linarith
  · -- the right outer arc at the right sphere
    refine .inr (.inl ⟨hn _ ?_, fun u ↦ outerHeight u / outerHeight 0,
      contDiff_outerHeight.div_const _, div_self hH0.ne', ?_, ?_⟩)
    · rw [o₀]; norm_num [normSq_apply]
    · rw [o₀, (hh.div_const _).deriv]
      have := div_neg_of_neg_of_pos hneg hH0
      nlinarith
    filter_upwards [hsmall] with u hu
    rw [show endTime 0 u = u from if_pos rfl]
    exact rightOuter_eq_smul (by linarith)
  · obtain ⟨f, hf, f0, hfd, hev⟩ := outer_two_one
    refine .inr (.inr ⟨hn4 _ ?_, f, hf, f0, hfd, ?_⟩)
    · rw [o₁]; norm_num [normSq_apply]
    filter_upwards [hev] with u hu
    rw [show endTime 1 u = 1 - u from if_neg (by decide)]
    exact hu
  · exact absurd trivial hi
  · exact absurd trivial hi
  · refine .inl (mem_slice_of_lane (u := leftLane 0) (w := leftHeight 0) ?_ ?_)
    · rw [leftLane_zero]; norm_num
    · rw [leftHeight]; constructor <;> linarith
  · obtain ⟨f, hf, f0, hfd, hev⟩ := ray_of_height (i := 4) (b := 1) (c := legLane)
      (g := fun u ↦ leftHeight (1 - u)) (by unfold leftHeight; fun_prop)
      ((hasDerivAt_leftHeight (1 - 0)).scomp 0 ((hasDerivAt_id' (0 : ℝ)).const_sub 1)) (by
        filter_upwards [hsmall] with u hu
        rw [show endTime 1 u = 1 - u from if_neg (by decide)]
        show planePos (leftLane (1 - u)) (leftHeight (1 - u)) = _
        congr 1
        rw [leftLane, Real.smoothTransition.one_of_one_le (by linarith),
          Real.smoothTransition.one_of_one_le (by linarith)]
        ring)
    refine .inr (.inl ⟨hn _ ?_, f, hf, f0, ?_, by simpa using hev⟩) <;> rw [l₁]
    · norm_num [normSq_apply]
    · rw [hfd]; simp; linarith
  · refine .inl (mem_slice_of_lane (u := 9 / 5 + (legLane - 9 / 5) * bend 0)
      (w := -1 / 10 + (sphereHeight + 1 / 10) * 0) ?_ ?_)
    · rw [bend_of_le (by norm_num)]; norm_num
    · constructor <;> linarith
  · obtain ⟨f, hf, f0, hfd, hev⟩ := ray_of_height (i := 5) (b := 1) (c := legLane)
      (g := fun u ↦ sphereHeight + -(sphereHeight + 1 / 10) * u) (by fun_prop) (hlin _ _) (by
        filter_upwards [hsmall] with u hu
        rw [show endTime 1 u = 1 - u from if_neg (by decide)]
        show planePos (9 / 5 + (legLane - 9 / 5) * bend (1 - u))
          (-1 / 10 + (sphereHeight + 1 / 10) * (1 - u)) = _
        congr 1
        · rw [bend_of_ge (by linarith)]; ring
        · ring)
    refine .inr (.inl ⟨hn _ ?_, f, hf, f0, ?_, by simpa using hev⟩) <;> rw [r₁]
    · norm_num [normSq_apply]
    · rw [hfd]; norm_num; linarith

end Canon.PantsShell

end
