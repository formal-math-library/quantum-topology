/-
The twist move on the spheres placed at words.
-/
import Canon.TensorCat.ExtendedModularFunctor
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Moves
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.RowMove
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.WordTwist

/-!
# The twist move

The full turn about a hole of a standard sphere, read at the places of a word, is joined to the
motion of the twist of that entry, so its cobordism follows a morphism into the word by the
twist.

## Main results

* `BordismPresentation.ModularFunctor.rowVec_congr`.
* `BordismPresentation.ModularFunctor.map_cylinderMor_twist`.
-/

open scoped ContDiff Topology
open Set Filter Function BordismB BordismB.ParametrizedSurface RibbonGraphB CategoryTheory
  MonoidalCategory TensorCat
open DGGPR DGGPR.Spanning

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- The angle of the turn between the turn of a hole and the end of the motion of a twist. -/
def turnAngle (σ r : ℝ) : ℝ :=
  2 * Real.pi * ((1 - σ) * Surface.Planar.profile (1 / 2) (3 / 5) r +
    σ * Surface.PlanarHalfTwist.cutoff (1 / 16) (1 / 4) (r ^ 2))

theorem turnAngle_of_le {σ r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4) :
    turnAngle σ r = 2 * Real.pi := by
  have h1 : Surface.Planar.profile (1 / 2) (3 / 5) r = 1 := by
    have h2 : (1 : ℝ) ≤ (3 / 5 - r) / (3 / 5 - 1 / 2) :=
      (one_le_div (by norm_num)).2 (by linarith)
    rw [Surface.Planar.profile, min_eq_left h2, max_eq_right zero_le_one]
  rw [turnAngle, h1, Surface.PlanarHalfTwist.cutoff_of_le (by norm_num) (by nlinarith)]
  ring

theorem turnAngle_of_ge {σ r : ℝ} (hr : 3 / 5 ≤ r) : turnAngle σ r = 0 := by
  have h1 : Surface.Planar.profile (1 / 2) (3 / 5) r = 0 := by
    rw [Surface.Planar.profile, max_eq_left]
    exact (min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
  rw [turnAngle, h1, Surface.PlanarHalfTwist.cutoff_of_ge (by norm_num) (by nlinarith)]
  ring

/-- A turn of each circle about the origin by an angle. -/
def spinMap (g : ℝ → ℝ) (z : ℂ) : ℂ :=
  z * Complex.exp ((g ‖z‖ : ℝ) * Complex.I)

theorem norm_spinMap (g : ℝ → ℝ) (z : ℂ) : ‖spinMap g z‖ = ‖z‖ := by
  rw [spinMap, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem spinMap_neg_spinMap (g : ℝ → ℝ) (z : ℂ) :
    spinMap (fun r => -g r) (spinMap g z) = z := by
  show spinMap g z * Complex.exp ((-g ‖spinMap g z‖ : ℝ) * Complex.I) = z
  rw [norm_spinMap, spinMap, mul_assoc, ← Complex.exp_add]
  simp

theorem bijective_spinMap (g : ℝ → ℝ) : Bijective (spinMap g) :=
  bijective_iff_has_inverse.2 ⟨spinMap fun r => -g r, spinMap_neg_spinMap g, fun z => by
    simpa using spinMap_neg_spinMap (fun r => -g r) z⟩

/-- The path from the turn of the hole `k` read at a word to the end of the motion of the
twist. -/
def turnPath (k : ℕ) (σ : ℝ) (w : ℂ) : ℂ :=
  (wordPos k : ℂ) + ⟨((1 - σ) / 4 + σ) * (1 / 2) ^ (k + 1) *
      (spinMap (turnAngle σ) ⟨(w.re - wordPos k) / (((1 - σ) / 4 + σ) * (1 / 2) ^ (k + 1)),
        w.im / (2 - σ)⟩).re,
    (2 - σ) * (spinMap (turnAngle σ) ⟨(w.re - wordPos k) /
      (((1 - σ) / 4 + σ) * (1 / 2) ^ (k + 1)), w.im / (2 - σ)⟩).im⟩

/-- The stretch of the path. -/
theorem turnScale_mem {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    ((1 - σ) / 4 + σ) * (1 / 2) ^ (k + 1) ∈ Icc ((1 / 2 : ℝ) ^ (k + 1) / 4)
      ((1 / 2) ^ (k + 1)) := by
  have h : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity
  obtain ⟨h0, h1⟩ := hσ
  constructor <;> nlinarith

theorem turnPath_eq_self {k : ℕ} {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {w : ℂ}
    (h : spinMap (turnAngle σ) ⟨(w.re - wordPos k) / (((1 - σ) / 4 + σ) * (1 / 2) ^ (k + 1)),
      w.im / (2 - σ)⟩ = ⟨(w.re - wordPos k) / (((1 - σ) / 4 + σ) * (1 / 2) ^ (k + 1)),
      w.im / (2 - σ)⟩) : turnPath k σ w = w := by
  have ha : (0 : ℝ) < ((1 - σ) / 4 + σ) * (1 / 2) ^ (k + 1) :=
    lt_of_lt_of_le (by positivity) (turnScale_mem hσ k).1
  have hb : (2 - σ) ≠ 0 := by linarith [hσ.2]
  rw [turnPath, h]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re]
    rw [mul_div_cancel₀ _ ha.ne']
    ring
  · simp only [Complex.add_im, Complex.ofReal_im]
    rw [mul_div_cancel₀ _ hb]
    ring

theorem bijective_turnPath (k : ℕ) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    Bijective (turnPath k σ) := by
  have ha : (0 : ℝ) < ((1 - σ) / 4 + σ) * (1 / 2) ^ (k + 1) :=
    lt_of_lt_of_le (by positivity) (turnScale_mem hσ k).1
  have hb : (2 - σ) ≠ 0 := by linarith [hσ.2]
  set L := stretch _ _ ha.ne' hb
  have e : turnPath k σ = (fun z => (wordPos k : ℂ) + L z) ∘ spinMap (turnAngle σ) ∘
      fun w => L.symm (w - wordPos k) := by
    funext w
    have hz : L.symm (w - wordPos k) = ⟨(w.re - wordPos k) /
        (((1 - σ) / 4 + σ) * (1 / 2) ^ (k + 1)), w.im / (2 - σ)⟩ := by
      rw [ContinuousLinearEquiv.symm_apply_eq, stretch_apply]
      apply Complex.ext
      · rw [mul_div_cancel₀ _ ha.ne']; simp
      · rw [mul_div_cancel₀ _ hb]; simp
    simp only [Function.comp_apply, hz, L, stretch_apply]
    rfl
  rw [e]
  exact ((AddGroup.addLeft_bijective _).comp L.bijective).comp ((bijective_spinMap _).comp
    (L.symm.bijective.comp (Equiv.subRight (wordPos k : ℂ)).bijective))

theorem continuous_turnPath (k : ℕ) :
    Continuous fun p : unitInterval × ℂ => turnPath k (p.1 : ℝ) p.2 := by
  have ha : ∀ p : unitInterval × ℂ, ((1 - (p.1 : ℝ)) / 4 + p.1) * (1 / 2) ^ (k + 1) ≠ 0 :=
    fun p => (lt_of_lt_of_le (by positivity) (turnScale_mem p.1.2 k).1).ne'
  have hb : ∀ p : unitInterval × ℂ, (2 - (p.1 : ℝ)) ≠ 0 := fun p => by linarith [p.1.2.2]
  have hz : Continuous fun p : unitInterval × ℂ => Complex.equivRealProdCLM.symm
      ((p.2.re - wordPos k) / (((1 - (p.1 : ℝ)) / 4 + p.1) * (1 / 2) ^ (k + 1)),
        p.2.im / (2 - p.1)) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (((by fun_prop : Continuous fun p : unitInterval × ℂ => p.2.re - wordPos k).div
        (by fun_prop) ha).prodMk ((by fun_prop : Continuous fun p : unitInterval × ℂ =>
          p.2.im).div (by fun_prop) hb))
  have hprof : Continuous (Surface.Planar.profile (1 / 2) (3 / 5)) := by
    unfold Surface.Planar.profile
    fun_prop
  have hcut := (Surface.PlanarHalfTwist.contDiff_cutoff (1 / 16) (1 / 4)).continuous
  have hR : Continuous fun p : unitInterval × ℂ => spinMap (turnAngle (p.1 : ℝ))
      (Complex.equivRealProdCLM.symm
      ((p.2.re - wordPos k) / (((1 - (p.1 : ℝ)) / 4 + p.1) * (1 / 2) ^ (k + 1)),
        p.2.im / (2 - p.1))) := by
    simp only [spinMap, turnAngle]
    fun_prop
  have e : ∀ a b : ℝ, Complex.equivRealProdCLM.symm (a, b) = (⟨a, b⟩ : ℂ) := fun a b => by
    apply Complex.ext <;> simp
  have h1 : Continuous fun p : unitInterval × ℂ => ((1 - (p.1 : ℝ)) / 4 + p.1) *
      (1 / 2) ^ (k + 1) * (spinMap (turnAngle (p.1 : ℝ)) (Complex.equivRealProdCLM.symm
        ((p.2.re - wordPos k) / (((1 - (p.1 : ℝ)) / 4 + p.1) * (1 / 2) ^ (k + 1)),
          p.2.im / (2 - p.1)))).re :=
    ((((continuous_const (y := (1 : ℝ))).sub (continuous_subtype_val.comp continuous_fst)).div_const
      4 |>.add (continuous_subtype_val.comp continuous_fst)).mul continuous_const).mul
      (Complex.continuous_re.comp hR)
  have h2 : Continuous fun p : unitInterval × ℂ => (2 - (p.1 : ℝ)) *
      (spinMap (turnAngle (p.1 : ℝ)) (Complex.equivRealProdCLM.symm
        ((p.2.re - wordPos k) / (((1 - (p.1 : ℝ)) / 4 + p.1) * (1 / 2) ^ (k + 1)),
          p.2.im / (2 - p.1)))).im :=
    ((continuous_const (y := (2 : ℝ))).sub (continuous_subtype_val.comp continuous_fst)).mul
      (Complex.continuous_im.comp hR)
  refine ((continuous_const (y := (wordPos k : ℂ))).add
    (Complex.equivRealProdCLM.symm.continuous.comp (h1.prodMk h2))).congr fun p => ?_
  simp [turnPath, e]

/-- The path moves no point far. -/
theorem norm_turnPath_sub_le (k : ℕ) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (w : ℂ) :
    ‖turnPath k σ w - w‖ ≤ 4 := by
  obtain ⟨a, ha_def⟩ : ∃ a, a = ((1 - σ) / 4 + σ) * (1 / 2 : ℝ) ^ (k + 1) := ⟨_, rfl⟩
  have ha : 0 < a := ha_def ▸ lt_of_lt_of_le (by positivity) (turnScale_mem hσ k).1
  have ha1 : a ≤ 1 :=
    ha_def ▸ (turnScale_mem hσ k).2.trans (pow_le_one₀ (by norm_num) (by norm_num))
  set z : ℂ := ⟨(w.re - wordPos k) / a, w.im / (2 - σ)⟩ with hz
  by_cases hfix : 3 / 5 ≤ ‖z‖
  · rw [turnPath_eq_self hσ (by rw [← ha_def, ← hz, spinMap, turnAngle_of_ge hfix]; simp)]
    simp
  · have hz' := not_le.1 hfix
    have hd : ‖spinMap (turnAngle σ) z - z‖ ≤ 6 / 5 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_spinMap]
      linarith
    have e : turnPath k σ w - w = ((a * (spinMap (turnAngle σ) z - z).re : ℝ) : ℂ) +
        (((2 - σ) * (spinMap (turnAngle σ) z - z).im : ℝ) : ℂ) * Complex.I := by
      have hb : (2 - σ) ≠ 0 := by linarith [hσ.2]
      rw [turnPath, ← ha_def, ← hz]
      have hre : a * z.re = w.re - wordPos k := mul_div_cancel₀ _ ha.ne'
      have him : (2 - σ) * z.im = w.im := mul_div_cancel₀ _ hb
      apply Complex.ext <;> simp <;> linarith
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ha,
      abs_of_nonneg (show (0 : ℝ) ≤ 2 - σ by linarith [hσ.2])]
    have h1 := (Complex.abs_re_le_norm (spinMap (turnAngle σ) z - z)).trans hd
    have h2 := (Complex.abs_im_le_norm (spinMap (turnAngle σ) z - z)).trans hd
    nlinarith [hσ.1, abs_nonneg (spinMap (turnAngle σ) z - z).re,
      abs_nonneg (spinMap (turnAngle σ) z - z).im]

/-- Near the places of the word the path rests. -/
theorem eventually_turnPath_eq_self (k i : ℕ) :
    ∀ᶠ w in 𝓝 (wordPos i : ℂ), ∀ σ ∈ Icc (0 : ℝ) 1, turnPath k σ w = w := by
  have hp : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity
  by_cases h : i = k
  · subst h
    filter_upwards [((isOpen_lt (Complex.continuous_re.sub continuous_const).abs
        continuous_const).inter (isOpen_lt Complex.continuous_im.abs continuous_const)).mem_nhds
      (show |(wordPos i : ℂ).re - wordPos i| < (1 / 2) ^ (i + 1) / 64 ∧
        |(wordPos i : ℂ).im| < 1 / 16 by
          simp only [Complex.ofReal_re, Complex.ofReal_im, sub_self, abs_zero]
          constructor <;> positivity)] with w hw σ hσ
    obtain ⟨hw1, hw2⟩ : |w.re - wordPos i| < (1 / 2) ^ (i + 1) / 64 ∧ |w.im| < 1 / 16 := hw
    apply turnPath_eq_self hσ
    set a := ((1 - σ) / 4 + σ) * (1 / 2 : ℝ) ^ (i + 1)
    obtain ⟨ha0, -⟩ := turnScale_mem hσ i
    change _ ≤ a at ha0
    have ha : 0 < a := lt_of_lt_of_le (by positivity) ha0
    have hsmall : ‖(⟨(w.re - wordPos i) / a, w.im / (2 - σ)⟩ : ℂ)‖ ≤ 1 / 4 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have h1 : |(w.re - wordPos i) / a| ≤ 1 / 16 := by
        rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
        linarith
      have h2 : |w.im / (2 - σ)| ≤ 1 / 16 := by
        rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 - σ by linarith [hσ.2]),
          div_le_iff₀ (show (0 : ℝ) < 2 - σ by linarith [hσ.2])]
        nlinarith [hσ.2]
      show |(w.re - wordPos i) / a| + |w.im / (2 - σ)| ≤ 1 / 4
      linarith
    rw [spinMap, turnAngle_of_le (norm_nonneg _) hsmall,
      show (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, mul_one]
  · have h1 := three_quarters_le_abs_wordPos h
    filter_upwards [(isOpen_lt continuous_const
      (Complex.continuous_re.sub continuous_const).abs).mem_nhds
      (show 3 / 5 * (1 / 2 : ℝ) ^ (k + 1) < |(wordPos i : ℂ).re - wordPos k| by
        rw [Complex.ofReal_re]; linarith)] with w hw σ hσ
    replace hw : 3 / 5 * (1 / 2 : ℝ) ^ (k + 1) < |w.re - wordPos k| := hw
    apply turnPath_eq_self hσ
    set a := ((1 - σ) / 4 + σ) * (1 / 2 : ℝ) ^ (k + 1)
    obtain ⟨ha0, ha1⟩ := turnScale_mem hσ k
    change _ ≤ a at ha0
    change a ≤ _ at ha1
    have ha : 0 < a := lt_of_lt_of_le (by positivity) ha0
    have hbig : 3 / 5 ≤ ‖(⟨(w.re - wordPos k) / a, w.im / (2 - σ)⟩ : ℂ)‖ := by
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      show 3 / 5 ≤ |(w.re - wordPos k) / a|
      rw [abs_div, abs_of_pos ha, le_div_iff₀ ha]
      nlinarith
    simp [spinMap, turnAngle_of_ge hbig]

/-- The path starts at the turn read at the word. -/
theorem turnPath_zero {n : ℕ} {k : ℕ} (hk : k < n) (z : ℂ) :
    turnPath k 0 ((wordPlacement n).planeHomeo z) = (wordPlacement n).planeHomeo
      (Surface.Planar.turn (2 * k) (2 * Real.pi) (1 / 2) (3 / 5) z) := by
  set π := wordPlacement n
  set ζ := z - 2 * (k : ℂ) with hζdef
  set T := spinMap (turnAngle 0) ζ with hT
  have hturn : Surface.Planar.turn (2 * k) (2 * Real.pi) (1 / 2) (3 / 5) z = 2 * (k : ℂ) + T := by
    simp [Surface.Planar.turn, hT, spinMap, turnAngle, ← hζdef]
  have hz : z = 2 * (k : ℂ) + ζ := by rw [hζdef]; ring
  have hsl : π.slope k = ((1 - 0) / 4 + 0) * (1 / 2 : ℝ) ^ (k + 1) := by
    show (1 / 2 : ℝ) ^ k / 8 = _
    rw [pow_succ]
    ring
  have hre : ∀ w : ℂ, (2 * (k : ℂ) + w).re - 2 * (k : ℝ) = w.re := fun w => by simp
  rw [hturn]
  by_cases hb : |ζ.re| ≤ 3 / 5
  · have hT' : |T.re| ≤ 3 / 5 := by
      by_cases hn : ‖ζ‖ ≤ 3 / 5
      · exact (Complex.abs_re_le_norm _).trans (by rw [hT, norm_spinMap]; exact hn)
      · have : T = ζ := by simp [hT, spinMap, turnAngle_of_ge (not_le.1 hn).le]
        rwa [this]
    have e1 := π.profile_eq_line_of_abs hk (x := (2 * (k : ℂ) + ζ).re) (by rw [hre]; exact hb)
    have e2 := π.profile_eq_line_of_abs hk (x := (2 * (k : ℂ) + T).re) (by rw [hre]; exact hT')
    rw [hre] at e1 e2
    rw [hz, Placement.planeHomeo_apply, Placement.planeHomeo_apply, e1, e2, turnPath, hsl]
    have ha : (0 : ℝ) < ((1 - 0) / 4 + 0) * (1 / 2) ^ (k + 1) := by positivity
    have hzz : (⟨(π.pos k + ((1 - 0) / 4 + 0) * (1 / 2) ^ (k + 1) * ζ.re - wordPos k) /
        (((1 - 0) / 4 + 0) * (1 / 2) ^ (k + 1)), 2 * (2 * (k : ℂ) + ζ).im / (2 - 0)⟩ : ℂ) = ζ := by
      apply Complex.ext
      · show (wordPos k + _ - wordPos k) / _ = _
        rw [add_sub_cancel_left, mul_div_cancel_left₀ _ ha.ne']
      · simp
    simp only [hzz, ← hT]
    apply Complex.ext <;> simp [π, wordPlacement]
  · have hfix : T = ζ := by
      simp [hT, spinMap, turnAngle_of_ge ((not_le.1 hb).le.trans (Complex.abs_re_le_norm ζ))]
    rw [hfix, ← hz]
    apply turnPath_eq_self (by constructor <;> norm_num)
    have hmono := π.strictMono_profile.monotone
    have hkey : 3 / 5 * π.slope k ≤ |π.profile z.re - π.pos k| := by
      have hs := (π.slope_mem k hk).1
      rcases le_abs.1 (not_le.1 hb).le with h | h
      · have := hmono (show 2 * (k : ℝ) + 3 / 5 ≤ z.re by rw [hz]; simp; linarith)
        rw [π.profile_eq_line_of_abs hk (x := 2 * (k : ℝ) + 3 / 5) (by norm_num)] at this
        exact le_trans (by linarith) (le_abs_self _)
      · have := hmono (show z.re ≤ 2 * (k : ℝ) - 3 / 5 by rw [hz]; simp; linarith)
        rw [π.profile_eq_line_of_abs hk (x := 2 * (k : ℝ) - 3 / 5) (by norm_num)] at this
        exact le_trans (by linarith) (neg_le_abs _)
    rw [spinMap, turnAngle_of_ge ?_]
    · simp
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    show 3 / 5 ≤ |((π.planeHomeo z).re - wordPos k) / _|
    rw [← hsl, abs_div, abs_of_pos (π.slope_mem k hk).1, le_div_iff₀ (π.slope_mem k hk).1,
      Placement.planeHomeo_apply]
    exact hkey

/-- The path ends at the end of the motion. -/
theorem turnPath_one (k : ℕ) (w : ℂ) : turnPath k 1 w = twistMotion k 1 w := by
  rw [twistMotion_apply]
  set D := stretch ((1 / 2 : ℝ) ^ (k + 1)) 1 (by positivity) one_ne_zero with hD
  have hz : D.symm (w - wordPos k) =
      ⟨(w.re - wordPos k) / (((1 - 1) / 4 + 1) * (1 / 2) ^ (k + 1)), w.im / (2 - 1)⟩ := by
    rw [ContinuousLinearEquiv.symm_apply_eq, hD, stretch_apply]
    apply Complex.ext <;> simp <;> first | (norm_num; done) | field_simp
  have hrot : holeTurnMotion 1 (D.symm (w - wordPos k)) =
      spinMap (turnAngle 1) (D.symm (w - wordPos k)) := by
    show Surface.PlanarHalfTwist.rotation 0 _ _ (2 * smoothStep (4 / 9) (5 / 9) 1, _) = _
    rw [smoothStep_of_ge (by norm_num) (by norm_num), mul_one, Surface.PlanarHalfTwist.rotation,
      spinMap, turnAngle, sub_zero, zero_add, mul_comm]
    congr 4
    ring
  rw [hrot, hz, hD, stretch_apply, turnPath]
  norm_num

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [Linear ℂ C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {Th : GraphTheory C}
  {S : ParametrizedSurface} {n : ℕ}

/-- Equal rows give one vector. -/
theorem rowVec_congr (M : CGP.UnitBall.Model) (h : RespectsEval θ Th) (hproj : AllProjective C)
    (π : Placement n) (P : StandardSphere S n) (l : S.index → C)
    {Y Y' : FreeMonoidalCategory (C × Bool)} (e : Y = Y') (hY : RibbonDiagramB.ends Y ≠ [])
    (hY' : RibbonDiagramB.ends Y' ≠ [])
    (hB : (RibbonDiagramB.boundary Y).pts = range fun k : Fin n =>
      ((((1 / 2 : ℝ), π.pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), l (P.order k), true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (hB' : (RibbonDiagramB.boundary Y').pts = range fun k : Fin n =>
      ((((1 / 2 : ℝ), π.pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), l (P.order k), true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (u : 𝟙_ C ⟶ RibbonDiagramB.obj Y) :
    rowVec M h hproj π P l hY hB u =
      rowVec M h hproj π P l hY' hB' (u ≫ eqToHom (congrArg RibbonDiagramB.obj e)) := by
  subst e
  simp

/-- **The twist move** at a word. -/
theorem map_cylinderMor_twist (M : CGP.UnitBall.Model) (hθ : RespectsEval θ Th)
    (hproj : AllProjective C) (P : StandardSphere S n) (A : List C) (V : C) (B : List C)
    (f : Morphism S S) {h : S.surface.carrier ≃ₜ S.surface.carrier} (hf : f.IsRepresentedBy h)
    (hw : f.weight = 0) (ht : P.IsTurnAt A.length h) (l : S.index → C) (hn : n ≠ 0)
    (hs : (List.ofFn fun k => l (f.perm (P.order k))) = A ++ V :: B)
    (htl : A ++ V :: B = List.ofFn fun k => l (P.order k))
    (u : 𝟙_ C ⟶ tensorWord (List.ofFn fun k => l (f.perm (P.order k)))) :
    Th.functor.map (cylinderMor (wordModel P) (wordModel P) f l)
        (wordVec P (fun i => l (f.perm i)) M hθ hproj hn u) =
      wordVec P l M hθ hproj hn (u ≫ eqToHom (congrArg tensorWord hs) ≫ twistAt θ A V B ≫
        eqToHom (congrArg tensorWord htl)) := by
  have hlen : A.length < n := by
    have := congrArg List.length htl
    simp at this
    omega
  set Y := wordRow (A ++ V :: B)
  have eY : wordRow (List.ofFn fun k => l (f.perm (P.order k))) = Y := congrArg wordRow hs
  have eY' : Y = wordRow (List.ofFn fun k => l (P.order k)) := congrArg wordRow htl
  have hY : RibbonDiagramB.ends Y ≠ [] := ends_wordRow_ne_nil (by simp)
  have hB : (RibbonDiagramB.boundary Y).pts = range fun k : Fin n =>
      ((((1 / 2 : ℝ), (wordPlacement n).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)),
        l (f.perm (P.order k)), true) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) := by
    rw [← eY]
    exact boundary_wordRow_ofFn P fun i => l (f.perm i)
  have hB' : (RibbonDiagramB.boundary Y).pts = range fun k : Fin n =>
      ((((1 / 2 : ℝ), (wordPlacement n).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)),
        l (P.order k), true) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) := by
    rw [eY']
    exact boundary_wordRow_ofFn P l
  have key := map_cylinderMor_rowVec M hθ hproj (wordPlacement n) (wordPlacement n) P P f hf hw
    (twistMotion A.length) (represents_sphereDiffeo _ _ P P (h := ⟨h, hf.fst⟩)
      (e := fun z => Surface.Planar.turn (2 * A.length) (2 * Real.pi) (1 / 2) (3 / 5) z) ht
      (twistMotion A.length) (fun σ w => turnPath A.length (σ : ℝ) w) (continuous_turnPath _)
      (fun σ => bijective_turnPath _ σ.2) (R := 4) (fun σ w => norm_turnPath_sub_le _ σ.2 w)
      (fun z => turnPath_zero hlen z) (fun w => turnPath_one _ w)
      fun i _ => (eventually_turnPath_eq_self A.length i).mono fun w hw σ => by
        rw [hw _ σ.2, hw _ (0 : unitInterval).2])
    hY hY l hB hB' (twistExpr A V B) (figure_twistExpr A V B)
    (u ≫ eqToHom (congrArg tensorWord hs) ≫ eqToHom (obj_wordRow _).symm)
  rw [eval_twistExpr] at key
  refine Eq.trans ?_ (key.trans ?_)
  · refine congrArg (Th.functor.map _) ?_
    show rowVec M hθ hproj _ P _ _ _ (u ≫ eqToHom _) = _
    rw [rowVec_congr M hθ hproj _ P (fun i => l (f.perm i)) eY _ hY _ hB]
    congr 1
    simp
  · rw [rowVec_congr M hθ hproj _ P l eY' hY (ends_wordRow_ne_nil (ofFn_order_ne_nil P l hn))
      hB' (boundary_wordRow_ofFn P l)]
    show rowVec M hθ hproj _ P _ _ _ _ = rowVec M hθ hproj _ P _ _ _ (_ ≫ eqToHom _)
    congr 1
    simp

end BordismPresentation.ModularFunctor

end
