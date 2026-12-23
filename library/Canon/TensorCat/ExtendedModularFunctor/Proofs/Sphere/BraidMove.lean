/-
The braiding move on the spheres placed at words.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Model.Change
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Crossing
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.TwistMove
import Canon.Lemmas.Surface.HalfTwistModel

/-!
# The braiding move

The half twist about two neighbouring holes, read at the places of a word with the two entries
bracketed together, is joined to the motion of their crossing.  Between two changes of placement
its cobordism follows a morphism into the word by the braiding.

## Main results

* `BordismPresentation.ModularFunctor.represents_crossMotion`.
* `BordismPresentation.ModularFunctor.map_cylinderMor_crossing`: at a pair.
* `BordismPresentation.ModularFunctor.map_cylinderMor_braiding`: at a word.
-/

open scoped ContDiff Topology
open Set Filter Function BordismB BordismB.ParametrizedSurface RibbonGraphB CategoryTheory
  MonoidalCategory TensorCat
open DGGPR DGGPR.Spanning

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- The angle of the turns back about the two points. -/
def innerAngle (σ r : ℝ) : ℝ :=
  -(Real.pi * ((1 - σ) * Surface.Planar.profile (1 / 2) (3 / 5) r +
    σ * Surface.PlanarHalfTwist.cutoff (1 / 16) (81 / 400) (r ^ 2)))

/-- The angle of the turn of the axis. -/
def outerAngle (σ r : ℝ) : ℝ :=
  Real.pi * ((1 - σ) * Surface.Planar.profile (8 / 5) 2 r +
    σ * Surface.PlanarHalfTwist.cutoff (9 / 4) 4 (r ^ 2))

theorem innerAngle_of_le {σ r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4) :
    innerAngle σ r = -Real.pi := by
  rw [innerAngle, Surface.Planar.profile_eq_one (by norm_num) (by linarith),
    Surface.PlanarHalfTwist.cutoff_of_le (by norm_num) (by nlinarith)]
  ring

theorem innerAngle_of_ge {σ r : ℝ} (hr : 3 / 5 ≤ r) : innerAngle σ r = 0 := by
  rw [innerAngle, Surface.Planar.profile_eq_zero (by norm_num) hr,
    Surface.PlanarHalfTwist.cutoff_of_ge (by norm_num) (by nlinarith)]
  ring

theorem outerAngle_of_le {σ r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 3 / 2) :
    outerAngle σ r = Real.pi := by
  rw [outerAngle, Surface.Planar.profile_eq_one (by norm_num) (by linarith),
    Surface.PlanarHalfTwist.cutoff_of_le (by norm_num) (by nlinarith)]
  ring

theorem outerAngle_of_ge {σ r : ℝ} (hr : 2 ≤ r) : outerAngle σ r = 0 := by
  rw [outerAngle, Surface.Planar.profile_eq_zero (by norm_num) hr,
    Surface.PlanarHalfTwist.cutoff_of_ge (by norm_num) (by nlinarith)]
  ring

/-- A turn of each circle about `c` by an angle. -/
def spinAbout (c : ℂ) (g : ℝ → ℝ) (z : ℂ) : ℂ :=
  c + spinMap g (z - c)

theorem bijective_spinAbout (c : ℂ) (g : ℝ → ℝ) : Bijective (spinAbout c g) :=
  (AddGroup.addLeft_bijective c).comp ((bijective_spinMap g).comp (Equiv.subRight c).bijective)

theorem spinAbout_of_eq_zero {c z : ℂ} {g : ℝ → ℝ} (h : g ‖z - c‖ = 0) : spinAbout c g z = z := by
  simp [spinAbout, spinMap, h]

/-- The turns between the half twist and the end of the motion of a crossing. -/
def crossSpin (σ : ℝ) (z : ℂ) : ℂ :=
  spinAbout 0 (outerAngle σ) (spinAbout (-1) (innerAngle σ) (spinAbout 1 (innerAngle σ) z))

theorem bijective_crossSpin (σ : ℝ) : Bijective (crossSpin σ) :=
  (bijective_spinAbout _ _).comp ((bijective_spinAbout _ _).comp (bijective_spinAbout _ _))

theorem crossSpin_of_le_norm (σ : ℝ) {z : ℂ} (h : 2 ≤ ‖z‖) : crossSpin σ z = z := by
  have hc : ∀ c : ℂ, ‖c‖ = 1 → spinAbout c (innerAngle σ) z = z := fun c hc =>
    spinAbout_of_eq_zero (innerAngle_of_ge (by linarith [norm_sub_norm_le z c]))
  rw [crossSpin, hc 1 norm_one, hc (-1) (by rw [norm_neg, norm_one]),
    spinAbout_of_eq_zero (outerAngle_of_ge (by rwa [sub_zero]))]

theorem norm_crossSpin_lt (σ : ℝ) {z : ℂ} (h : ‖z‖ < 2) : ‖crossSpin σ z‖ < 2 := by
  by_contra hc
  have e : crossSpin σ z = z :=
    (bijective_crossSpin σ).1 (crossSpin_of_le_norm σ (not_lt.1 hc))
  rw [e] at hc
  exact hc h

/-- Near the two points the turns are one translation. -/
theorem crossSpin_of_near (σ : ℝ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {z : ℂ}
    (h : ‖z - ε‖ ≤ 1 / 8) : crossSpin σ z = z - 2 * ε := by
  have hnε : ‖(ε : ℂ)‖ = 1 := by rcases hε with rfl | rfl <;> simp
  set z' := 2 * (ε : ℂ) - z with hz'
  have hz'ε : ‖z' - ε‖ ≤ 1 / 8 := by
    rw [hz', show 2 * (ε : ℂ) - z - ε = -(z - ε) by ring, norm_neg]
    exact h
  have hrot : spinAbout (ε : ℂ) (innerAngle σ) z = z' := by
    rw [spinAbout, spinMap, innerAngle_of_le (norm_nonneg _) (by linarith), Complex.ofReal_neg,
      neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, hz']
    ring
  have hoff : ∀ {w : ℂ}, ‖w - ε‖ ≤ 1 / 8 → spinAbout (-(ε : ℂ)) (innerAngle σ) w = w :=
    fun {w} hw => spinAbout_of_eq_zero (innerAngle_of_ge (by
      have h' := norm_sub_norm_le ((2 : ℂ) * ε) (-(w - (ε : ℂ)))
      rw [norm_mul, hnε, norm_neg,
        show (2 : ℂ) * ε - -(w - ε) = w - -(ε : ℂ) by ring] at h'
      norm_num at h'
      rw [sub_neg_eq_add]
      linarith))
  have hin : spinAbout (-1) (innerAngle σ) (spinAbout 1 (innerAngle σ) z) = z' := by
    rcases hε with rfl | rfl
    · rw [show spinAbout 1 (innerAngle σ) z = z' by simpa using hrot]
      simpa using hoff hz'ε
    · rw [show spinAbout 1 (innerAngle σ) z = z by simpa using hoff h]
      simpa using hrot
  rw [crossSpin, hin, spinAbout, spinMap, sub_zero, zero_add,
    outerAngle_of_le (norm_nonneg _) (by linarith [norm_le_norm_sub_add z' (ε : ℂ)]),
    Complex.exp_pi_mul_I, hz']
  ring

/-- The turns start at the half twist. -/
theorem crossSpin_zero (z : ℂ) : crossSpin 0 z = Surface.Planar.halfTwist z := by
  simp [crossSpin, Surface.Planar.halfTwist, Surface.Planar.turn, spinAbout, spinMap, innerAngle,
    outerAngle, Function.comp_apply]

/-- They end at the end of the motion of a crossing. -/
theorem crossSpin_one (z : ℂ) : crossSpin 1 z = crossBase 1 z := by
  have hs : ∀ v, crossScale 1 v = v := fun v => by
    show radialScale (9 / 10 * ‖crossPoint 1‖) (shrinkMotion.symm 1 v) = v
    rw [crossPoint_of_ge (by norm_num), norm_neg, norm_one, mul_one, ← shrinkMotion_one]
    exact shrinkMotion.right_inv 1 v
  have hπ : crossAngle 1 / Real.pi = 1 := by
    rw [crossAngle_of_ge (by norm_num), div_self Real.pi_ne_zero]
  have hC : ∀ c v, crossCounter c 1 v = spinAbout c (innerAngle 1) v := fun c v => by
    rw [crossCounter, rotMotion_apply, hπ, Surface.PlanarHalfTwist.rotation, spinAbout, spinMap,
      innerAngle, mul_comm (v - c)]
    simp
  have hT : ∀ v, crossTurn 1 v = spinAbout 0 (outerAngle 1) v := fun v => by
    rw [crossTurn, rotMotion_apply, hπ, Surface.PlanarHalfTwist.rotation, spinAbout, spinMap,
      outerAngle, mul_comm (v - 0)]
    simp
  rw [crossBase_apply, hs, hT, hC, hC]
  rfl

/-- The coordinates of the pair at `k` in the path. -/
def crossingCoord (k : ℕ) (σ : ℝ) (w : ℂ) : ℂ :=
  ⟨(w.re - wordPos k) / pairScale k, w.im / (2 - σ)⟩

/-- The point with given coordinates. -/
def crossingPoint (k : ℕ) (σ : ℝ) (z : ℂ) : ℂ :=
  (wordPos k : ℂ) + ⟨pairScale k * z.re, (2 - σ) * z.im⟩

theorem crossingPoint_crossingCoord (k : ℕ) {σ : ℝ} (hσ : σ ≤ 1) (w : ℂ) :
    crossingPoint k σ (crossingCoord k σ w) = w := by
  have hb : (2 - σ) ≠ 0 := by linarith
  apply Complex.ext
  · simp [crossingPoint, crossingCoord, mul_div_cancel₀ _ (pairScale_pos k).ne']
  · simp [crossingPoint, crossingCoord, mul_div_cancel₀ _ hb]

theorem crossingCoord_crossingPoint (k : ℕ) {σ : ℝ} (hσ : σ ≤ 1) (z : ℂ) :
    crossingCoord k σ (crossingPoint k σ z) = z := by
  have hb : (2 - σ) ≠ 0 := by linarith
  apply Complex.ext
  · simp [crossingPoint, crossingCoord, (pairScale_pos k).ne']
  · simp [crossingPoint, crossingCoord, hb]

/-- The path from the half twist read at a pair to the end of the motion of the crossing. -/
def crossPath (k : ℕ) (σ : ℝ) (w : ℂ) : ℂ :=
  crossingPoint k σ (crossSpin σ (crossingCoord k σ w))

theorem bijective_crossPath (k : ℕ) {σ : ℝ} (hσ : σ ≤ 1) : Bijective (crossPath k σ) := by
  have h1 : Bijective (crossingPoint k σ) :=
    bijective_iff_has_inverse.2 ⟨crossingCoord k σ, crossingCoord_crossingPoint k hσ,
      crossingPoint_crossingCoord k hσ⟩
  have h2 : Bijective (crossingCoord k σ) :=
    bijective_iff_has_inverse.2 ⟨crossingPoint k σ, crossingPoint_crossingCoord k hσ,
      crossingCoord_crossingPoint k hσ⟩
  exact h1.comp ((bijective_crossSpin σ).comp h2)

theorem crossPath_eq_self {k : ℕ} {σ : ℝ} (hσ : σ ≤ 1) {w : ℂ}
    (h : 2 ≤ ‖crossingCoord k σ w‖) : crossPath k σ w = w := by
  rw [crossPath, crossSpin_of_le_norm σ h, crossingPoint_crossingCoord k hσ]

theorem two_le_norm_crossingCoord {k : ℕ} (σ : ℝ) {w : ℂ}
    (h : 2 * pairScale k ≤ |w.re - wordPos k|) : 2 ≤ ‖crossingCoord k σ w‖ := by
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  show 2 ≤ |(w.re - wordPos k) / pairScale k|
  rwa [abs_div, abs_of_pos (pairScale_pos k), le_div_iff₀ (pairScale_pos k)]

theorem continuous_crossPath (k : ℕ) :
    Continuous fun p : unitInterval × ℂ => crossPath k (p.1 : ℝ) p.2 := by
  have hb : ∀ p : unitInterval × ℂ, (2 - (p.1 : ℝ)) ≠ 0 := fun p => by linarith [p.1.2.2]
  have hz : Continuous fun p : unitInterval × ℂ => crossingCoord k (p.1 : ℝ) p.2 :=
    (Complex.equivRealProdCLM.symm.continuous.comp
      (((by fun_prop : Continuous fun p : unitInterval × ℂ => p.2.re - wordPos k).div_const
        (pairScale k)).prodMk ((by fun_prop : Continuous fun p : unitInterval × ℂ =>
          p.2.im).div (by fun_prop) hb))).congr fun p => by
      apply Complex.ext <;> simp [crossingCoord]
  have hp1 : Continuous (Surface.Planar.profile (1 / 2) (3 / 5)) := by
    unfold Surface.Planar.profile
    fun_prop
  have hp2 : Continuous (Surface.Planar.profile (8 / 5) 2) := by
    unfold Surface.Planar.profile
    fun_prop
  have hc1 := (Surface.PlanarHalfTwist.contDiff_cutoff (1 / 16) (81 / 400)).continuous
  have hc2 := (Surface.PlanarHalfTwist.contDiff_cutoff (9 / 4) 4).continuous
  have hR : Continuous fun p : unitInterval × ℂ =>
      crossSpin (p.1 : ℝ) (crossingCoord k (p.1 : ℝ) p.2) := by
    simp only [crossSpin, spinAbout, spinMap, innerAngle, outerAngle]
    fun_prop
  have h2 : Continuous fun p : unitInterval × ℂ =>
      (2 - (p.1 : ℝ)) * (crossSpin (p.1 : ℝ) (crossingCoord k (p.1 : ℝ) p.2)).im :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (Complex.continuous_im.comp hR)
  exact ((continuous_const (y := (wordPos k : ℂ))).add
    (Complex.equivRealProdCLM.symm.continuous.comp
      (((continuous_const (y := pairScale k)).mul (Complex.continuous_re.comp hR)).prodMk
        h2))).congr fun p => by
    apply Complex.ext <;> simp [crossPath, crossingPoint]

/-- The path moves no point far. -/
theorem norm_crossPath_sub_le (k : ℕ) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (w : ℂ) :
    ‖crossPath k σ w - w‖ ≤ 16 := by
  by_cases h : 2 ≤ ‖crossingCoord k σ w‖
  · rw [crossPath_eq_self hσ.2 h]
    simp
  · have hz := not_le.1 h
    have hk : pairScale k ≤ 1 := by
      have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [pairScale]
      linarith
    have hb : ∀ z : ℂ, ‖z‖ < 2 → ‖(⟨pairScale k * z.re, (2 - σ) * z.im⟩ : ℂ)‖ ≤ 8 := fun z hz' => by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      show |pairScale k * z.re| + |(2 - σ) * z.im| ≤ 8
      rw [abs_mul, abs_mul, abs_of_pos (pairScale_pos k),
        abs_of_nonneg (show (0 : ℝ) ≤ 2 - σ by linarith [hσ.2])]
      have h1 := (Complex.abs_re_le_norm z).trans hz'.le
      have h2 := (Complex.abs_im_le_norm z).trans hz'.le
      nlinarith [hσ.1, abs_nonneg z.re, abs_nonneg z.im, (pairScale_pos k).le]
    conv_lhs => arg 1; arg 2; rw [← crossingPoint_crossingCoord k hσ.2 w]
    rw [crossPath, crossingPoint, crossingPoint, add_sub_add_left_eq_sub]
    refine (norm_sub_le _ _).trans ?_
    linarith [hb _ (norm_crossSpin_lt σ hz), hb _ hz]

/-- Near the places of the row with a pair the path does not depend on the time. -/
theorem eventually_crossPath_eq_zero (k i : ℕ) :
    ∀ᶠ w in 𝓝 (pairPos k i : ℂ), ∀ σ ∈ Icc (0 : ℝ) 1, crossPath k σ w = crossPath k 0 w := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hs := pairScale_pos k
  have key : (∃ j, j ≠ k ∧ pairPos k i = wordPos j) ∨
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ pairPos k i = wordPos k + ε * pairScale k := by
    rcases lt_trichotomy i k with h | rfl | h
    · exact Or.inl ⟨i, h.ne, pairPos_of_lt h⟩
    · exact Or.inr ⟨-1, Or.inr rfl, by rw [pairPos_left, pairScale]; ring⟩
    · rcases Nat.eq_or_lt_of_le h with rfl | h
      · exact Or.inr ⟨1, Or.inl rfl, by rw [pairPos_right, pairScale]; ring⟩
      · exact Or.inl ⟨i - 1, by omega, pairPos_of_gt h⟩
  rcases key with ⟨j, hj, e⟩ | ⟨ε, hε, e⟩
  · rw [e]
    filter_upwards [(isOpen_lt continuous_const
      (Complex.continuous_re.sub continuous_const).abs).mem_nhds
      (show 2 * pairScale k < |(wordPos j : ℂ).re - wordPos k| from
        two_pairScale_lt_abs_wordPos hj)] with w hw σ hσ
    replace hw : 2 * pairScale k < |w.re - wordPos k| := hw
    rw [crossPath_eq_self hσ.2 (two_le_norm_crossingCoord σ hw.le),
      crossPath_eq_self h0.2 (two_le_norm_crossingCoord 0 hw.le)]
  · rw [e]
    filter_upwards [((isOpen_lt (Complex.continuous_re.sub continuous_const).abs
        continuous_const).inter (isOpen_lt Complex.continuous_im.abs continuous_const)).mem_nhds
      (show |((wordPos k + ε * pairScale k : ℝ) : ℂ).re - (wordPos k + ε * pairScale k)| <
          pairScale k / 16 ∧ |((wordPos k + ε * pairScale k : ℝ) : ℂ).im| < 1 / 16 by
        simp only [Complex.ofReal_re, Complex.ofReal_im, sub_self, abs_zero]
        constructor <;> positivity)] with w hw σ hσ
    obtain ⟨hw1, hw2⟩ : |w.re - (wordPos k + ε * pairScale k)| < pairScale k / 16 ∧
      |w.im| < 1 / 16 := hw
    have step : ∀ τ ∈ Icc (0 : ℝ) 1,
        crossPath k τ w = w - ((2 * ε * pairScale k : ℝ) : ℂ) := by
      intro τ hτ
      have hb : (2 - τ) ≠ 0 := by linarith [hτ.2]
      have hsmall : ‖crossingCoord k τ w - ε‖ ≤ 1 / 8 := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        have a1 : |(w.re - wordPos k) / pairScale k - ε| ≤ 1 / 16 := by
          rw [div_sub' hs.ne', abs_div, abs_of_pos hs, div_le_iff₀ hs]
          rw [show w.re - wordPos k - pairScale k * ε = w.re - (wordPos k + ε * pairScale k) by
            ring]
          linarith
        have a2 : |w.im / (2 - τ)| ≤ 1 / 16 := by
          rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 - τ by linarith [hτ.2]),
            div_le_iff₀ (show (0 : ℝ) < 2 - τ by linarith [hτ.2])]
          nlinarith [hτ.2]
        simp [crossingCoord] at a1 a2 ⊢
        linarith
      rw [crossPath, crossSpin_of_near τ hε hsmall]
      apply Complex.ext
      · simp [crossingPoint, crossingCoord, mul_sub, mul_div_cancel₀ _ hs.ne']
        ring
      · simp [crossingPoint, crossingCoord, mul_div_cancel₀ _ hb]
    rw [step σ hσ, step 0 h0]

/-- The path starts at the half twist read at the pair. -/
theorem crossPath_zero {n k : ℕ} (hk : k + 1 < n) (z : ℂ) :
    crossPath k 0 ((pairPlacement k n).planeHomeo z) = (pairPlacement k n).planeHomeo
      (2 * k + 1 + Surface.Planar.halfTwist (z - (2 * k + 1))) := by
  set ζ := z - (2 * (k : ℂ) + 1) with hζ
  have hzre : z.re = 2 * k + 1 + ζ.re := by simp [hζ]
  have hzim : z.im = ζ.im := by simp [hζ]
  rw [← crossSpin_zero]
  set T := crossSpin 0 ζ with hT
  have hline : ∀ v : ℂ, |v.re| ≤ 2 →
      (pairPlacement k n).planeHomeo (2 * k + 1 + v) = crossingPoint k 0 v := fun v hv => by
    rw [Placement.planeHomeo_apply, pairPlacement_profile hk (by simpa using hv), crossingPoint,
      pairScale]
    apply Complex.ext <;> simp
  by_cases hb : |ζ.re| ≤ 2
  · have hT2 : |T.re| ≤ 2 := by
      by_cases hn : 2 ≤ ‖ζ‖
      · rw [hT, crossSpin_of_le_norm 0 hn]
        exact hb
      · exact (Complex.abs_re_le_norm _).trans (norm_crossSpin_lt 0 (not_le.1 hn)).le
    have hz : z = 2 * k + 1 + ζ := by rw [hζ]; ring
    conv_lhs => rw [hz, hline ζ hb]
    rw [hline T hT2, crossPath, crossingCoord_crossingPoint k zero_le_one, ← hT]
  · have hb' := not_le.1 hb
    have hfix : T = ζ := crossSpin_of_le_norm 0 (hb'.le.trans (Complex.abs_re_le_norm ζ))
    rw [hfix, hζ, add_sub_cancel]
    refine crossPath_eq_self zero_le_one (two_le_norm_crossingCoord 0 ?_)
    rw [Placement.planeHomeo_apply]
    show 2 * pairScale k ≤ |(pairPlacement k n).profile z.re - wordPos k|
    have hm := (pairPlacement k n).strictMono_profile.monotone
    rcases le_abs.1 hb'.le with h | h
    · have := hm (show 2 * (k : ℝ) + 1 + 2 ≤ z.re by linarith)
      rw [pairPlacement_profile hk (x := 2 * (k : ℝ) + 1 + 2) (by norm_num)] at this
      exact le_trans (by rw [pairScale]; linarith) (le_abs_self _)
    · have := hm (show z.re ≤ 2 * (k : ℝ) + 1 - 2 by linarith)
      rw [pairPlacement_profile hk (x := 2 * (k : ℝ) + 1 - 2) (by norm_num)] at this
      exact le_trans (by rw [pairScale]; linarith) (neg_le_abs _)

/-- The path ends at the end of the motion. -/
theorem crossPath_one (k : ℕ) (w : ℂ) : crossPath k 1 w = crossMotion k 1 w := by
  rw [crossMotion_apply]
  set D := stretch (pairScale k) 1 (pairScale_pos k).ne' one_ne_zero with hD
  have hz : D.symm (w - wordPos k) = crossingCoord k 1 w := by
    rw [ContinuousLinearEquiv.symm_apply_eq, hD, stretch_apply]
    apply Complex.ext
    · simp [crossingCoord, mul_div_cancel₀ _ (pairScale_pos k).ne']
    · norm_num [crossingCoord]
  rw [hz, ← crossSpin_one, crossPath, crossingPoint, hD, stretch_apply]
  norm_num

variable {S T : ParametrizedSurface} {n : ℕ}

/-- The end of the crossing of a pair represents the half twist about the two holes. -/
theorem represents_crossMotion (P : StandardSphere S n) (Q : StandardSphere T n) {k : ℕ}
    (hk : k + 1 < n) {σ : S.index ≃ T.index} {h : DiscHomeo σ} (hh : P.IsHalfTwistAt Q k h.1) :
    ((pairPlacement k n).model P).Represents ((pairPlacement k n).model Q) h
      ((crossMotion k).sphereDiffeo 1) :=
  represents_sphereDiffeo _ _ P Q
    (e := fun z => 2 * (k : ℂ) + 1 + Surface.Planar.halfTwist (z - (2 * (k : ℂ) + 1))) hh
    (crossMotion k) (fun σ w => crossPath k (σ : ℝ) w) (continuous_crossPath _)
    (fun σ => bijective_crossPath _ σ.2.2) (R := 16) (fun σ w => norm_crossPath_sub_le _ σ.2 w)
    (fun z => crossPath_zero hk z) (fun w => crossPath_one _ w)
    fun i _ => (eventually_crossPath_eq_zero k i).mono fun w hw σ => by
      rw [hw _ σ.2, hw _ (0 : unitInterval).2]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [Linear ℂ C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {Th : GraphTheory C}

/-- **The braiding move at a pair.** -/
theorem map_cylinderMor_crossing (M : CGP.UnitBall.Model) (hθ : RespectsEval θ Th)
    (hproj : AllProjective C) (P : StandardSphere S n) (Q : StandardSphere T n)
    (A : List C) (V W : C) (B : List C) (f : Morphism S T)
    {h : S.surface.carrier ≃ₜ T.surface.carrier} (hf : f.IsRepresentedBy h) (hw : f.weight = 0)
    (ht : P.IsHalfTwistAt Q A.length h) (l : T.index → C) (hn : n ≠ 0)
    (hs : A ++ V :: W :: B = List.ofFn fun k => l (f.perm (P.order k)))
    (htl : A ++ W :: V :: B = List.ofFn fun k => l (Q.order k))
    (u : 𝟙_ C ⟶ RibbonDiagramB.obj (pairRow A V W B)) :
    Th.functor.map
        (cylinderMor ((pairPlacement A.length n).model P) ((pairPlacement A.length n).model Q) f l)
        (rowVec M hθ hproj (pairPlacement A.length n) P (fun i => l (f.perm i))
          ((isPlacedRow_pairRow hs).ends_ne_nil hn) (isPlacedRow_pairRow hs).boundary_pts u) =
      rowVec M hθ hproj (pairPlacement A.length n) Q l
        ((isPlacedRow_pairRow htl).ends_ne_nil hn) (isPlacedRow_pairRow htl).boundary_pts
        (u ≫ RibbonDiagramB.eval θ (crossExpr A V W B)) := by
  have hlen : A.length + 1 < n := by
    have := congrArg List.length hs
    simp at this
    omega
  exact map_cylinderMor_rowVec M hθ hproj _ _ P Q f hf hw (crossMotion A.length)
    (represents_crossMotion P Q hlen ht) _ _ l _ _ (crossExpr A V W B) (figure_crossExpr A V W B) u

omit [BraidedCategory C] [Preadditive C] [Linear ℂ C] in
/-- A composite of three cobordisms acts by the three actions. -/
theorem map_comp₃_apply {a b c d : Cob (cobordismLaws C)} (x : a ⟶ b) (y : b ⟶ c) (z : c ⟶ d)
    (v : Th.functor.obj a) :
    Th.functor.map (x ≫ y ≫ z) v = Th.functor.map z (Th.functor.map y (Th.functor.map x v)) := by
  rw [Functor.map_comp, Functor.map_comp]
  rfl

/-- **The braiding move at a word.** -/
theorem map_cylinderMor_braiding (M : CGP.UnitBall.Model) (hθ : RespectsEval θ Th)
    (hproj : AllProjective C) (P : StandardSphere S n) (Q : StandardSphere T n)
    (A : List C) (V W : C) (B : List C) (f : Morphism S T)
    {h : S.surface.carrier ≃ₜ T.surface.carrier} (hf : f.IsRepresentedBy h) (hw : f.weight = 0)
    (ht : P.IsHalfTwistAt Q A.length h) (l : T.index → C) (hn : n ≠ 0)
    (hs : (List.ofFn fun k => l (f.perm (P.order k))) = A ++ V :: W :: B)
    (htl : A ++ W :: V :: B = List.ofFn fun k => l (Q.order k))
    (u : 𝟙_ C ⟶ tensorWord (List.ofFn fun k => l (f.perm (P.order k)))) :
    Th.functor.map (cylinderMor (wordModel P) (wordModel Q) f l)
        (wordVec P (fun i => l (f.perm i)) M hθ hproj hn u) =
      wordVec Q l M hθ hproj hn (u ≫ eqToHom (congrArg tensorWord hs) ≫ braidAt A V W B ≫
        eqToHom (congrArg tensorWord htl)) := by
  have hP := isPlacedRow_pairRow (f := fun k => l (f.perm (P.order k))) hs.symm
  have hWd := isPlacedRow_wordRow (f := fun k => l (f.perm (P.order k))) hs.symm
  have hQ := isPlacedRow_pairRow (f := fun k => l (Q.order k)) htl
  have hWd' := isPlacedRow_wordRow (f := fun k => l (Q.order k)) htl
  set u' : 𝟙_ C ⟶ RibbonDiagramB.obj (wordRow (A ++ V :: W :: B)) :=
    u ≫ eqToHom (congrArg tensorWord hs) ≫ eqToHom (obj_wordRow _).symm with hu'
  have hsrc : wordVec P (fun i => l (f.perm i)) M hθ hproj hn u =
      rowVec M hθ hproj (wordPlacement n) P (fun i => l (f.perm i)) (hWd.ends_ne_nil hn)
        hWd.boundary_pts u' := by
    show rowVec M hθ hproj _ P _ _ _ (u ≫ eqToHom _) = _
    rw [rowVec_congr M hθ hproj _ P (fun i => l (f.perm i)) (congrArg wordRow hs) _
      (hWd.ends_ne_nil hn) _ hWd.boundary_pts]
    congr 1
    simp [hu']
  have htgt : ∀ x, rowVec M hθ hproj (wordPlacement n) Q l (hWd'.ends_ne_nil hn)
        hWd'.boundary_pts x =
      wordVec Q l M hθ hproj hn
        (x ≫ eqToHom (obj_wordRow _) ≫ eqToHom (congrArg tensorWord htl)) := fun x => by
    rw [rowVec_congr M hθ hproj _ Q l (congrArg wordRow htl) _
      (ends_wordRow_ne_nil (ofFn_order_ne_nil Q l hn)) _ (boundary_wordRow_ofFn Q l)]
    show rowVec M hθ hproj _ Q _ _ _ _ = rowVec M hθ hproj _ Q _ _ _ (_ ≫ eqToHom _)
    congr 1
    simp
  rw [show cylinderMor (wordModel P) (wordModel Q) f l = cylinderMor ((wordPlacement n).model P)
      ((pairPlacement A.length n).model P) (Morphism.id S) (fun i => l (f.perm i)) ≫
      cylinderMor ((pairPlacement A.length n).model P) ((pairPlacement A.length n).model Q) f l ≫
        cylinderMor ((pairPlacement A.length n).model Q) ((wordPlacement n).model Q)
          (Morphism.id T) l by rw [cylinderMor_comp_id, cylinderMor_id_comp]]
  refine (map_comp₃_apply _ _ _ _).trans ?_
  rw [hsrc]
  refine Eq.trans (congrArg (fun x => Th.functor.map _ (Th.functor.map _ x))
    (map_cylinderMor_slide M hθ hproj P (fun i => l (f.perm i)) hWd hP hn (toPairRow A V W B)
      u')) ?_
  refine Eq.trans (congrArg (fun x => Th.functor.map _ x)
    (map_cylinderMor_crossing M hθ hproj P Q A V W B f hf hw ht l hn hs.symm htl _)) ?_
  refine (map_cylinderMor_slide M hθ hproj Q l hQ hWd' hn (ofPairRow A W V B) _).trans
    ((htgt _).trans ?_)
  congr 1
  simp only [Category.assoc, hu']
  rw [reassoc_of% rowMap_eval_crossExpr θ A V W B]
  simp

end BordismPresentation.ModularFunctor

end
