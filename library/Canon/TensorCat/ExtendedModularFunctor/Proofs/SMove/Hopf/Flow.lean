/-
The motion of the directions in the shell of the S-move.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.Straighten
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Direction
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The motion of the directions

In the shell the centres of the glued holes are pushed to the limit points of the band and a
supported family moves the band coordinates of the directions with positive first coordinate.
Both are homeomorphisms at every time, continuous in the time and the point together.

## Main results

* `BordismPresentation.ModularFunctor.bijective_pullHole`, `continuous_map_pullHole`.
* `BordismPresentation.ModularFunctor.flowDir_left_inv`, `continuousOn_flowDir`.
* `BordismPresentation.ModularFunctor.bijOn_hopfDir`, `continuous_hopfDir`.
-/

open Set Function Filter RibbonGraphB
open scoped Topology ContDiff

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The unit vectors of space. -/
def unitDirs : Set (ℝ × ℝ × ℝ) :=
  {d | d.1 ^ 2 + d.2.1 ^ 2 + d.2.2 ^ 2 = 1}

section Pull

theorem pullWeight_of_ge {c : ℝ} (h : 1 / 2 ≤ c) : pullWeight c = 0 := by
  rw [pullWeight, max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

theorem pullWeight_of_le {c : ℝ} (h : c ≤ 1 / 4) : pullWeight c = 1 := by
  rw [pullWeight, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem pullWeight_mem (c : ℝ) : 0 ≤ pullWeight c ∧ pullWeight c ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem abs_pullWeight_sub_le (c c' : ℝ) : |pullWeight c - pullWeight c'| ≤ 4 * |c - c'| := by
  simp only [pullWeight, max_comm (0 : ℝ), min_comm (1 : ℝ)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), ← sub_mul, abs_mul,
    show 1 / 2 - c - (1 / 2 - c') = -(c - c') by ring, abs_neg,
      abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num), mul_comm]

/-- The displacement of the push. -/
def pullShift (t : ℝ) (z : ℂ) : ℂ :=
  ((t * (pullWeight ‖z - 2‖ * (bandZero - 2) + pullWeight ‖z - 4‖ * (bandPole - 4)) : ℝ) : ℂ)

theorem pullHole_eq (t : ℝ) (z : ℂ) : pullHole t z = z + pullShift t z :=
  rfl

theorem bandShift_mem :
    |bandZero - 2| ≤ 7 / 50 ∧ |bandPole - 4| ≤ 7 / 50 := by
  have h : 86 / 100 ≤ limitOffset := by nlinarith [limitOffset_sq, limitOffset_mem.1]
  obtain ⟨-, h2⟩ := limitOffset_mem
  rw [abs_le, abs_le, bandZero, bandPole]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem norm_pullShift_sub_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (a b : ℂ) :
    ‖pullShift t a - pullShift t b‖ ≤ 3 / 5 * ‖a - b‖ := by
  obtain ⟨h2, h4⟩ := bandShift_mem
  set x := pullWeight ‖a - 2‖ - pullWeight ‖b - 2‖
  set y := pullWeight ‖a - 4‖ - pullWeight ‖b - 4‖
  have hx : |x| ≤ 4 * ‖a - b‖ := (abs_pullWeight_sub_le _ _).trans (mul_le_mul_of_nonneg_left
    ((abs_norm_sub_norm_le _ _).trans_eq (by rw [sub_sub_sub_cancel_right])) (by norm_num))
  have hy : |y| ≤ 4 * ‖a - b‖ := (abs_pullWeight_sub_le _ _).trans (mul_le_mul_of_nonneg_left
    ((abs_norm_sub_norm_le _ _).trans_eq (by rw [sub_sub_sub_cancel_right])) (by norm_num))
  have hx1 : |x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(pullWeight_mem ‖a - 2‖).1, (pullWeight_mem ‖a - 2‖).2,
      (pullWeight_mem ‖b - 2‖).1, (pullWeight_mem ‖b - 2‖).2]
  have hy1 : |y| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(pullWeight_mem ‖a - 4‖).1, (pullWeight_mem ‖a - 4‖).2,
      (pullWeight_mem ‖b - 4‖).1, (pullWeight_mem ‖b - 4‖).2]
  have key : |x| + |y| ≤ 4 * ‖a - b‖ := by
    rcases eq_or_ne x 0 with h | h
    · simpa [h] using hy
    rcases eq_or_ne y 0 with h' | h'
    · simpa [h'] using hx
    suffices 1 ≤ ‖a - b‖ by linarith
    have far : ∀ u v : ℂ, ‖u - 2‖ < 1 / 2 → ‖v - 4‖ < 1 / 2 → 1 ≤ ‖u - v‖ := fun u v hu hv => by
      have e := norm_sub_le_norm_sub_add_norm_sub (4 : ℂ) v 2
      have e' := norm_sub_le_norm_sub_add_norm_sub v u 2
      rw [show (4 : ℂ) - 2 = 2 by norm_num, Complex.norm_ofNat, norm_sub_rev (4 : ℂ) v] at e
      rw [norm_sub_rev v u] at e'
      linarith
    have one : ∀ u : ℂ, pullWeight ‖u - 2‖ = 0 ∨ pullWeight ‖u - 4‖ = 0 := fun u => by
      rcases le_or_gt (1 / 2) ‖u - 2‖ with h | h
      · exact Or.inl (pullWeight_of_ge h)
      · refine Or.inr (pullWeight_of_ge ?_)
        by_contra h'
        have := far u u h (not_le.1 h')
        simp at this
        linarith
    have inside : ∀ c : ℝ, pullWeight c ≠ 0 → c < 1 / 2 := fun c hc =>
      not_le.1 fun h => hc (pullWeight_of_ge h)
    rcases one a with ha | ha <;> rcases one b with hb | hb
    · exact (h (by simp [x, ha, hb])).elim
    · rw [norm_sub_rev]
      exact far b a (inside _ fun e => h (by simp [x, ha, e]))
        (inside _ fun e => h' (by simp [y, hb, e]))
    · exact far a b (inside _ fun e => h (by simp [x, hb, e]))
        (inside _ fun e => h' (by simp [y, ha, e]))
    · exact (h' (by simp [y, ha, hb])).elim
  rw [pullShift, pullShift, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    show t * (pullWeight ‖a - 2‖ * (bandZero - 2) + pullWeight ‖a - 4‖ * (bandPole - 4)) -
      t * (pullWeight ‖b - 2‖ * (bandZero - 2) + pullWeight ‖b - 4‖ * (bandPole - 4)) =
      t * (x * (bandZero - 2) + y * (bandPole - 4)) by simp only [x, y]; ring,
    abs_mul, abs_of_nonneg ht.1]
  have h5 : |x * (bandZero - 2) + y * (bandPole - 4)| ≤ 7 / 50 * (|x| + |y|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg x, abs_nonneg y]
  nlinarith [ht.2, abs_nonneg (x * (bandZero - 2) + y * (bandPole - 4)), norm_nonneg (a - b)]

/-- **The push is a bijection.** -/
theorem bijective_pullHole {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Bijective (pullHole t) := by
  refine ⟨fun a b h => ?_, fun w => ?_⟩
  · have h1 : a - b = -(pullShift t a - pullShift t b) := by
      rw [pullHole_eq, pullHole_eq] at h
      linear_combination h
    have h2 := norm_pullShift_sub_le ht a b
    rw [h1, norm_neg] at h2
    have h3 : ‖pullShift t a - pullShift t b‖ = 0 := by
      linarith [norm_nonneg (pullShift t a - pullShift t b)]
    rw [← sub_eq_zero, h1, norm_eq_zero.1 h3, neg_zero]
  · have hc : ContractingWith (3 / 5) (fun z => w - pullShift t z) :=
      ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => by
        rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
        simpa using norm_pullShift_sub_le ht a b⟩
    refine ⟨hc.fixedPoint _, ?_⟩
    have h := hc.fixedPoint_isFixedPt.eq
    rw [pullHole_eq]
    linear_combination -h

theorem continuous_pullHole : Continuous fun p : ℝ × ℂ => pullHole p.1 p.2 := by
  unfold pullHole pullWeight
  fun_prop

theorem pullHole_of_far (t : ℝ) {z : ℂ} (h : 5 ≤ ‖z‖) : pullHole t z = z := by
  have h2 : 1 / 2 ≤ ‖z - 2‖ := by
    have := norm_sub_norm_le z 2
    rw [Complex.norm_ofNat] at this
    linarith
  have h4 : 1 / 2 ≤ ‖z - 4‖ := by
    have := norm_sub_norm_le z 4
    rw [Complex.norm_ofNat] at this
    linarith
  simp [pullHole, pullWeight_of_ge h2, pullWeight_of_ge h4]

theorem pullHole_zero (z : ℂ) : pullHole 0 z = z := by
  simp [pullHole]

/-- A family of maps of the plane which keeps the far points is continuous on the sphere. -/
theorem continuous_onePointMap {g : ℝ → ℂ → ℂ} (hg : Continuous (uncurry g)) {R : ℝ}
    (hR : ∀ t z, R ≤ ‖z‖ → g t z = z) :
    Continuous fun p : ℝ × OnePoint ℂ => OnePoint.map (g p.1) p.2 := by
  refine continuous_iff_continuousAt.2 ?_
  rintro ⟨t, x⟩
  induction x using OnePoint.rec with
  | infty =>
    have hc : IsClosed ((fun z : ℂ => (z : OnePoint ℂ)) '' Metric.closedBall 0 R) :=
      ((isCompact_closedBall 0 R).image OnePoint.continuous_coe).isClosed
    refine continuousAt_snd.congr ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      (hc.isOpen_compl.mem_nhds fun ⟨z, _, h⟩ => OnePoint.coe_ne_infty z h)] with p hp
    obtain ⟨s, y⟩ := p
    induction y using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show (z : OnePoint ℂ) = ((g s z : ℂ) : OnePoint ℂ)
      rw [hR s z]
      by_contra h
      exact hp ⟨z, mem_closedBall_zero_iff.2 (not_le.1 h).le, rfl⟩
  | coe z =>
    have he : Topology.IsOpenEmbedding fun p : ℝ × ℂ => (p.1, (p.2 : OnePoint ℂ)) :=
      Topology.IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    rw [← he.continuousAt_iff (x := (t, z))]
    exact (OnePoint.continuous_coe.comp hg).continuousAt

theorem continuous_map_pullHole :
    Continuous fun p : ℝ × OnePoint ℂ => OnePoint.map (pullHole p.1) p.2 :=
  continuous_onePointMap continuous_pullHole fun t _ h => pullHole_of_far t h

theorem bijective_map_pullHole {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Bijective (OnePoint.map (pullHole t)) := by
  obtain ⟨h1, h2⟩ := bijective_pullHole ht
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · induction x using OnePoint.rec <;> induction y using OnePoint.rec
    · rfl
    · exact absurd h.symm (OnePoint.coe_ne_infty _)
    · exact absurd h (OnePoint.coe_ne_infty _)
    · exact congrArg _ (h1 (OnePoint.coe_injective h))
  · induction y using OnePoint.rec with
    | infty => exact ⟨OnePoint.infty, rfl⟩
    | coe w =>
      obtain ⟨z, rfl⟩ := h2 w
      exact ⟨z, rfl⟩

end Pull

section Flow

theorem bandDir_mem (y : ℂ) : bandDir y ∈ unitDirs := by
  have h := Real.cosh_sq_sub_sinh_sq (bandWidth * y.re)
  have hc := (Real.cosh_pos (bandWidth * y.re)).ne'
  show _ = (1 : ℝ)
  simp only [bandDir, Prod.smul_mk, smul_eq_mul]
  field_simp
  linear_combination Real.cos_sq_add_sin_sq (2 * Real.pi * y.im) - h

theorem bandDir_fst_pos {y : ℂ} (hy : |y.im| < 1 / 4) : 0 < (bandDir y).1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hy
  exact mul_pos (inv_pos.2 (Real.cosh_pos _))
    (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)

theorem abs_dirCoord_im {d : ℝ × ℝ × ℝ} (hd : 0 < d.1) : |(dirCoord d).im| < 1 / 4 := by
  show |-Complex.arg ⟨d.1, d.2.1⟩ / (2 * Real.pi)| < 1 / 4
  rw [abs_div, abs_neg, abs_of_pos Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos,
    show 1 / 4 * (2 * Real.pi) = Real.pi / 2 by ring]
  exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hd)

theorem continuous_bandDir : Continuous bandDir := by
  unfold bandDir
  exact ((Real.continuous_cosh.comp (by fun_prop)).inv₀ fun y => (Real.cosh_pos _).ne').smul
    (by fun_prop)

theorem continuousAt_dirCoord {d : ℝ × ℝ × ℝ} (hd : 0 < d.1) : ContinuousAt dirCoord d := by
  have hs : √(d.1 ^ 2 + d.2.1 ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have harg : ContinuousAt (fun d : ℝ × ℝ × ℝ => Complex.arg ⟨d.1, d.2.1⟩) d := by
    refine ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (Or.inl hd)) ?_
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_fst.prodMk continuous_snd.fst)).continuousAt
  have hre : ContinuousAt (fun d : ℝ × ℝ × ℝ => bandHeight (d.2.2 / √(d.1 ^ 2 + d.2.1 ^ 2))) d :=
    contDiff_bandHeight.continuous.continuousAt.comp
      (continuous_snd.snd.continuousAt.div (by fun_prop) hs)
  exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
    (hre.prodMk (harg.neg.div_const _))

variable {Θ Θ' : ℝ → ℂ → ℂ}

theorem abs_im_lt_of_isSupported (hΘ : Manifold.IsSupportedFamily holeSquare Θ) (t : ℝ) {y : ℂ}
    (hy : |y.im| < 1 / 4) : |(Θ t y).im| < 1 / 4 := by
  by_cases h : y ∈ holeSquare
  · have := hΘ.mapsTo t h
    simp only [holeSquare, mem_ofPred_eq] at this
    exact this.2
  · rwa [hΘ.eq_of_notMem t h]

theorem flowDir_mem {d : ℝ × ℝ × ℝ} (hd : d ∈ unitDirs) (t : ℝ) : flowDir Θ t d ∈ unitDirs := by
  unfold flowDir
  split_ifs
  exacts [bandDir_mem _, hd]

/-- The inverse family moves the directions back. -/
theorem flowDir_left_inv (hΘ : Manifold.IsSupportedFamily holeSquare Θ)
    (hinv : ∀ t y, Θ' t (Θ t y) = y) (t : ℝ) {d : ℝ × ℝ × ℝ} (hd : d ∈ unitDirs) :
    flowDir Θ' t (flowDir Θ t d) = d := by
  by_cases h : 0 < d.1
  · have him := abs_im_lt_of_isSupported hΘ t (abs_dirCoord_im h)
    simp only [flowDir, if_pos h, if_pos (bandDir_fst_pos him)]
    rw [dirCoord_bandDir ⟨by linarith [(abs_lt.1 him).1], by linarith [(abs_lt.1 him).2]⟩, hinv,
      bandDir_dirCoord hd h]
  · simp [flowDir, if_neg h]

/-- **The motion of the directions is a bijection at every time.** -/
theorem bijOn_flowDir (hΘ : Manifold.IsSupportedFamily holeSquare Θ) (t : ℝ) :
    BijOn (flowDir Θ t) unitDirs unitDirs := by
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  refine ⟨fun d hd => flowDir_mem hd t, fun d hd e he h => ?_,
    fun d hd => ⟨flowDir Θ' t d, flowDir_mem hd t,
      flowDir_left_inv hΘ' (fun t y => (hinv t y).2) t hd⟩⟩
  rw [← flowDir_left_inv hΘ (fun t y => (hinv t y).1) t hd,
    ← flowDir_left_inv hΘ (fun t y => (hinv t y).1) t he, h]

theorem flowDir_zero (hΘ : Manifold.IsSupportedFamily holeSquare Θ) {d : ℝ × ℝ × ℝ}
    (hd : d ∈ unitDirs) : flowDir Θ 0 d = d := by
  by_cases h : 0 < d.1
  · rw [flowDir, if_pos h, hΘ.2.1, bandDir_dirCoord hd h]
  · rw [flowDir, if_neg h]

/-- Outside a compact set of directions with positive first coordinate all directions rest. -/
theorem exists_compact_flowDir (hΘ : Manifold.IsSupportedFamily holeSquare Θ) :
    ∃ K, IsCompact K ∧ (∀ d ∈ K, 0 < d.1) ∧
      ∀ t, ∀ d ∈ unitDirs, d ∉ K → flowDir Θ t d = d := by
  obtain ⟨-, -, -, C, hC, hCO, hid⟩ := id hΘ
  refine ⟨bandDir '' C, hC.image continuous_bandDir, ?_, fun t d hd hK => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have := hCO hy
    simp only [holeSquare, mem_ofPred_eq] at this
    exact bandDir_fst_pos this.2
  · by_cases h : 0 < d.1
    · rw [flowDir, if_pos h, hid t _ fun hy => hK ⟨_, hy, bandDir_dirCoord hd h⟩,
        bandDir_dirCoord hd h]
    · rw [flowDir, if_neg h]

theorem continuousOn_flowDir (hΘ : Manifold.IsSupportedFamily holeSquare Θ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => flowDir Θ p.1 p.2) (univ ×ˢ unitDirs) := by
  obtain ⟨K, hK, hpos, hrest⟩ := exists_compact_flowDir hΘ
  rintro ⟨t, d⟩ ⟨-, hd⟩
  by_cases h : 0 < d.1
  · refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => bandDir (Θ p.1 (dirCoord p.2))) (t, d) :=
      continuous_bandDir.continuousAt.comp (ContinuousAt.comp (g := uncurry Θ)
        (f := fun p : ℝ × ℝ × ℝ × ℝ => (p.1, dirCoord p.2)) hΘ.1.continuous.continuousAt
        (continuousAt_fst.prodMk (ContinuousAt.comp (x := ((t, d) : ℝ × ℝ × ℝ × ℝ))
          (continuousAt_dirCoord h) continuousAt_snd)))
    refine h1.congr ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      ((isOpen_lt continuous_const continuous_fst).mem_nhds h)] with p hp
    exact (if_pos hp).symm
  · have e : flowDir Θ t d = d := if_neg h
    refine (continuousWithinAt_snd.congr_of_eventuallyEq ?_ e)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuousAt_snd.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds
        fun hd' => h (hpos d hd')))] with p hp hp'
    exact hrest p.1 p.2 hp.2 hp'

end Flow

theorem hopfDir_eq (Θ : ℝ → ℂ → ℂ) (t : ℝ) (x : OnePoint ℂ) :
    hopfDir Θ t x = flowDir Θ t ((OnePoint.map (pullHole t) x).elim (1, 0, 0) holeDir) := by
  induction x using OnePoint.rec <;> rfl

theorem hopfDir_coe (Θ : ℝ → ℂ → ℂ) (t : ℝ) (z : ℂ) :
    hopfDir Θ t (z : OnePoint ℂ) = flowDir Θ t (holeDir (pullHole t z)) :=
  rfl

theorem bijOn_elim_holeDir :
    BijOn (fun x : OnePoint ℂ => x.elim (1, 0, 0) holeDir) univ unitDirs := by
  refine ⟨fun x _ => ?_, fun x _ y _ h => ?_, fun d hd => ?_⟩
  · induction x using OnePoint.rec with
    | infty => simp [unitDirs]
    | coe z => exact sqRadius_holeDir z
  · induction x using OnePoint.rec <;> induction y using OnePoint.rec
    · rfl
    · exact absurd h.symm (holeDir_ne _)
    · exact absurd h (holeDir_ne _)
    · exact congrArg _ (injective_holeDir h)
  · by_cases hne : d = (1, 0, 0)
    · exact ⟨OnePoint.infty, mem_univ _, hne.symm⟩
    · obtain ⟨z, hz, -⟩ := existsUnique_holeDir_eq hd hne
      exact ⟨(z : OnePoint ℂ), mem_univ _, hz⟩

variable {Θ : ℝ → ℂ → ℂ}

/-- **At every time the moved directions run once over the unit sphere.** -/
theorem bijOn_hopfDir (hΘ : Manifold.IsSupportedFamily holeSquare Θ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : BijOn (hopfDir Θ t) univ unitDirs :=
  ((bijOn_flowDir hΘ t).comp (bijOn_elim_holeDir.comp (bijOn_univ.2
    (bijective_map_pullHole ht)))).congr fun x _ => (hopfDir_eq Θ t x).symm

theorem hopfDir_mem (t : ℝ) (x : OnePoint ℂ) : hopfDir Θ t x ∈ unitDirs := by
  rw [hopfDir_eq]
  exact flowDir_mem (bijOn_elim_holeDir.mapsTo (mem_univ _)) t

theorem continuous_hopfDir (hΘ : Manifold.IsSupportedFamily holeSquare Θ) :
    Continuous fun p : ℝ × OnePoint ℂ => hopfDir Θ p.1 p.2 := by
  simp only [hopfDir_eq]
  rw [← continuousOn_univ]
  exact (continuousOn_flowDir hΘ).comp
    (continuous_fst.prodMk (continuous_elim_holeDir.comp continuous_map_pullHole)).continuousOn
    fun p _ => ⟨mem_univ _, bijOn_elim_holeDir.mapsTo (mem_univ _)⟩

theorem hopfDir_zero (hΘ : Manifold.IsSupportedFamily holeSquare Θ) (x : OnePoint ℂ) :
    hopfDir Θ 0 x = x.elim (1, 0, 0) holeDir := by
  induction x using OnePoint.rec with
  | infty => exact flowDir_zero hΘ (by simp [unitDirs])
  | coe z =>
    rw [hopfDir_coe, pullHole_zero, flowDir_zero hΘ (sqRadius_holeDir z)]
    rfl

end BordismPresentation.ModularFunctor

end
