import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.ModelFunctions
import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Monotone.Odd

/-!
# Discs between two graphs

The part of the plane between two continuous graphs over an interval that agree at both ends and
nowhere between is an embedded disc. The rounded absolute value has a continuous inverse, which
turns the models of loops and of turned ends into such pairs of graphs.
-/

noncomputable section

open Set Filter Metric
open scoped ContDiff Topology

namespace Canon.MarkedSurface

/-- Two graphs over an interval that meet exactly at the ends bound an embedded disc. -/
theorem exists_disc_between {a b : ℝ} (hab : a < b) {L U : ℝ → ℝ} (hL : ContinuousOn L (Icc a b))
    (hU : ContinuousOn U (Icc a b)) (ha : L a = U a) (hb : L b = U b)
    (hlt : ∀ u ∈ Ioo a b, L u < U u) :
    ∃ Φ : closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 2), Topology.IsEmbedding Φ ∧
      Φ '' {z | ‖(z : ℂ)‖ = 1} = {w | w 0 ∈ Icc a b ∧ (w 1 = L (w 0) ∨ w 1 = U (w 0))} ∧
      Φ '' {z | ‖(z : ℂ)‖ < 1} = {w | w 0 ∈ Ioo a b ∧ w 1 ∈ Ioo (L (w 0)) (U (w 0))} := by
  set u : closedBall (0 : ℂ) 1 → ℝ := fun z => a + (b - a) * ((z : ℂ).re + 1) / 2
  set r : closedBall (0 : ℂ) 1 → ℝ := fun z => √(1 - (z : ℂ).re ^ 2)
  set q : closedBall (0 : ℂ) 1 → ℝ := fun z => (z : ℂ).im / r z
  set v : closedBall (0 : ℂ) 1 → ℝ := fun z =>
    (L (u z) + U (u z)) / 2 + (U (u z) - L (u z)) / 2 * q z
  have hsum : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 ≤ 1 := fun z => by
    have := sq_le_sq' (by linarith [norm_nonneg (z : ℂ)]) (mem_closedBall_zero_iff.1 z.2)
    rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at this
    linarith
  have hre : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ).re ∈ Icc (-1 : ℝ) 1 := fun z => by
    have := hsum z
    constructor <;> nlinarith [sq_nonneg (z : ℂ).im]
  have hu : ∀ z, u z ∈ Icc a b := fun z => by
    obtain ⟨h1, h2⟩ := hre z
    constructor <;> simp only [u] <;> nlinarith
  have hq : ∀ z, |q z| ≤ 1 := fun z => by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_one_of_le₀ (Real.abs_le_sqrt (by linarith [hsum z])) (Real.sqrt_nonneg _)
  -- at the two tips the height is zero
  have htip : ∀ z, r z = 0 → U (u z) - L (u z) = 0 := fun z hz => by
    have h1 : (z : ℂ).re ^ 2 = 1 := by
      have := Real.sqrt_eq_zero'.1 hz
      nlinarith [hre z |>.1, hre z |>.2]
    rcases sq_eq_one_iff.1 h1 with h | h
    · simp only [u, h]; rw [show a + (b - a) * (1 + 1) / 2 = b by ring, hb, sub_self]
    · simp only [u, h]; rw [show a + (b - a) * (-1 + 1) / 2 = a by ring, ha, sub_self]
  have huc : Continuous u := by fun_prop
  have hLc : Continuous fun z => L (u z) := hL.comp_continuous huc hu
  have hUc : Continuous fun z => U (u z) := hU.comp_continuous huc hu
  have hvc : Continuous v := by
    refine ((hLc.add hUc).div_const 2).add (continuous_iff_continuousAt.2 fun z => ?_)
    by_cases hz : r z = 0
    · rw [ContinuousAt, htip z hz, zero_div, zero_mul]
      refine squeeze_zero_norm (fun y => ?_)
        ((((hUc.sub hLc).div_const 2).norm.tendsto' z 0 (by simp [htip z hz])))
      rw [norm_mul, Real.norm_eq_abs (q y)]
      exact mul_le_of_le_one_right (norm_nonneg _) (hq y)
    · exact (((hUc.sub hLc).div_const 2).continuousAt).mul
        (ContinuousAt.div (by fun_prop) (by fun_prop) hz)
  set Φ : closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 2) := fun z => planePoint (u z) (v z)
  have hval : ∀ z, Φ z 0 = u z ∧ Φ z 1 = v z := fun z => by simp [Φ, planePoint]
  have hedge : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 ↔ r z = 0 ∨ |q z| = 1 := fun z => by
    have hn : ‖(z : ℂ)‖ = 1 ↔ (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      rw [← sq_eq_one_iff.trans (or_iff_left (by linarith [norm_nonneg (z : ℂ)] :
        ¬‖(z : ℂ)‖ = -1)), Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
    by_cases hz : r z = 0
    · refine iff_of_true (hn.2 ?_) (.inl hz)
      have := Real.sqrt_eq_zero'.1 hz
      nlinarith [hsum z, sq_nonneg (z : ℂ).im]
    · rw [hn, or_iff_right hz, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_one_iff_eq hz,
        eq_comm (a := |_|), Real.sqrt_eq_iff_eq_sq (sub_nonneg.2 (by
          nlinarith [hre z |>.1, hre z |>.2])) (abs_nonneg _), sq_abs]
      constructor <;> intro h <;> linarith
  have hinner : ∀ z, r z ≠ 0 → u z ∈ Ioo a b := fun z hz => by
    have h1 : 0 < 1 - (z : ℂ).re ^ 2 := not_le.1 fun h => hz (Real.sqrt_eq_zero'.2 h)
    have h2 : -1 < (z : ℂ).re ∧ (z : ℂ).re < 1 := by constructor <;> nlinarith
    constructor <;> simp only [u] <;> nlinarith
  have hinj : Function.Injective Φ := fun z y h => by
    have h0 : u z = u y := by rw [← (hval z).1, h, (hval y).1]
    have h1 : v z = v y := by rw [← (hval z).2, h, (hval y).2]
    have hreq : (z : ℂ).re = (y : ℂ).re := by
      simp only [u] at h0
      nlinarith
    refine Subtype.ext (Complex.ext hreq ?_)
    have hr : r z = r y := by simp only [r, hreq]
    by_cases hz : r z = 0
    · have hzero : ∀ z, r z = 0 → (z : ℂ).im = 0 := fun z hz => by
        have := Real.sqrt_eq_zero'.1 hz
        nlinarith [hsum z]
      rw [hzero z hz, hzero y (hr ▸ hz)]
    · simp only [v, ← h0, add_right_inj, mul_eq_mul_left_iff] at h1
      rcases h1 with h1 | h1
      · simpa [q, ← hr, div_left_inj' hz] using h1
      · linarith [hlt _ (hinner z hz)]
  -- every point between the graphs is reached
  have hpre : ∀ w : EuclideanSpace ℝ (Fin 2), w 0 ∈ Ioo a b → ∀ t ∈ Icc (-1 : ℝ) 1,
      w 1 = (L (w 0) + U (w 0)) / 2 + (U (w 0) - L (w 0)) / 2 * t →
      ∃ z, Φ z = w ∧ q z = t ∧ r z ≠ 0 := fun w hw t ht he => by
    set x := 2 * (w 0 - a) / (b - a) - 1
    have hx : x ∈ Ioo (-1 : ℝ) 1 := by
      have h1 : 0 < 2 * (w 0 - a) / (b - a) := div_pos (by linarith [hw.1]) (sub_pos.2 hab)
      have h2 : 2 * (w 0 - a) / (b - a) < 2 := (div_lt_iff₀ (sub_pos.2 hab)).2 (by linarith [hw.2])
      constructor <;> simp only [x] <;> linarith
    have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hmem : (⟨x, t * √(1 - x ^ 2)⟩ : ℂ) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, ← abs_norm, ← sq_le_one_iff_abs_le_one, Complex.sq_norm,
        Complex.normSq_mk, show t * √(1 - x ^ 2) * (t * √(1 - x ^ 2)) = t ^ 2 * √(1 - x ^ 2) ^ 2
          by ring, Real.sq_sqrt h1.le]
      nlinarith [mul_le_mul_of_nonneg_right (show t ^ 2 ≤ 1 by nlinarith [ht.1, ht.2]) h1.le]
    have hux : a + (b - a) * (x + 1) / 2 = w 0 := by
      simp only [x]
      field_simp [(sub_pos.2 hab).ne']
      ring
    have hqt : q ⟨_, hmem⟩ = t := mul_div_cancel_right₀ t (Real.sqrt_ne_zero'.2 h1)
    refine ⟨⟨_, hmem⟩, ?_, hqt, Real.sqrt_ne_zero'.2 h1⟩
    ext k; fin_cases k
    · exact hux
    · show v _ = w 1
      simp only [v, hqt, u, hux, he]
  refine ⟨Φ, ((continuous_planePoint huc hvc).isClosedEmbedding hinj).isEmbedding, ?_, ?_⟩
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(hval z).1 ▸ hu z, ?_⟩
      rw [(hval z).1, (hval z).2]
      rcases (hedge z).1 hz with h | h
      · left; simp only [v, sub_eq_zero.1 (htip z h)]; ring
      · rcases eq_or_eq_neg_of_abs_eq h with h | h
        · right; simp only [v, h]; ring
        · left; simp only [v, h]; ring
    · rintro ⟨hw, he⟩
      rcases eq_or_lt_of_le hw.1 with e | hwa
      · refine ⟨⟨-1, by simp⟩, by simp, ?_⟩
        ext k; fin_cases k
        · show u _ = w 0
          simp [u, ← e]
        · show v _ = w 1
          rw [← e, ha, or_self] at he
          simp [v, u, q, r, ha, he]
      rcases eq_or_lt_of_le hw.2 with e | hwb
      · refine ⟨⟨1, by simp⟩, by simp, ?_⟩
        ext k; fin_cases k
        · show u _ = w 0
          rw [e]
          simp only [u, Complex.one_re]
          ring
        · show v _ = w 1
          rw [e, hb, or_self] at he
          simp only [v, u, q, r, Complex.one_re, Complex.one_im, zero_div, mul_zero, add_zero, he]
          rw [show a + (b - a) * (1 + 1) / 2 = b by ring, hb]
          ring
      rcases he with he | he
      · obtain ⟨z, hz, hqz, -⟩ := hpre w ⟨hwa, hwb⟩ (-1) (by simp) (by rw [he]; ring)
        exact ⟨z, (hedge z).2 (.inr (by rw [hqz]; simp)), hz⟩
      · obtain ⟨z, hz, hqz, -⟩ := hpre w ⟨hwa, hwb⟩ 1 (by simp) (by rw [he]; ring)
        exact ⟨z, (hedge z).2 (.inr (by rw [hqz]; simp)), hz⟩
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hne : ¬(r z = 0 ∨ |q z| = 1) := fun h => (ne_of_lt hz) ((hedge z).2 h)
      rw [not_or] at hne
      have hlt' := hlt _ (hinner z hne.1)
      refine ⟨(hval z).1 ▸ hinner z hne.1, ?_⟩
      rw [(hval z).1, (hval z).2]
      have hqa := abs_lt.1 ((hq z).lt_of_ne hne.2)
      constructor <;> simp only [v] <;>
        nlinarith [mul_lt_mul_of_pos_left hqa.1 (sub_pos.2 hlt'),
          mul_lt_mul_of_pos_left hqa.2 (sub_pos.2 hlt')]
    · rintro ⟨hw, hwv⟩
      have hlt' := hlt _ hw
      set t := (2 * w 1 - L (w 0) - U (w 0)) / (U (w 0) - L (w 0))
      have ht : t ∈ Ioo (-1 : ℝ) 1 := by
        constructor
        · rw [lt_div_iff₀ (sub_pos.2 hlt')]; linarith [hwv.1]
        · rw [div_lt_iff₀ (sub_pos.2 hlt')]; linarith [hwv.2]
      obtain ⟨z, hz, hqz, hrz⟩ := hpre w hw t (Ioo_subset_Icc_self ht) (by
        simp only [t]; field_simp [(sub_pos.2 hlt').ne']; ring)
      refine ⟨z, lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun h => ?_, hz⟩
      rcases (hedge z).1 h with h | h
      · exact hrz h
      · rw [hqz] at h
        exact (abs_lt.2 ht).ne h

/-- The rounded absolute value with the sign of its argument. -/
def signedRoundedAbs (x : ℝ) : ℝ := x * |2 * Real.smoothTransition (x + 1 / 2) - 1|

lemma signedRoundedAbs_of_nonneg {x : ℝ} (h : 0 ≤ x) : signedRoundedAbs x = roundedAbs x := by
  rcases h.eq_or_lt with rfl | h
  · simp [signedRoundedAbs]
  · rw [signedRoundedAbs, roundedAbs, abs_of_pos (by linarith [half_lt_smoothTransition h])]

lemma signedRoundedAbs_neg (x : ℝ) : signedRoundedAbs (-x) = -signedRoundedAbs x := by
  rw [signedRoundedAbs, signedRoundedAbs, show -x + 1 / 2 = 1 - (x + 1 / 2) by ring,
    smoothTransition_one_sub, ← abs_neg, show
      -(2 * (1 - Real.smoothTransition (x + 1 / 2)) - 1) =
        2 * Real.smoothTransition (x + 1 / 2) - 1 by ring]
  ring

lemma strictMono_signedRoundedAbs : StrictMono signedRoundedAbs :=
  strictMono_of_odd_strictMonoOn_nonneg signedRoundedAbs_neg fun x hx y hy hxy => by
    rw [signedRoundedAbs_of_nonneg hx, signedRoundedAbs_of_nonneg hy]
    exact strictMonoOn_roundedAbs hx hy hxy

lemma surjective_signedRoundedAbs : Function.Surjective signedRoundedAbs := fun y => by
  have hbig : 1 / 2 ≤ |y| + 1 := by linarith [abs_nonneg y]
  have hval : signedRoundedAbs (|y| + 1) = |y| + 1 := by
    rw [signedRoundedAbs_of_nonneg (by positivity), roundedAbs_of_half_le hbig]
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show -(|y| + 1) ≤ |y| + 1 by linarith)
    (show Continuous signedRoundedAbs from continuous_id.mul ((continuous_const.mul
      (Real.smoothTransition.continuous.comp (by fun_prop))).sub continuous_const).abs).continuousOn
    (show y ∈ Icc (signedRoundedAbs (-(|y| + 1))) (signedRoundedAbs (|y| + 1)) by
      rw [signedRoundedAbs_neg, hval]
      constructor <;> linarith [le_abs_self y, neg_abs_le y])
  exact ⟨x, hx⟩

/-- The inverse of the rounded absolute value, continued as an odd function. -/
def roundedAbsInv : ℝ → ℝ :=
  (strictMono_signedRoundedAbs.orderIsoOfSurjective signedRoundedAbs
    surjective_signedRoundedAbs).toHomeomorph.symm

lemma continuous_roundedAbsInv : Continuous roundedAbsInv := Homeomorph.continuous _

lemma signedRoundedAbs_roundedAbsInv (y : ℝ) : signedRoundedAbs (roundedAbsInv y) = y :=
  (strictMono_signedRoundedAbs.orderIsoOfSurjective signedRoundedAbs
    surjective_signedRoundedAbs).toHomeomorph.apply_symm_apply y

lemma roundedAbsInv_zero : roundedAbsInv 0 = 0 :=
  strictMono_signedRoundedAbs.injective (by
    rw [signedRoundedAbs_roundedAbsInv]; simp [signedRoundedAbs])

lemma roundedAbsInv_pos {y : ℝ} (h : 0 < y) : 0 < roundedAbsInv y :=
  strictMono_signedRoundedAbs.lt_iff_lt.1 (by
    rw [signedRoundedAbs_roundedAbsInv]; simpa [signedRoundedAbs] using h)

lemma roundedAbsInv_nonneg {y : ℝ} (h : 0 ≤ y) : 0 ≤ roundedAbsInv y := by
  rcases h.eq_or_lt with rfl | h
  · rw [roundedAbsInv_zero]
  · exact (roundedAbsInv_pos h).le

lemma roundedAbs_eq_iff {x y : ℝ} : roundedAbs x = y ↔ |x| = roundedAbsInv y := by
  rw [← roundedAbs_abs, ← signedRoundedAbs_of_nonneg (abs_nonneg x),
    ← strictMono_signedRoundedAbs.injective.eq_iff (b := roundedAbsInv y),
    signedRoundedAbs_roundedAbsInv]

lemma roundedAbs_lt_iff {x y : ℝ} : roundedAbs x < y ↔ |x| < roundedAbsInv y := by
  rw [← roundedAbs_abs, ← signedRoundedAbs_of_nonneg (abs_nonneg x),
    ← strictMono_signedRoundedAbs.lt_iff_lt (b := roundedAbsInv y),
    signedRoundedAbs_roundedAbsInv]

lemma roundedAbsInv_of_half_le {y : ℝ} (h : 1 / 2 ≤ y) : roundedAbsInv y = y := by
  have := roundedAbs_eq_iff.1 (roundedAbs_of_half_le h)
  rw [abs_of_nonneg (by linarith)] at this
  exact this.symm

end Canon.MarkedSurface

end
