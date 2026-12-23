import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.InvariantsPairing
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ProbeMatrixReduction
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.CyclicPieces
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.SplitFamily
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.PlanarComponent
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Families
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Nested caps over a row

A matching of a row of points of the line is drawn on either side of it by nested caps that start
straight and perpendicular to the line. Two matchings close up to flat framed links.
-/

noncomputable section

open Set Function Bundle Real
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space framed)
open PlanarMatching

variable {n : ℕ}

/-- The share of the way across of a cap: zero until `4/9`, one from `5/9`. -/
def capTurn (t : ℝ) : ℝ := smoothTransition (9 * t - 4)

/-- The share of the turn of the height of a cap: it is the share of the turn outside the middle
ninth and one half round the middle, where the cap runs across level. -/
def capRound (t : ℝ) : ℝ :=
  (smoothTransition (3 * (9 * t - 4)) + smoothTransition (3 * (9 * t - 4) - 2)) / 2

/-- The share of the depth of a cap: zero near the ends, one from `4/9` to `5/9`. -/
def capShare (t : ℝ) : ℝ := smoothTransition (9 * t - 3) * smoothTransition (9 * (1 - t) - 3)

/-- The height of a cap of depth `d`: six times the distance to the nearer end, and the depth. -/
def capHeight (d t : ℝ) : ℝ := 6 * (t + (1 - 2 * t) * capRound t) + d * capShare t

/-- The depth of the cap between two places of a row. -/
def capDepth (i j : Fin n) : ℝ := 5 * |(i : ℝ) - j|

/-- The cap from one place of a row to another on the side `ν` of the line. -/
def capCurve (x : Fin n → ℝ) (ν : ℝ) (i j : Fin n) (t : ℝ) : ℝ × ℝ :=
  (x i + (x j - x i) * capTurn t, ν * capHeight (capDepth i j) t)

/-- The caps of a matching on one side of the line, cut off at the times `u` from their ends. -/
def capSet (x : Fin n → ℝ) (ν u : ℝ) (f : Fin n → Fin n) : Set (ℝ × ℝ) :=
  ⋃ i, capCurve x ν i (f i) '' Icc u (1 - u)

/-- The share of the turn is constant off the middle ninth and symmetric. -/
lemma capTurn_spec (t : ℝ) : capTurn t ∈ Icc (0 : ℝ) 1 ∧ (t ≤ 4 / 9 → capTurn t = 0) ∧
    (5 / 9 ≤ t → capTurn t = 1) ∧ capTurn (1 - t) = 1 - capTurn t := by
  refine ⟨⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩,
    fun h => smoothTransition.zero_of_nonpos (by linarith),
    fun h => smoothTransition.one_of_one_le (by linarith), ?_⟩
  have h := smoothTransition.pos_denom (9 * t - 4)
  rw [capTurn, capTurn, smoothTransition, smoothTransition,
    show 9 * (1 - t) - 4 = 1 - (9 * t - 4) by ring, sub_sub_cancel,
    add_comm (expNegInvGlue (1 - (9 * t - 4))), eq_sub_iff_add_eq, ← add_div,
    add_comm (expNegInvGlue (1 - (9 * t - 4))), div_self h.ne']

/-- The share of the turn of the height is constant off the middle ninth and round the middle, and
symmetric. -/
lemma capRound_spec (t : ℝ) : capRound t ∈ Icc (0 : ℝ) 1 ∧ (t ≤ 4 / 9 → capRound t = 0) ∧
    (5 / 9 ≤ t → capRound t = 1) ∧ (13 / 27 ≤ t → t ≤ 14 / 27 → capRound t = 1 / 2) ∧
    capRound (1 - t) = 1 - capRound t := by
  have h₁ := smoothTransition.nonneg (3 * (9 * t - 4))
  have h₂ := smoothTransition.le_one (3 * (9 * t - 4))
  have h₃ := smoothTransition.nonneg (3 * (9 * t - 4) - 2)
  have h₄ := smoothTransition.le_one (3 * (9 * t - 4) - 2)
  refine ⟨⟨by unfold capRound; linarith, by unfold capRound; linarith⟩, fun h => ?_, fun h => ?_,
    fun h h' => ?_, ?_⟩
  · rw [capRound, smoothTransition.zero_of_nonpos (show 3 * (9 * t - 4) ≤ 0 by linarith),
      smoothTransition.zero_of_nonpos (show 3 * (9 * t - 4) - 2 ≤ 0 by linarith)]
    norm_num
  · rw [capRound, smoothTransition.one_of_one_le (show 1 ≤ 3 * (9 * t - 4) by linarith),
      smoothTransition.one_of_one_le (show 1 ≤ 3 * (9 * t - 4) - 2 by linarith)]
    norm_num
  · rw [capRound, smoothTransition.one_of_one_le (show 1 ≤ 3 * (9 * t - 4) by linarith),
      smoothTransition.zero_of_nonpos (show 3 * (9 * t - 4) - 2 ≤ 0 by linarith)]
    norm_num
  · have hs : ∀ x, smoothTransition (1 - x) = 1 - smoothTransition x := fun x => by
      have h := smoothTransition.pos_denom x
      rw [smoothTransition, smoothTransition, sub_sub_cancel, add_comm (expNegInvGlue (1 - x)),
        eq_sub_iff_add_eq, ← add_div, add_comm (expNegInvGlue (1 - x)), div_self h.ne']
    rw [capRound, capRound, show 3 * (9 * (1 - t) - 4) = 1 - (3 * (9 * t - 4) - 2) by ring, hs,
      show 1 - (3 * (9 * t - 4) - 2) - 2 = 1 - 3 * (9 * t - 4) by ring, hs]
    ring

/-- Round the middle the height is the depth and three. -/
lemma capHeight_middle (d : ℝ) {t : ℝ} (h₁ : 13 / 27 ≤ t) (h₂ : t ≤ 14 / 27) :
    capHeight d t = d + 3 := by
  rw [capHeight, (capRound_spec t).2.2.2.1 h₁ h₂, capShare,
    smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 9 * t - 3 by linarith),
    smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 9 * (1 - t) - 3 by linarith)]
  ring

/-- Near an end the height is linear, up to the share of the depth. -/
lemma capHeight_of_le (d : ℝ) {t : ℝ} (h : t ≤ 4 / 9) :
    capHeight d t = 6 * t + d * smoothTransition (9 * t - 3) := by
  rw [capHeight, (capRound_spec t).2.1 h, capShare,
    smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 9 * (1 - t) - 3 by linarith)]
  ring

/-- The height is symmetric. -/
lemma capHeight_symm (d t : ℝ) : capHeight d (1 - t) = capHeight d t := by
  rw [capHeight, capHeight, capShare, capShare, (capRound_spec t).2.2.2.2, sub_sub_cancel]
  ring

/-- Very near an end the height is linear. -/
lemma capHeight_of_le_third (d : ℝ) {t : ℝ} (h : t ≤ 1 / 3) : capHeight d t = 6 * t := by
  rw [capHeight_of_le d (by linarith), smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The height rises until the middle ninth. -/
lemma capHeight_strictMonoOn {d : ℝ} (hd : 0 ≤ d) :
    StrictMonoOn (capHeight d) (Iic (4 / 9)) := fun s hs t ht hst => by
  rw [capHeight_of_le d hs, capHeight_of_le d ht]
  have := smoothTransition.monotone (show 9 * s - 3 ≤ 9 * t - 3 by linarith)
  nlinarith

/-- In the middle ninth the height lies in a narrow band. -/
lemma capHeight_mem_band (d : ℝ) {t : ℝ} (h₁ : 4 / 9 ≤ t) (h₂ : t ≤ 5 / 9) :
    capHeight d t ∈ Icc (d + 8 / 3) (d + 10 / 3) := by
  obtain ⟨⟨s0, s1⟩, -⟩ := capRound_spec t
  rw [capHeight, capShare, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 9 * t - 3 by linarith),
    smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 9 * (1 - t) - 3 by linarith)]
  constructor <;> nlinarith

/-- The height above the cut is at least that of the cut, with equality at the cuts only. -/
lemma capHeight_ge {d u t : ℝ} (hd : 0 ≤ d) (hu : u ≤ 1 / 6) (ht : t ∈ Icc u (1 - u)) :
    6 * u ≤ capHeight d t ∧ (capHeight d t = 6 * u → t = u ∨ t = 1 - u) := by
  have key : ∀ s, u ≤ s → s ≤ 4 / 9 →
      6 * u ≤ capHeight d s ∧ (capHeight d s = 6 * u → s = u) := fun s h₁ h₂ => by
    rw [← capHeight_of_le_third d (show u ≤ 1 / 3 by linarith)]
    have hu' : u ∈ Iic (4 / 9 : ℝ) := show u ≤ 4 / 9 by linarith
    exact ⟨(capHeight_strictMonoOn hd).monotoneOn hu' h₂ h₁,
      fun e => ((capHeight_strictMonoOn hd).injOn hu' h₂ e.symm).symm⟩
  rcases le_or_gt t (4 / 9) with h | h
  · exact ⟨(key t ht.1 h).1, fun e => .inl ((key t ht.1 h).2 e)⟩
  rcases le_or_gt t (5 / 9) with h' | h'
  · have := (capHeight_mem_band d h.le h').1
    exact ⟨by linarith, fun e => by linarith⟩
  · have hk := key (1 - t) (by linarith [ht.2]) (by linarith)
    rw [capHeight_symm] at hk
    exact ⟨hk.1, fun e => .inr (by linarith [hk.2 e])⟩

/-- The height of a cap is at most ten thirds above its depth. -/
lemma capHeight_le {d : ℝ} (hd : 0 ≤ d) (t : ℝ) :
    capHeight d t ≤ d + 10 / 3 := by
  have key : ∀ s, s ≤ 4 / 9 → capHeight d s ≤ d + 10 / 3 := fun s h => by
    rw [capHeight_of_le d h]
    nlinarith [smoothTransition.le_one (9 * s - 3)]
  rcases le_or_gt t (4 / 9) with h | h
  · exact key t h
  rcases le_or_gt t (5 / 9) with h' | h'
  · exact (capHeight_mem_band d h.le h').2
  · rw [← capHeight_symm]
    exact key _ (by linarith)

/-- A cap reversed is the cap the other way. -/
lemma capCurve_symm (x : Fin n → ℝ) (ν : ℝ) (i j : Fin n) (t : ℝ) :
    capCurve x ν i j (1 - t) = capCurve x ν j i t := by
  rw [capCurve, capCurve, (capTurn_spec t).2.2.2, capHeight_symm, capDepth, capDepth, abs_sub_comm]
  refine Prod.ext ?_ rfl
  ring

/-- The two ends of a cap at the cut. -/
lemma capCurve_cut (x : Fin n → ℝ) (ν : ℝ) (i j : Fin n) {u : ℝ} (hu : u ≤ 1 / 3) :
    capCurve x ν i j u = (x i, ν * (6 * u)) ∧ capCurve x ν i j (1 - u) = (x j, ν * (6 * u)) := by
  have h : ∀ i j, capCurve x ν i j u = (x i, ν * (6 * u)) := fun i j => by
    rw [capCurve, (capTurn_spec u).2.1 (by linarith), capHeight_of_le_third _ hu, mul_zero,
      add_zero]
  exact ⟨h i j, by rw [capCurve_symm]; exact h j i⟩

/-- Caps are smooth. -/
lemma contDiff_capCurve (x : Fin n → ℝ) (ν : ℝ) (i j : Fin n) :
    ContDiff ℝ ∞ (capCurve x ν i j) := by
  have hσ : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun t => smoothTransition (f t) :=
    fun hf => smoothTransition.contDiff.comp hf
  have hs : ContDiff ℝ ∞ capTurn := hσ (by fun_prop)
  have hr : ContDiff ℝ ∞ capRound := ((hσ (by fun_prop)).add (hσ (by fun_prop))).div_const 2
  have hβ : ContDiff ℝ ∞ capShare := (hσ (by fun_prop)).mul (hσ (by fun_prop))
  exact (contDiff_const.add (contDiff_const.mul hs)).prodMk (contDiff_const.mul
    ((contDiff_const.mul (contDiff_id.add
      ((contDiff_const.sub (contDiff_const.mul contDiff_id)).mul hr))).add
        (contDiff_const.mul hβ)))

/-- Caps have no stationary point. -/
lemma deriv_capCurve_ne_zero {x : Fin n → ℝ} (hx : Injective x) {ν : ℝ} (hν : ν ≠ 0) {i j : Fin n}
    (hij : i ≠ j) (t : ℝ) : deriv (capCurve x ν i j) t ≠ 0 := by
  have hdiff := ((contDiff_capCurve x ν i j).differentiable (by simp) t).hasDerivAt
  intro h
  rw [h] at hdiff
  have h1 : HasDerivAt (fun t => x i + (x j - x i) * capTurn t) 0 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdiff
  have h2 : HasDerivAt (fun t => ν * capHeight (capDepth i j) t) 0 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdiff
  have hT : HasDerivAt capTurn (deriv smoothTransition (9 * t - 4) * 9) t :=
    (((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp t
      (((hasDerivAt_id t).const_mul 9).sub_const 4)).congr_deriv (by simp)
  by_cases hmid : 4 / 9 < t ∧ t < 5 / 9
  · have := h1.unique ((hT.const_mul (x j - x i)).const_add (x i))
    have hp := deriv_smoothTransition_pos (show (0 : ℝ) < 9 * t - 4 by linarith [hmid.1])
      (by linarith [hmid.2])
    exact mul_ne_zero (sub_ne_zero.2 fun e => hij (hx e).symm) (by positivity) this.symm
  have hsh : HasDerivAt capShare (deriv smoothTransition (9 * t - 3) * 9 *
      smoothTransition (9 * (1 - t) - 3) + smoothTransition (9 * t - 3) *
        (deriv smoothTransition (9 * (1 - t) - 3) * -9)) t := by
    exact ((((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp t
      (((hasDerivAt_id t).const_mul 9).sub_const 3)).fun_mul
        (((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp t
          ((((hasDerivAt_id t).const_sub 1).const_mul 9).sub_const 3))).congr_deriv (by simp)
  have hR : HasDerivAt capRound ((deriv smoothTransition (3 * (9 * t - 4)) * 27 +
      deriv smoothTransition (3 * (9 * t - 4) - 2) * 27) / 2) t := by
    have hu := (((hasDerivAt_id t).const_mul (9 : ℝ)).sub_const 4).const_mul (3 : ℝ)
    have hd := fun y => ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      y).hasDerivAt
    exact (((hd _).comp t hu).fun_add ((hd _).comp t (hu.sub_const 2))).div_const 2
      |>.congr_deriv (by simp; ring)
  have hg := (((hasDerivAt_id t).fun_add ((((hasDerivAt_id t).const_mul 2).const_sub 1).fun_mul
    hR)).const_mul 6).fun_add (hsh.const_mul (capDepth i j))
  have := h2.unique (hg.const_mul ν)
  rcases not_and_or.1 hmid with ht | ht <;> push Not at ht
  · rw [(capRound_spec t).2.1 ht,
      deriv_smoothTransition_eq_zero (x := 3 * (9 * t - 4)) (by left; linarith),
      deriv_smoothTransition_eq_zero (x := 3 * (9 * t - 4) - 2) (by left; linarith),
      smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 9 * (1 - t) - 3 by linarith),
      deriv_smoothTransition_eq_zero (x := 9 * (1 - t) - 3) (by right; linarith)] at this
    have hm := smoothTransition.monotone.deriv_nonneg (x := 9 * t - 3)
    simp [hν] at this
    nlinarith [abs_nonneg ((i : ℝ) - j), show capDepth i j = 5 * |(i : ℝ) - j| from rfl]
  · rw [(capRound_spec t).2.2.1 ht,
      deriv_smoothTransition_eq_zero (x := 3 * (9 * t - 4)) (by right; linarith),
      deriv_smoothTransition_eq_zero (x := 3 * (9 * t - 4) - 2) (by right; linarith),
      smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 9 * t - 3 by linarith),
      deriv_smoothTransition_eq_zero (x := 9 * t - 3) (by right; linarith)] at this
    have hm := smoothTransition.monotone.deriv_nonneg (x := 9 * (1 - t) - 3)
    simp [hν] at this
    nlinarith [abs_nonneg ((i : ℝ) - j), show capDepth i j = 5 * |(i : ℝ) - j| from rfl]

/-- An arc of a matching over a place covers the whole arc there. -/
lemma rowMap_between (D : PlanarMatching 0 n) {i j : Fin n} (h₁ : min i (rowMap D i) < j)
    (h₂ : j < max i (rowMap D i)) :
    min i (rowMap D i) < rowMap D j ∧ rowMap D j < max i (rowMap D i) := by
  obtain ⟨a, ha, hb⟩ : ∃ a, a = min i (rowMap D i) ∧ rowMap D a = max i (rowMap D i) := by
    rcases le_total i (rowMap D i) with h | h
    · exact ⟨i, (min_eq_left h).symm, (max_eq_right h).symm⟩
    · exact ⟨rowMap D i, (min_eq_right h).symm,
        (rowMap_involutive D i).trans (max_eq_left h).symm⟩
  simp only [← ha, ← hb] at h₁ h₂ ⊢
  have hne : rowMap D j ≠ a := fun e => h₂.ne (by rw [← e, rowMap_involutive])
  have hne' : rowMap D j ≠ rowMap D a := fun e => h₁.ne' ((rowMap_involutive D).injective e)
  refine ⟨(lt_or_gt_of_ne hne).resolve_left fun h => ?_,
    (lt_or_gt_of_ne hne').resolve_right fun h => rowMap_not_separated D a j ⟨h₁, h₂, h⟩⟩
  exact rowMap_not_separated D (rowMap D j) a
    ⟨h, by rw [rowMap_involutive]; exact h₁, by rw [rowMap_involutive]; exact h₂⟩

variable {x : Fin n → ℝ}

/-- A point of the middle ninth of a cap lies strictly between its ends. -/
lemma capTurn_mem_Ioo {t : ℝ} (h₁ : 4 / 9 < t) (h₂ : t < 5 / 9) : capTurn t ∈ Ioo (0 : ℝ) 1 :=
  ⟨smoothTransition.pos_of_pos (by linarith), smoothTransition.lt_one_of_lt_one (by linarith)⟩

/-- The middle ninth of the cap of an arc misses the upright parts of all caps. -/
lemma capCurve_middle_ne (hx : StrictMono x) {ν : ℝ} (hν : ν ≠ 0) (D : PlanarMatching 0 n)
    {i j : Fin n} {s t : ℝ} (hs₁ : 4 / 9 < s) (hs₂ : s < 5 / 9) (ht : t ≤ 4 / 9) :
    capCurve x ν i (rowMap D i) s ≠ capCurve x ν j (rowMap D j) t := by
  intro e
  obtain ⟨l0, l1⟩ := capTurn_mem_Ioo hs₁ hs₂
  have e1 := congrArg Prod.fst e
  simp only [capCurve, (capTurn_spec t).2.1 ht, mul_zero, add_zero] at e1
  have hb : min i (rowMap D i) < j ∧ j < max i (rowMap D i) := by
    rcases lt_or_gt_of_ne (rowMap_ne D i) with h | h
    · have := hx h
      rw [min_eq_right h.le, max_eq_left h.le]
      exact ⟨hx.lt_iff_lt.1 (by nlinarith), hx.lt_iff_lt.1 (by nlinarith)⟩
    · have := hx h
      rw [min_eq_left h.le, max_eq_right h.le]
      exact ⟨hx.lt_iff_lt.1 (by nlinarith), hx.lt_iff_lt.1 (by nlinarith)⟩
  obtain ⟨hc₁, hc₂⟩ := rowMap_between D hb.1 hb.2
  have hd : capDepth j (rowMap D j) + 5 ≤ capDepth i (rowMap D i) := by
    simp only [capDepth]
    have h1 : ((min i (rowMap D i) : Fin n) : ℕ) + 1 ≤ (j : ℕ) := hb.1
    have h2 : (j : ℕ) + 1 ≤ ((max i (rowMap D i) : Fin n) : ℕ) := hb.2
    have h3 : ((min i (rowMap D i) : Fin n) : ℕ) + 1 ≤ (rowMap D j : ℕ) := hc₁
    have h4 : (rowMap D j : ℕ) + 1 ≤ ((max i (rowMap D i) : Fin n) : ℕ) := hc₂
    have r1 : ((min i (rowMap D i) : Fin n) : ℝ) + 1 ≤ j := by exact_mod_cast h1
    have r2 : (j : ℝ) + 1 ≤ ((max i (rowMap D i) : Fin n) : ℝ) := by exact_mod_cast h2
    have r3 : ((min i (rowMap D i) : Fin n) : ℝ) + 1 ≤ (rowMap D j : ℝ) := by exact_mod_cast h3
    have r4 : (rowMap D j : ℝ) + 1 ≤ ((max i (rowMap D i) : Fin n) : ℝ) := by exact_mod_cast h4
    rcases le_total i (rowMap D i) with h | h
    · have : (i : ℝ) ≤ rowMap D i := by exact_mod_cast h
      simp only [min_eq_left h, max_eq_right h] at r1 r2 r3 r4
      rw [abs_of_nonpos (sub_nonpos.2 this)]
      rcases abs_cases ((j : ℝ) - rowMap D j) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
    · have : (rowMap D i : ℝ) ≤ i := by exact_mod_cast h
      simp only [min_eq_right h, max_eq_left h] at r1 r2 r3 r4
      rw [abs_of_nonneg (sub_nonneg.2 this)]
      rcases abs_cases ((j : ℝ) - rowMap D j) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  have hd0 : 0 ≤ capDepth j (rowMap D j) := by rw [capDepth]; positivity
  have h1 := (capHeight_mem_band (capDepth i (rowMap D i)) hs₁.le hs₂.le).1
  have h2 := mul_left_cancel₀ hν (congrArg Prod.snd e : ν * _ = ν * _)
  rw [capHeight_of_le _ ht] at h2
  nlinarith [smoothTransition.le_one (9 * t - 3)]

/-- The caps of a matching meet only where they are the same. -/
lemma capCurve_inj (hx : StrictMono x) {ν : ℝ} (hν : ν ≠ 0) (D : PlanarMatching 0 n)
    {i j : Fin n} {s t : ℝ} (e : capCurve x ν i (rowMap D i) s = capCurve x ν j (rowMap D j) t) :
    (j = i ∧ t = s) ∨ (j = rowMap D i ∧ t = 1 - s) := by
  have hd : ∀ k, 0 ≤ capDepth k (rowMap D k) := fun k => by rw [capDepth]; positivity
  have low : ∀ {i j : Fin n} {s t : ℝ}, s ≤ 4 / 9 → t ≤ 4 / 9 →
      capCurve x ν i (rowMap D i) s = capCurve x ν j (rowMap D j) t → j = i ∧ t = s := by
    intro i j s t hs ht e
    have e1 := congrArg Prod.fst e
    simp only [capCurve, (capTurn_spec t).2.1 ht, (capTurn_spec s).2.1 hs, mul_zero, add_zero]
      at e1
    obtain rfl := hx.injective e1
    exact ⟨rfl, ((capHeight_strictMonoOn (hd i)).injOn hs ht
      (mul_left_cancel₀ hν (congrArg Prod.snd e : ν * _ = ν * _))).symm⟩
  have flip : ∀ k r, capCurve x ν k (rowMap D k) r =
      capCurve x ν (rowMap D k) (rowMap D (rowMap D k)) (1 - r) := fun k r => by
    rw [rowMap_involutive, capCurve_symm]
  by_cases hs : 4 / 9 < s ∧ s < 5 / 9
  · by_cases ht : 4 / 9 < t ∧ t < 5 / 9
    · have hb := capHeight_mem_band (capDepth i (rowMap D i)) hs.1.le hs.2.le
      have hb' := capHeight_mem_band (capDepth j (rowMap D j)) ht.1.le ht.2.le
      have e2 := mul_left_cancel₀ hν (congrArg Prod.snd e : ν * _ = ν * _)
      obtain ⟨s0, s1⟩ := capTurn_mem_Ioo hs.1 hs.2
      obtain ⟨t0, t1⟩ := capTurn_mem_Ioo ht.1 ht.2
      have e1 := congrArg Prod.fst e
      simp only [capCurve] at e1
      have hw : |(i : ℝ) - rowMap D i| = |(j : ℝ) - rowMap D j| := by
        obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ℝ) = |(i : ℝ) - rowMap D i| - |(j : ℝ) - rowMap D j| :=
          ⟨|(i : ℤ) - (rowMap D i : ℤ)| - |(j : ℤ) - (rowMap D j : ℤ)|, by push_cast; ring⟩
        have h₁ : (5 : ℝ) * m < 1 := by
          rw [hm]; simp only [capDepth] at hb hb' e2; linarith [hb.1, hb'.2, e2]
        have h₂ : -1 < (5 : ℝ) * m := by
          rw [hm]; simp only [capDepth] at hb hb' e2; linarith [hb.2, hb'.1, e2]
        have : m = 0 := by
          have a1 : 5 * m < 1 := by exact_mod_cast h₁
          have a2 : -1 < 5 * m := by exact_mod_cast h₂
          omega
        rw [this] at hm
        push_cast at hm
        linarith
      have hij : j = i ∨ j = rowMap D i := by
        -- neither place of one arc lies under the other arc
        have hnot : ∀ k l : Fin n, |(k : ℝ) - rowMap D k| = |(l : ℝ) - rowMap D l| →
            ¬(min k (rowMap D k) < l ∧ l < max k (rowMap D k)) := by
          rintro k l hkl ⟨h₁, h₂⟩
          obtain ⟨h₃, h₄⟩ := rowMap_between D h₁ h₂
          have hk : ∀ p q : ℕ, ((max p q - min p q : ℕ) : ℝ) = |(p : ℝ) - q| := fun p q => by
            rcases le_total p q with h | h
            · rw [max_eq_right h, min_eq_left h, Nat.cast_sub h,
                abs_of_nonpos (sub_nonpos.2 (Nat.cast_le.2 h)), neg_sub]
            · rw [max_eq_left h, min_eq_right h, Nat.cast_sub h,
                abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h))]
          rw [← hk, ← hk, Nat.cast_inj] at hkl
          simp only [Fin.lt_def, Fin.coe_min, Fin.coe_max] at h₁ h₂ h₃ h₄ hkl
          omega
        have c₁ := hnot i j hw
        have c₂ := hnot i (rowMap D j) (by rw [rowMap_involutive, hw, abs_sub_comm])
        have c₃ := hnot j i hw.symm
        by_contra hne
        push Not at hne
        have d₁ : rowMap D j ≠ i := fun h => hne.2 (by rw [← h, rowMap_involutive])
        have d₂ : rowMap D j ≠ rowMap D i := fun h => hne.1 ((rowMap_involutive D).injective h)
        have d₃ := rowMap_ne D i
        have d₄ := rowMap_ne D j
        have hsep : max i (rowMap D i) < min j (rowMap D j) ∨
            max j (rowMap D j) < min i (rowMap D i) := by
          simp only [Fin.lt_def, Fin.coe_min, Fin.coe_max, ne_eq, Fin.ext_iff]
            at c₁ c₂ c₃ hne d₁ d₂ d₃ d₄ ⊢
          omega
        have hbd : ∀ (k : Fin n) {r : ℝ}, 0 ≤ r → r ≤ 1 →
            x k + (x (rowMap D k) - x k) * r ∈
              Icc (x (min k (rowMap D k))) (x (max k (rowMap D k))) := fun k r h0 h1 => by
          rcases le_total k (rowMap D k) with h | h
          · rw [min_eq_left h, max_eq_right h]
            have := hx.monotone h
            constructor <;> nlinarith
          · rw [min_eq_right h, max_eq_left h]
            have := hx.monotone h
            constructor <;> nlinarith
        have bi := hbd i s0.le s1.le
        have bj := hbd j t0.le t1.le
        rw [e1] at bi
        rcases hsep with h | h <;> have := hx h <;> linarith [bi.1, bi.2, bj.1, bj.2]
      have hsmono : ∀ {a b : ℝ}, 4 / 9 < a → a < 5 / 9 → 4 / 9 < b → b < 5 / 9 →
          capTurn a = capTurn b → a = b := fun {a b} ha ha' hb hb' h => by
        have := smoothTransition_strictMonoOn.injOn
          (show 9 * a - 4 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
          (show 9 * b - 4 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩) h
        linarith
      have hne : x (rowMap D i) - x i ≠ 0 :=
        sub_ne_zero.2 fun h => rowMap_ne D i (hx.injective h)
      rcases hij with rfl | rfl
      · exact .inl ⟨rfl, hsmono ht.1 ht.2 hs.1 hs.2
          (mul_left_cancel₀ hne (by linarith))⟩
      · rw [rowMap_involutive] at e1
        refine .inr ⟨rfl, hsmono ht.1 ht.2 (by linarith [hs.2]) (by linarith [hs.1]) ?_⟩
        rw [(capTurn_spec s).2.2.2]
        exact mul_left_cancel₀ hne (by linarith)
    · rcases not_and_or.1 ht with h | h <;> push Not at h
      · exact absurd e (capCurve_middle_ne hx hν D hs.1 hs.2 h)
      · rw [flip j t] at e
        exact absurd e (capCurve_middle_ne hx hν D hs.1 hs.2 (by linarith))
  · by_cases ht : 4 / 9 < t ∧ t < 5 / 9
    · rcases not_and_or.1 hs with h | h <;> push Not at h
      · exact absurd e.symm (capCurve_middle_ne hx hν D ht.1 ht.2 h)
      · rw [flip i s] at e
        exact absurd e.symm (capCurve_middle_ne hx hν D ht.1 ht.2 (by linarith))
    · rcases not_and_or.1 hs with h | h <;> rcases not_and_or.1 ht with h' | h' <;>
        push Not at h h'
      · exact .inl (low h h' e)
      · rw [flip j t] at e
        obtain ⟨hj, ht'⟩ := low h (by linarith) e
        exact .inr ⟨by rw [← hj, rowMap_involutive], by linarith⟩
      · rw [flip i s] at e
        exact .inr (low (by linarith) h' e)
      · rw [flip i s, flip j t] at e
        obtain ⟨hj, ht'⟩ := low (by linarith) (by linarith) e
        exact .inl ⟨(rowMap_involutive D).injective hj, by linarith⟩

/-- An arc of a matching of a row joins places of different parity. -/
lemma even_rowMap_iff (D : PlanarMatching 0 n) (i : Fin n) :
    Even (rowMap D i : ℕ) ↔ ¬Even (i : ℕ) := by
  wlog h : i < rowMap D i generalizing i
  · have h' := lt_of_le_of_ne (not_lt.1 h) (rowMap_ne D i)
    have := this (rowMap D i) (by rw [rowMap_involutive]; exact h')
    rw [rowMap_involutive] at this
    tauto
  have hz : (∑ _j ∈ Finset.Ioo i (rowMap D i), (1 : ZMod 2)) = 0 := by
    refine Finset.sum_involution (fun j _ => rowMap D j) (fun _ _ => by decide)
      (fun j _ _ => rowMap_ne D j) (fun j hj => ?_) (fun j _ => rowMap_involutive D j)
    simp only [Finset.mem_Ioo] at hj ⊢
    have := rowMap_between D (i := i) (j := j) (by rw [min_eq_left h.le]; exact hj.1)
      (by rw [max_eq_right h.le]; exact hj.2)
    rwa [min_eq_left h.le, max_eq_right h.le] at this
  rw [Finset.sum_const, Fin.card_Ioo, nsmul_one, ZMod.natCast_eq_zero_iff_even] at hz
  have h' : (i : ℕ) < rowMap D i := h
  rw [Nat.even_iff] at hz ⊢
  rw [Nat.even_iff]
  omega

/-- The successor along two matchings: that of the first at even places, of the second at odd. -/
def capSucc (a b : PlanarMatching 0 n) : Equiv.Perm (Fin n) where
  toFun i := if Even (i : ℕ) then rowMap a i else rowMap b i
  invFun i := if Even (i : ℕ) then rowMap b i else rowMap a i
  left_inv i := by
    by_cases h : Even (i : ℕ) <;> simp [h, even_rowMap_iff, rowMap_involutive _ i]
  right_inv i := by
    by_cases h : Even (i : ℕ) <;> simp [h, even_rowMap_iff, rowMap_involutive _ i]

/-- The flat framed piece over the cap that leaves a place: below the row at even places. -/
def capPiece (x : Fin n → ℝ) (a b : PlanarMatching 0 n) (i : Fin n) (p : ℝ × ℝ) : Space × Space :=
  ((!₂[(capCurve x (if Even (i : ℕ) then -1 else 1) i (capSucc a b i) p.2).1,
      (capCurve x (if Even (i : ℕ) then -1 else 1) i (capSucc a b i) p.2).2, 0] : Space), vertical)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : ManifoldOrientation I M} {φ : Space → M}

/-- The flat lift of a point of the plane. -/
lemma mem_planarLift {T : Set (ℝ × ℝ)} {q : Space × Space} :
    q ∈ planarLift T ↔ ∃ p ∈ T, q = ((!₂[p.1, p.2, 0] : Space), vertical) := by
  constructor
  · rintro ⟨h, h2, hv⟩
    exact ⟨_, h, Prod.ext (by ext i; fin_cases i <;> simp [h2]) hv⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨by simpa using hp, by simp, rfl⟩

/-- Two matchings drawn below and above the row close up to a flat framed link. -/
theorem exists_link_capSet (hφ : IsPositiveEmbedding o φ) (hx : StrictMono x)
    (a b : PlanarMatching 0 n) :
    ∃ L : FramedLink I M, L.support =
      framed I φ '' planarLift (capSet x (-1) 0 (rowMap a) ∪ capSet x 1 0 (rowMap b)) := by
  let ν : Fin n → ℝ := fun i => if Even (i : ℕ) then -1 else 1
  let P : Fin n → ℝ × ℝ → TangentBundle I M := fun i p => framed I φ (capPiece x a b i p)
  have hν : ∀ i, ν i ≠ 0 := fun i => by dsimp [ν]; split <;> norm_num
  have hνs : ∀ i, ν (capSucc a b i) = -ν i := fun i => by
    by_cases h : Even (i : ℕ) <;> simp [ν, capSucc, h, even_rowMap_iff]
  have hne : ∀ i, i ≠ capSucc a b i := fun i => by
    show i ≠ if _ then _ else _
    split <;> exact (rowMap_ne _ i).symm
  have hpos : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (!₂[(capCurve x (ν i) i (capSucc a b i) p.2).1,
        (capCurve x (ν i) i (capSucc a b i) p.2).2, 0] : Space) := fun i => by
    have h := (contDiff_capCurve x (ν i) i (capSucc a b i)).comp
      (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ))
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    exacts [h.fst, h.snd, contDiff_const]
  have hP : IsPieceFamily (capSucc a b) P := by
    refine ⟨fun i => (contMDiff_chartPoint hφ (hpos i) contDiff_const).contMDiffOn,
      fun i s τ hτ => ?_, fun i s t _ => ?_, fun s i j σ hσ τ hτ e => ?_⟩
    · obtain ⟨h₁, h₂⟩ := abs_lt.1 hτ
      have e₁ : capCurve x (ν i) i (capSucc a b i) (1 + τ) =
          capCurve x (ν (capSucc a b i)) (capSucc a b i) (capSucc a b (capSucc a b i)) τ := by
        rw [show (1 : ℝ) + τ = 1 - -τ by ring,
          (capCurve_cut x (ν i) i _ (show -τ ≤ 1 / 3 by linarith)).2,
          (capCurve_cut x _ _ _ (show τ ≤ 1 / 3 by linarith)).1, hνs]
        ring_nf
      simp only [P, capPiece, ν] at e₁ ⊢
      rw [e₁]
    · refine linearIndependent_chartPoint hφ (U := fun _ => vertical)
        (((hpos i).comp (contDiff_prodMk_right s)).differentiable (by simp) t) ?_
      have hc :=
        ((contDiff_capCurve x (ν i) i (capSucc a b i)).differentiable (by simp) t).hasDerivAt
      have hd : HasDerivAt (fun u => (!₂[(capCurve x (ν i) i (capSucc a b i) u).1,
          (capCurve x (ν i) i (capSucc a b i) u).2, 0] : Space))
          (!₂[(deriv (capCurve x (ν i) i (capSucc a b i)) t).1,
            (deriv (capCurve x (ν i) i (capSucc a b i)) t).2, 0] : Space) t :=
        LineKink.hasDerivAt_of_coords fun k => by
          fin_cases k
          exacts [(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hc,
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hc, hasDerivAt_const t 0]
      show LinearIndependent ℝ ![deriv (fun u => (!₂[(capCurve x (ν i) i (capSucc a b i) u).1,
        (capCurve x (ν i) i (capSucc a b i) u).2, 0] : Space)) t, vertical]
      rw [hd.deriv, LinearIndependent.pair_iff]
      intro k l hkl
      have e0 := congrArg (fun v : Space => v 0) hkl
      have e1 := congrArg (fun v : Space => v 1) hkl
      have e2 := congrArg (fun v : Space => v 2) hkl
      simp [vertical] at e0 e1 e2
      refine ⟨by_contra fun hk => ?_, e2⟩
      exact deriv_capCurve_ne_zero hx.injective (hν i) (hne i) t
        (Prod.ext (e0.resolve_left hk) (e1.resolve_left hk))
    · have e' := hφ.1.injective e
      have e₀ : capCurve x (ν i) i (capSucc a b i) σ = capCurve x (ν j) j (capSucc a b j) τ :=
        Prod.ext (by simpa [P, capPiece, ν] using congrArg (fun v : Space => v 0) e')
          (by simpa [P, capPiece, ν] using congrArg (fun v : Space => v 1) e')
      have hσ' : σ ∈ Icc (0 : ℝ) (1 - 0) := ⟨hσ.1, by linarith [hσ.2]⟩
      have hτ' : τ ∈ Icc (0 : ℝ) (1 - 0) := ⟨hτ.1, by linarith [hτ.2]⟩
      have hd : ∀ k l : Fin n, 0 ≤ capDepth k l := fun k l => by rw [capDepth]; positivity
      by_cases hp : (Even (i : ℕ) ↔ Even (j : ℕ))
      · obtain ⟨c, hc, hci, hcj⟩ : ∃ c : PlanarMatching 0 n, (c = a ∨ c = b) ∧
            capSucc a b i = rowMap c i ∧ capSucc a b j = rowMap c j := by
          by_cases h : Even (i : ℕ)
          · exact ⟨a, .inl rfl, by simp [capSucc, h], by simp [capSucc, hp.1 h]⟩
          · exact ⟨b, .inr rfl, by simp [capSucc, h], by simp [capSucc, mt hp.2 h]⟩
        rw [hci, hcj, show ν j = ν i by simp [ν, hp]] at e₀
        rcases capCurve_inj hx (hν i) c e₀ with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
        · exact ⟨rfl, rfl⟩
        · rw [even_rowMap_iff] at hp
          tauto
      · have h₁ := capHeight_ge (hd i (capSucc a b i)) (by norm_num) hσ'
        have h₂ := capHeight_ge (hd j (capSucc a b j)) (by norm_num) hτ'
        have e2 : ν i * capHeight _ σ = ν j * capHeight _ τ := congrArg Prod.snd e₀
        have hν' : ν j = -ν i := by
          by_cases h : Even (i : ℕ) <;> simp [ν, h] at hp ⊢ <;> simp [hp]
        rw [hν', neg_mul, ← mul_neg] at e2
        have e3 := mul_left_cancel₀ (hν i) e2
        have hσ0 : σ = 0 := (h₁.2 (by linarith [h₁.1, h₂.1])).resolve_right (by linarith [hσ.2])
        have hτ0 : τ = 0 := (h₂.2 (by linarith [h₁.1, h₂.1])).resolve_right (by linarith [hτ.2])
        subst hσ0 hτ0
        rw [(capCurve_cut x _ i _ (by norm_num)).1, (capCurve_cut x _ j _ (by norm_num)).1] at e₀
        exact ⟨hx.injective (congrArg Prod.fst e₀), rfl⟩
  obtain ⟨L, hL⟩ := hP.exists_framedLink 0
  refine ⟨L, hL.trans ?_⟩
  ext z
  simp only [mem_iUnion, mem_image, mem_planarLift, P]
  constructor
  · rintro ⟨i, t, ht, rfl⟩
    refine ⟨_, ⟨capCurve x (ν i) i (capSucc a b i) t, ?_, rfl⟩, rfl⟩
    by_cases h : Even (i : ℕ)
    · exact .inl (mem_iUnion.2 ⟨i, t, by simpa using ht, by simp [ν, capSucc, h]⟩)
    · exact .inr (mem_iUnion.2 ⟨i, t, by simpa using ht, by simp [ν, capSucc, h]⟩)
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    simp only [capPiece]
    rcases hp with hp | hp <;> obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp <;>
      rw [sub_zero] at ht <;> by_cases h : Even (i : ℕ)
    · exact ⟨i, t, ht, by simp [capSucc, h]⟩
    · refine ⟨rowMap a i, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      simp [capSucc, h, even_rowMap_iff, rowMap_involutive _ i, capCurve_symm]
    · refine ⟨rowMap b i, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      simp [capSucc, h, even_rowMap_iff, rowMap_involutive _ i, capCurve_symm]
    · exact ⟨i, t, ht, by simp [capSucc, h]⟩

/-- The caps of the two ends of an arc are the same, and other caps are disjoint from it. -/
lemma image_capCurve_rowMap (hx : StrictMono x) {ν : ℝ} (hν : ν ≠ 0) (D : PlanarMatching 0 n)
    (u : ℝ) (i : Fin n) :
    capCurve x ν (rowMap D i) (rowMap D (rowMap D i)) '' Icc u (1 - u) =
      capCurve x ν i (rowMap D i) '' Icc u (1 - u) ∧
    ∀ j, j ≠ i → j ≠ rowMap D i → Disjoint (capCurve x ν i (rowMap D i) '' Icc u (1 - u))
      (capCurve x ν j (rowMap D j) '' Icc u (1 - u)) := by
  refine ⟨?_, fun j hj hj' => Set.disjoint_left.2 ?_⟩
  · rw [rowMap_involutive D i]
    ext p
    constructor <;> rintro ⟨t, ht, rfl⟩ <;>
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, capCurve_symm _ _ _ _ _⟩
  · rintro _ ⟨s, -, rfl⟩ ⟨t, -, e⟩
    rcases capCurve_inj hx hν D e.symm with ⟨h, -⟩ | ⟨h, -⟩
    exacts [hj h, hj' h]

/-- A cap above the cuts lies within the depth of the row and reaches the cuts at its ends only. -/
lemma capHeight_bounds {u : ℝ} (hu : u ≤ 1 / 6) (i j : Fin n) {t : ℝ}
    (ht : t ∈ Icc u (1 - u)) :
    capHeight (capDepth i j) t ∈ Ico (6 * u) (5 * n + 4) ∧
      (capHeight (capDepth i j) t = 6 * u → t = u ∨ t = 1 - u) := by
  have hd : (0 : ℝ) ≤ capDepth i j := by rw [capDepth]; positivity
  have hn : capDepth i j ≤ 5 * n := by
    have h₁ : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    have h₂ : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    have h₃ : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have h₄ : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    rw [capDepth]
    rcases abs_cases ((i : ℝ) - j) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  have h := capHeight_ge hd hu ht
  have := capHeight_le hd t
  exact ⟨⟨h.1, by linarith⟩, h.2⟩

/-- The caps of a matching below the cuts are a tangle from no points to the row. -/
theorem isPlanarTangle_capSet_below (hx : StrictMono x) (D : PlanarMatching 0 n) {u : ℝ}
    (hu : u ≤ 1 / 6) :
    IsPlanarTangle Fin.elim0 x (-(5 * n + 4)) (-(6 * u)) (capSet x (-1) u (rowMap D)) D 0 := by
  have hν : (-1 : ℝ) ≠ 0 := by norm_num
  refine ⟨⟨Sum.elim Fin.elim0 fun i => capCurve x (-1) i (rowMap D i) '' Icc u (1 - u),
    fun i => i.elim0, ?_, ?_, fun i => i.elim0, ?_, fun _ i => i.elim0, fun i => i.elim0⟩⟩
  · ext p
    simp [capSet]
  · rintro (k | i)
    · exact k.elim0
    obtain ⟨hsame, -⟩ := image_capCurve_rowMap hx hν D u i
    refine ⟨isCompact_Icc.image (contDiff_capCurve _ _ _ _).continuous,
      (isConnected_Icc (by linarith)).image _ (contDiff_capCurve _ _ _ _).continuous.continuousOn,
      ⟨u, ⟨le_rfl, by linarith⟩, ?_⟩, by simpa [partner_inr_eq] using hsame, ?_⟩
    · rw [(capCurve_cut x _ _ _ (by linarith)).1]
      simp [stripEnd]
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := capHeight_bounds hu i (rowMap D i) ht
      have e₂ : (capCurve x (-1) i (rowMap D i) t).2 =
          -capHeight (capDepth i (rowMap D i)) t := neg_one_mul _
      refine ⟨⟨by rw [e₂]; linarith, by rw [e₂]; linarith⟩, fun h => ?_⟩
      rw [e₂] at h
      obtain ⟨hl, hr⟩ := capCurve_cut x (-1) i (rowMap D i) (show u ≤ 1 / 3 by linarith)
      rcases h₃ (h.elim (fun h => by linarith) fun h => by linarith) with e | e <;> rw [e]
      · exact .inl (hl.trans (by simp [stripEnd]))
      · exact .inr (hr.trans (by simp [stripEnd, partner_inr_eq]))
  · rintro (k | i) (l | j) h₁ h₂
    iterate 3 first | exact k.elim0 | exact l.elim0
    exact (image_capCurve_rowMap hx hν D u i).2 j (fun h => h₁ (by rw [h]))
      (fun h => h₂ (by rw [h, partner_inr_eq]))

/-- The caps of a matching above the cuts are a tangle from the row to no points. -/
theorem isPlanarTangle_capSet_above (hx : StrictMono x) (D : PlanarMatching 0 n) {u : ℝ}
    (hu : u ≤ 1 / 6) :
    IsPlanarTangle x Fin.elim0 (6 * u) (5 * n + 4) (capSet x 1 u (rowMap D)) D.reflect 0 := by
  refine ⟨⟨Sum.elim (fun i => capCurve x 1 i (rowMap D i) '' Icc u (1 - u)) Fin.elim0,
    fun i => i.elim0, ?_, ?_, fun i => i.elim0, ?_, fun _ i => i.elim0, fun i => i.elim0⟩⟩
  · ext p
    simp [capSet]
  · rintro (i | k)
    swap
    · exact k.elim0
    obtain ⟨hsame, -⟩ := image_capCurve_rowMap hx one_ne_zero D u i
    refine ⟨isCompact_Icc.image (contDiff_capCurve _ _ _ _).continuous,
      (isConnected_Icc (by linarith)).image _ (contDiff_capCurve _ _ _ _).continuous.continuousOn,
      ⟨u, ⟨le_rfl, by linarith⟩, ?_⟩, by simpa [reflect, partner_inr_eq] using hsame, ?_⟩
    · rw [(capCurve_cut x _ _ _ (by linarith)).1]
      simp [stripEnd]
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := capHeight_bounds hu i (rowMap D i) ht
      have e₂ : (capCurve x 1 i (rowMap D i) t).2 =
          capHeight (capDepth i (rowMap D i)) t := one_mul _
      refine ⟨⟨by rw [e₂]; linarith, by rw [e₂]; linarith⟩, fun h => ?_⟩
      rw [e₂] at h
      obtain ⟨hl, hr⟩ := capCurve_cut x 1 i (rowMap D i) (show u ≤ 1 / 3 by linarith)
      rcases h₃ (h.elim (fun h => by linarith) fun h => by linarith) with e | e <;> rw [e]
      · exact .inl (hl.trans (by simp [stripEnd]))
      · exact .inr (hr.trans (by simp [stripEnd, reflect, partner_inr_eq]))
  · rintro (i | k) (j | l) h₁ h₂
    rotate_left
    · exact l.elim0
    · exact k.elim0
    · exact k.elim0
    exact (image_capCurve_rowMap hx one_ne_zero D u i).2 j (fun h => h₁ (by rw [h]))
      (fun h => h₂ (by simp [reflect, h, partner_inr_eq]))

end Canon.Skein.Encircling
