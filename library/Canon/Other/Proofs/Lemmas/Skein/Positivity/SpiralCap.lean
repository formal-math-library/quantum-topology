import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.ModelFunctions
import Canon.Other.Proofs.Lemmas.Skein.Positivity.SpiralShape

/-!
# Halves of a symmetric loop closed by a cap

At a crossing of a symmetric loop near which the abscissa is linear, the part of the loop on either
side is closed up by a cap: the ordinate stops short of that of the crossing by the width of a
smoothing. The capped halves are symmetric loops, and the width may be changed to one that is
strictly monotone, so that the ordinate increases again.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

/-- A width of a cap: the absolute value away from zero, nonnegative and small near zero. -/
structure IsCapWidth (C : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ C
  neg : ∀ w, C (-w) = C w
  of_le_abs : ∀ w, 1 / 16 ≤ |w| → C w = |w|
  nonneg : ∀ w, 0 ≤ C w
  lt_half : ∀ w, |w| < 1 / 2 → C w < 1 / 2

lemma isCapWidth_bendWidth : IsCapWidth bendWidth where
  contDiff := contDiff_bendWidth
  neg := bendWidth_neg
  of_le_abs _ := bendWidth_of_le_abs
  nonneg w := (bendWidth_pos w).le
  lt_half w hw := by
    rcases le_or_gt (1 / 16) |w| with h | h
    · rwa [bendWidth_of_le_abs h]
    · linarith [bendWidth_le w]

lemma bendCap_nonneg (w : ℝ) : 0 ≤ bendCap w := div_nonneg (roundedAbs_nonneg _) (by norm_num)

lemma isCapWidth_bendCap : IsCapWidth bendCap where
  contDiff := contDiff_bendCap
  neg := bendCap_neg
  of_le_abs _ := bendCap_of_le_abs
  nonneg := bendCap_nonneg
  lt_half w hw := (bendCap_le_abs w).trans_lt hw

lemma deriv_bendCap_pos {w : ℝ} (hw : 0 < w) : 0 < deriv bendCap w := by
  have hT := (Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
  have hr : HasDerivAt roundedAbs ((2 * Real.smoothTransition (8 * w + 1 / 2) - 1) +
      8 * w * (2 * deriv Real.smoothTransition (8 * w + 1 / 2))) (8 * w) := by
    have h := (((hT (8 * w + 1 / 2)).hasDerivAt.comp_add_const
      (8 * w) (1 / 2)).const_mul 2).sub_const 1
    exact ((hasDerivAt_id (8 * w)).mul h).congr_deriv (by simp)
  have h : HasDerivAt bendCap _ w :=
    (hr.comp w ((hasDerivAt_id w).const_mul (8 : ℝ))).div_const 8
  rw [h.deriv]
  have h1 := half_lt_smoothTransition (show 0 < 8 * w by linarith)
  have h2 := Real.smoothTransition.monotone.deriv_nonneg (x := 8 * w + 1 / 2)
  have : 0 ≤ 8 * w * (2 * deriv Real.smoothTransition (8 * w + 1 / 2)) := by positivity
  linarith

lemma IsCapWidth.mix {C C' : ℝ → ℝ} (h : IsCapWidth C) (h' : IsCapWidth C') {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : IsCapWidth fun w => (1 - t) * C w + t * C' w where
  contDiff := (contDiff_const.mul h.contDiff).add (contDiff_const.mul h'.contDiff)
  neg w := by rw [h.neg, h'.neg]
  of_le_abs w hw := by rw [h.of_le_abs w hw, h'.of_le_abs w hw]; ring
  nonneg w := add_nonneg (mul_nonneg (by linarith) (h.nonneg w)) (mul_nonneg h0 (h'.nonneg w))
  lt_half w hw := by
    rcases h0.eq_or_lt with rfl | h0
    · simpa using h.lt_half w hw
    · nlinarith [mul_le_mul_of_nonneg_left (h.lt_half w hw).le (sub_nonneg.2 h1),
        mul_lt_mul_of_pos_left (h'.lt_half w hw) h0]

namespace SymmetricLoop

/-- A loop that is linear near a crossing. -/
structure IsLinearAt (L : SymmetricLoop) (v₀ r : ℝ) (a : ℝ) (m : ℤ) : Prop where
  pos : 0 < r
  lt : r < v₀
  lt_one : v₀ + r < 1
  slope_ne : a ≠ 0
  slope_small : |a| * r < 1 / 2
  eq : ∀ v, |v - v₀| < r → L.x v = m + a * (v - v₀)

/-- The parameter of the ordinate on a cap, towards the side of the sign `ε`. -/
def capParam (v₀ r ε : ℝ) (C : ℝ → ℝ) (u : ℝ) : ℝ :=
  if |u - v₀| < r / 8 then v₀ + ε * (r / 4) * C (4 * (u - v₀) / r) else u

variable {v₀ r ε a : ℝ} {m : ℤ} {C : ℝ → ℝ}

lemma cap_width_eq (hC : IsCapWidth C) (hr : 0 < r) {u : ℝ} (h : r / 64 ≤ |u - v₀|) :
    r / 4 * C (4 * (u - v₀) / r) = |u - v₀| := by
  rw [hC.of_le_abs _ (by
    rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      le_div_iff₀ hr]; linarith), abs_div, abs_mul, abs_of_pos hr,
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  field_simp

lemma abs_scaled_lt (hr : 0 < r) {u : ℝ} (h : |u - v₀| < r / 8) :
    |4 * (u - v₀) / r| < 1 / 2 := by
  rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_lt_iff₀ hr]
  linarith

lemma capParam_near (hC : IsCapWidth C) (hr : 0 < r) (hε : ε = 1 ∨ ε = -1) {u : ℝ}
    (h : 0 ≤ ε * (u - v₀)) :
    capParam v₀ r ε C u = if |u - v₀| < r / 64 then v₀ + ε * (r / 4) * C (4 * (u - v₀) / r)
      else u := by
  unfold capParam
  split_ifs with h1 h2 h2
  · rfl
  · rw [mul_assoc, cap_width_eq hC hr (not_lt.1 h2)]
    rcases hε with rfl | rfl
    · rw [abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith)]; ring
  · linarith
  · rfl

lemma contDiffAt_capParam (hC : IsCapWidth C) (hr : 0 < r) (hε : ε = 1 ∨ ε = -1) {u : ℝ}
    (h : 0 ≤ ε * (u - v₀)) : ContDiffAt ℝ ∞ (capParam v₀ r ε C) u := by
  have hf : ContDiff ℝ ∞ fun u => v₀ + ε * (r / 4) * C (4 * (u - v₀) / r) :=
    contDiff_const.add (contDiff_const.mul (hC.contDiff.comp (by fun_prop)))
  rcases lt_or_ge |u - v₀| (r / 8) with h1 | h1
  · refine hf.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(show Continuous fun u : ℝ => |u - v₀| by fun_prop).continuousAt.eventually
      (gt_mem_nhds h1)] with v hv
    exact if_pos hv
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    have hpos : r / 16 < ε * (u - v₀) := by
      rcases hε with rfl | rfl
      · rw [one_mul] at h ⊢; rw [abs_of_nonneg h] at h1; linarith
      · rw [neg_one_mul] at h ⊢; rw [abs_of_nonpos (by linarith)] at h1; linarith
    filter_upwards [(show Continuous fun u : ℝ => ε * (u - v₀) by fun_prop).continuousAt.eventually
      (lt_mem_nhds hpos)] with v hv
    rw [capParam_near hC hr hε (by linarith), id, if_neg]
    rcases hε with rfl | rfl
    · rw [one_mul] at hv; rw [abs_of_nonneg (by linarith)]; linarith
    · rw [neg_one_mul] at hv; rw [abs_of_nonpos (by linarith)]; linarith

lemma deriv_capParam_pos (hr : 0 < r) (hε : ε = 1 ∨ ε = -1) {u : ℝ} (h : 0 < ε * (u - v₀)) :
    0 < deriv (capParam v₀ r ε bendCap) u := by
  rcases lt_or_ge |u - v₀| (r / 8) with h1 | h1
  · have he : capParam v₀ r ε bendCap =ᶠ[𝓝 u]
        fun v => v₀ + r / 4 * bendCap (4 * (ε * (v - v₀)) / r) * ε := by
      filter_upwards [(show Continuous fun u : ℝ => |u - v₀| by fun_prop).continuousAt.eventually
        (gt_mem_nhds h1)] with v hv
      rw [capParam, if_pos hv]
      rcases hε with rfl | rfl
      · simp only [one_mul]; ring
      · rw [show 4 * (-1 * (v - v₀)) / r = -(4 * (v - v₀) / r) by ring, bendCap_neg]; ring
    rw [he.deriv_eq]
    have hd : HasDerivAt (fun v : ℝ => 4 * (ε * (v - v₀)) / r) (4 * (ε * 1) / r) u :=
      ((((hasDerivAt_id u).sub_const v₀).const_mul ε).const_mul 4).div_const r
    have hb : HasDerivAt (fun v => v₀ + r / 4 * bendCap (4 * (ε * (v - v₀)) / r) * ε)
        (r / 4 * (deriv bendCap (4 * (ε * (u - v₀)) / r) * (4 * (ε * 1) / r)) * ε) u :=
      (((((contDiff_bendCap.differentiable (by simp) _).hasDerivAt.comp u hd).const_mul
        (r / 4)).mul_const ε).const_add v₀)
    rw [hb.deriv]
    have := deriv_bendCap_pos (show 0 < 4 * (ε * (u - v₀)) / r by positivity)
    rw [show r / 4 * (deriv bendCap (4 * (ε * (u - v₀)) / r) * (4 * (ε * 1) / r)) * ε =
      deriv bendCap (4 * (ε * (u - v₀)) / r) * (ε * ε) by field_simp,
      show ε * ε = 1 by rcases hε with rfl | rfl <;> norm_num, mul_one]
    exact this
  · have he : capParam v₀ r ε bendCap =ᶠ[𝓝 u] id := by
      filter_upwards [(show Continuous fun u : ℝ => |u - v₀| by fun_prop).continuousAt.eventually
          (lt_mem_nhds (show r / 64 < |u - v₀| by linarith)),
        (show Continuous fun u : ℝ => ε * (u - v₀) by fun_prop).continuousAt.eventually
          (lt_mem_nhds h)] with v hv hv'
      rw [capParam_near isCapWidth_bendCap hr hε hv'.le, if_neg hv.le.not_gt]
      rfl
    rw [he.deriv_eq, deriv_id]
    exact one_pos

variable {L : SymmetricLoop}

/-- The part of a loop over the parameters `p + q v` for `v` between zero and one, which lie on the
side of the sign `ε` of a linear crossing, closed by a cap, is a symmetric loop. -/
theorem exists_capped (hL : L.IsIncreasing) (hlin : L.IsLinearAt v₀ r a m) (hC : IsCapWidth C)
    (hε : ε = 1 ∨ ε = -1) {p q : ℝ} (hq : 0 < q) (hp : 0 ≤ p) (hpq : p + q ≤ 1)
    (hside : ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ ε * (p + q * v - v₀)) {c d : ℤ}
    (hx0 : ∀ᶠ s in 𝓝 (0 : ℝ), L.x (p - s) = 2 * c - L.x (p + s))
    (hx1 : ∀ᶠ s in 𝓝 (0 : ℝ), L.x (p + q + s) = 2 * d - L.x (p + q - s))
    (hy0 : ∀ᶠ s in 𝓝 (0 : ℝ),
      L.y (capParam v₀ r ε C (p - s)) = L.y (capParam v₀ r ε C (p + s)))
    (hy1 : ∀ᶠ s in 𝓝 (0 : ℝ),
      L.y (capParam v₀ r ε C (p + q + s)) = L.y (capParam v₀ r ε C (p + q - s)))
    (hd0 : deriv L.x p ≠ 0) (hd1 : deriv L.x (p + q) ≠ 0) :
    ∃ M : SymmetricLoop, M.first = c ∧ M.last = d ∧
      (∀ v ∈ Icc (0 : ℝ) 1, M.x v = L.x (p + q * v) ∧
        M.y v = L.y (capParam v₀ r ε C (p + q * v))) ∧
      M.crossingParams = {v ∈ Ioo (0 : ℝ) 1 | p + q * v ∈ L.crossingParams} ∧
      (C = bendCap → M.IsIncreasing) := by
  have hr := hlin.pos
  set A : ℝ → ℝ := fun v => p + q * v with hA
  set τ := capParam v₀ r ε C with hτ
  have hAd : ∀ v, HasDerivAt A q v := fun v =>
    (((hasDerivAt_id v).const_mul q).const_add p).congr_deriv (mul_one q)
  have hAmem : ∀ v ∈ Icc (0 : ℝ) 1, A v ∈ Icc (0 : ℝ) 1 := fun v hv =>
    ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  have hAmem' : ∀ v ∈ Ioo (0 : ℝ) 1, A v ∈ Ioo (0 : ℝ) 1 := fun v hv =>
    ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  have hAne : ∀ v ∈ Ioo (0 : ℝ) 1, A v ≠ v₀ := by
    intro v hv he
    have h0 := hside 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hside 1 ⟨zero_le_one, le_rfl⟩
    simp only [hA] at he
    rcases hε with rfl | rfl <;> nlinarith [mul_pos hq hv.1, mul_pos hq (sub_pos.2 hv.2)]
  have hτnear : ∀ u, |u - v₀| < r / 8 → |τ u - v₀| < r / 8 ∧ 0 ≤ ε * (τ u - v₀) := fun u h => by
    have h1 := hC.lt_half _ (abs_scaled_lt hr h)
    have h2 := hC.nonneg (4 * (u - v₀) / r)
    simp only [hτ, capParam, if_pos h]
    rcases hε with rfl | rfl
    · refine ⟨abs_lt.2 ⟨?_, ?_⟩, ?_⟩ <;> nlinarith
    · refine ⟨abs_lt.2 ⟨?_, ?_⟩, ?_⟩ <;> nlinarith
  have hτfar : ∀ u, r / 8 ≤ |u - v₀| → τ u = u := fun u h => if_neg h.not_gt
  have hτmem : ∀ u ∈ Icc (0 : ℝ) 1, τ u ∈ Icc (0 : ℝ) 1 := fun u hu => by
    rcases lt_or_ge |u - v₀| (r / 8) with h | h
    · obtain ⟨h1, -⟩ := hτnear u h
      have := abs_lt.1 h1
      exact ⟨by linarith [hlin.lt], by linarith [hlin.lt_one]⟩
    · rwa [hτfar u h]
  have hsmooth : ∀ v ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (fun v => L.y (τ (A v))) v := fun v hv =>
    L.contDiff_y.contDiffAt.comp v ((contDiffAt_capParam hC hr hε (hside v hv)).comp v
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)))
  have hfd : ∀ v, deriv (fun v => L.x (A v)) v = deriv L.x (A v) * q := fun v =>
    ((L.contDiff_x.differentiable (by simp) _).hasDerivAt.comp v (hAd v)).deriv
  have hxnear : ∀ u, |u - v₀| < r / 8 → deriv L.x u = a := fun u hu => by
    have he : L.x =ᶠ[𝓝 u] fun v => m + a * (v - v₀) := by
      filter_upwards [(show Continuous fun u : ℝ => |u - v₀| by fun_prop).continuousAt.eventually
        (gt_mem_nhds (show |u - v₀| < r by linarith))] with v hv
      exact hlin.eq v hv
    rw [he.deriv_eq]
    exact (((hasDerivAt_id u).sub_const v₀).const_mul a).const_add (m : ℝ) |>.deriv.trans
      (mul_one a)
  have hgfar : ∀ v ∈ Ioo (0 : ℝ) 1, r / 8 ≤ |A v - v₀| →
      deriv (fun v => L.y (τ (A v))) v = deriv L.y (A v) * q := fun v hv h => by
    have he : (fun v => L.y (τ (A v))) =ᶠ[𝓝 v] fun v => L.y (A v) := by
      have hs : 0 < ε * (A v - v₀) :=
        lt_of_le_of_ne (hside v (Ioo_subset_Icc_self hv)) fun e => by
          rcases mul_eq_zero.1 e.symm with e | e
          · rcases hε with rfl | rfl <;> norm_num at e
          · exact hAne v hv (by linarith)
      have hc : Continuous A := continuous_iff_continuousAt.2 fun u => (hAd u).continuousAt
      filter_upwards [(show Continuous fun u : ℝ => |A u - v₀| by fun_prop).continuousAt.eventually
          (lt_mem_nhds (show r / 64 < |A v - v₀| by linarith)),
        (show Continuous fun u : ℝ => ε * (A u - v₀) by fun_prop).continuousAt.eventually
          (lt_mem_nhds hs)] with w hw hw'
      show L.y (capParam v₀ r ε C (A w)) = _
      rw [capParam_near hC hr hε hw'.le, if_neg hw.le.not_gt]
    rw [he.deriv_eq]
    exact ((L.contDiff_y.differentiable (by simp) _).hasDerivAt.comp v (hAd v)).deriv
  have hfar : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ k : ℤ, L.x (A v) = k → r / 8 ≤ |A v - v₀| := by
    intro v hv k hk
    by_contra h
    rw [not_le] at h
    rw [hlin.eq _ (by linarith)] at hk
    have hsmall : |a * (A v - v₀)| < 1 := by
      rw [abs_mul]; nlinarith [hlin.slope_small, abs_nonneg a, abs_nonneg (A v - v₀)]
    have e : ((k - m : ℤ) : ℝ) = a * (A v - v₀) := by push_cast; linarith
    rw [← e, ← Int.cast_abs] at hsmall
    have e1 : |k - m| < 1 := by exact_mod_cast hsmall
    rw [Int.abs_lt_one_iff.1 e1, Int.cast_zero] at e
    exact hAne v hv (by linarith [(mul_eq_zero.1 e.symm).resolve_left hlin.slope_ne])
  obtain ⟨M, hM1, hM2, hM⟩ := exists_of_half (a := c) (b := d) (f := fun v => L.x (A v))
    (g := fun v => L.y (τ (A v)))
    (fun v _ => L.contDiff_x.contDiffAt.comp v
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))) hsmooth
    (((continuous_const_mul q).tendsto' (0 : ℝ) 0 (mul_zero q)).eventually hx0
      |>.mono fun s h => by simp only [hA] at h ⊢; convert h using 2; ring_nf)
    (((continuous_const_mul q).tendsto' (0 : ℝ) 0 (mul_zero q)).eventually hx1
      |>.mono fun s h => by simp only [hA] at h ⊢; convert h using 2 <;> ring_nf)
    (((continuous_const_mul q).tendsto' (0 : ℝ) 0 (mul_zero q)).eventually hy0
      |>.mono fun s h => by simp only [hA] at h ⊢; convert h using 2; ring_nf)
    (((continuous_const_mul q).tendsto' (0 : ℝ) 0 (mul_zero q)).eventually hy1
      |>.mono fun s h => by simp only [hA] at h ⊢; convert h using 2 <;> ring_nf)
    (fun v hv => by
      rcases lt_or_ge |A v - v₀| (r / 8) with h | h
      · exact .inl (by rw [hfd, hxnear _ h]; exact mul_ne_zero hlin.slope_ne hq.ne')
      · exact .inr (by rw [hgfar v hv h]; exact (mul_pos (hL _ (hAmem' v hv)) hq).ne'))
    (by rw [hfd]; exact mul_ne_zero (by simpa [hA] using hd0) hq.ne')
    (by rw [hfd]; exact mul_ne_zero (by simpa [hA] using hd1) hq.ne')
    (fun v hv k hk => ⟨by
      rw [hfd]; exact mul_ne_zero (L.crossing _ (hAmem' v hv) k hk).1 hq.ne', by
      rw [hgfar v hv (hfar v hv k hk)]; exact (mul_pos (hL _ (hAmem' v hv)) hq).ne'⟩)
    (fun v hv v' hv' he k hk => by
      have hy := hL.strictMonoOn.injOn (hτmem _ (hAmem v hv)) (hτmem _ (hAmem v' hv')) he
      suffices A v = A v' from mul_left_cancel₀ hq.ne' (by simp only [hA] at this; linarith)
      rcases lt_or_ge |A v - v₀| (r / 8) with h | h <;>
        rcases lt_or_ge |A v' - v₀| (r / 8) with h' | h'
      · have b1 : |a * (A v - v₀)| < 1 / 2 := by
          rw [abs_mul]; nlinarith [hlin.slope_small, abs_nonneg a]
        have b2 : |a * (A v' - v₀)| < 1 / 2 := by
          rw [abs_mul]; nlinarith [hlin.slope_small, abs_nonneg a]
        rw [abs_lt] at b1 b2
        simp only [hlin.eq _ (show |A v - v₀| < r by linarith),
          hlin.eq _ (show |A v' - v₀| < r by linarith)] at hk
        rcases hk with hk | hk
        · have : k = 0 := Int.abs_lt_one_iff.1 (by
            have : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
            exact_mod_cast this)
          rw [this, Int.cast_zero] at hk
          exact mul_left_cancel₀ hlin.slope_ne (by linarith)
        · have : c + k - m = 0 := Int.abs_lt_one_iff.1 (by
            have : |((c + k - m : ℤ) : ℝ)| < 1 := abs_lt.2 ⟨by push_cast; linarith,
              by push_cast; linarith⟩
            exact_mod_cast this)
          have e : (c : ℝ) + k = m := by exact_mod_cast (show c + k = m by omega)
          rw [e] at hk
          have hsum : (A v - v₀) + (A v' - v₀) = 0 :=
            (mul_eq_zero.1 (show a * ((A v - v₀) + (A v' - v₀)) = 0 by linarith)).resolve_left
              hlin.slope_ne
          rcases hε with rfl | rfl <;> nlinarith [hside v hv, hside v' hv']
      · rw [hτfar _ h'] at hy
        have h2 := (hτnear _ h).1
        rw [hy] at h2; linarith
      · rw [hτfar _ h] at hy
        have h2 := (hτnear _ h').1
        rw [← hy] at h2; linarith
      · rwa [hτfar _ h, hτfar _ h'] at hy)
  refine ⟨M, hM1, hM2, fun v hv => ⟨(hM v hv).1.self_of_nhds, (hM v hv).2.self_of_nhds⟩, ?_, ?_⟩
  · ext v
    refine and_congr_right fun hv => ⟨fun ⟨k, hk⟩ => ⟨hAmem' v hv, k, ?_⟩,
      fun ⟨_, k, hk⟩ => ⟨k, ?_⟩⟩
    · exact (hM v (Ioo_subset_Icc_self hv)).1.self_of_nhds.symm.trans hk
    · exact (hM v (Ioo_subset_Icc_self hv)).1.self_of_nhds.trans hk
  · rintro rfl v hv
    rw [(hM v (Ioo_subset_Icc_self hv)).2.deriv_eq]
    have hu := hAmem' v hv
    have hτpos : τ (A v) ∈ Ioo (0 : ℝ) 1 := by
      rcases lt_or_ge |A v - v₀| (r / 8) with h | h
      · obtain ⟨h1, -⟩ := hτnear _ h
        have := abs_lt.1 h1
        exact ⟨by linarith [hlin.lt], by linarith [hlin.lt_one]⟩
      · rwa [hτfar _ h]
    have hs : 0 < ε * (A v - v₀) :=
      lt_of_le_of_ne (hside v (Ioo_subset_Icc_self hv)) fun e => by
        rcases mul_eq_zero.1 e.symm with e | e
        · rcases hε with rfl | rfl <;> norm_num at e
        · exact hAne v hv (by linarith)
    show 0 < deriv (L.y ∘ τ ∘ A) v
    rw [((L.contDiff_y.differentiable (by simp) _).hasDerivAt.comp v
      (((contDiffAt_capParam hC hr hε hs.le).differentiableAt (by simp)).hasDerivAt.comp v
        (hAd v))).deriv]
    exact mul_pos (hL _ hτpos) (mul_pos (deriv_capParam_pos hr hε hs) hq)

end SymmetricLoop

end Canon.MarkedSurface

end
