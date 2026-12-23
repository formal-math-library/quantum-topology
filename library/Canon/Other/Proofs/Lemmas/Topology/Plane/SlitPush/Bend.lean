import Canon.Other.Proofs.Lemmas.Topology.Plane.SlitPush.Profile

/-!
# Bending a wedge onto a curve

A homeomorphism of the plane, a shear along the real axis smooth off the point `1`, fixes the
axis, moves only an arbitrarily small box about `1` and takes a wedge at `1` onto a given graph
through `1`.

## Main results

* `Canon.SlitPush.exists_bend`
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.SlitPush

/-- The shift along the axis that takes the wedge of slope `1 / k` at `1` to the graph. -/
def bendShift (k L δ : ℝ) (g : ℝ → ℝ) (ζ : ℂ) : ℝ :=
  if ζ.im = 0 then 0 else
    plateau (ζ.im / δ) * (g ζ.im - 1 - k * |ζ.im|) *
      plateau ((ζ.re - 1 - k * |ζ.im|) / |ζ.im| / L)

variable {g : ℝ → ℝ} {δ₀ Λ k L δ τ : ℝ}

/-- The bend moves only a narrow double cone about `1`. -/
theorem bendShift_support (hk : 0 < k) (hL : 0 < L) (hδ : 0 < δ) {ζ : ℂ}
    (hζ : bendShift k L δ g ζ ≠ 0) :
    ζ.im ≠ 0 ∧ |ζ.im| < 2 * δ ∧ |ζ.re - 1| < (k + 2 * L + 1) * |ζ.im| := by
  have him : ζ.im ≠ 0 := fun h => hζ (by simp [bendShift, h])
  have hv : 0 < |ζ.im| := abs_pos.2 him
  simp only [bendShift, if_neg him, ne_eq, mul_eq_zero, not_or] at hζ
  have h1 : |ζ.im / δ| < 2 := not_le.1 fun h => hζ.1.1 (plateau_eq_zero h)
  have h2 : |(ζ.re - 1 - k * |ζ.im|) / |ζ.im| / L| < 2 :=
    not_le.1 fun h => hζ.2 (plateau_eq_zero h)
  rw [abs_div, abs_of_pos hδ, div_lt_iff₀ hδ] at h1
  rw [abs_div, abs_of_pos hL, div_lt_iff₀ hL, abs_div, abs_abs, div_lt_iff₀ hv] at h2
  refine ⟨him, h1, ?_⟩
  have := abs_sub_abs_le_abs_sub (ζ.re - 1) (k * |ζ.im|)
  rw [abs_of_pos (mul_pos hk hv)] at this
  nlinarith

/-- The bend is smooth off `1`. -/
theorem contDiffAt_bendShift (hk : 0 < k) (hL : 0 < L) (hδ : 0 < δ) (hδ₀ : 2 * δ < δ₀)
    (hg : ContDiffOn ℝ ∞ g (Ioo (-δ₀) δ₀)) {ζ : ℂ} (hζ : ζ ≠ 1) :
    ContDiffAt ℝ ∞ (bendShift k L δ g) ζ := by
  have hgc : ContDiff ℝ ∞ fun v : ℝ => plateau (v / δ) * (g v - 1) := by
    refine contDiff_iff_contDiffAt.2 fun v => ?_
    by_cases hv : |v| < δ₀
    · exact (contDiff_plateau.comp (contDiff_id.div_const δ)).contDiffAt.mul
        ((hg.contDiffAt (Ioo_mem_nhds (abs_lt.1 hv).1 (abs_lt.1 hv).2)).sub contDiffAt_const)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
        (show 2 * δ < |v| by linarith [not_lt.1 hv])] with w hw
      rw [plateau_eq_zero, zero_mul]
      rw [abs_div, abs_of_pos hδ, le_div_iff₀ hδ]
      exact hw.le
  by_cases him : ζ.im = 0
  · have hre : ζ.re ≠ 1 := fun h => hζ (Complex.ext h him)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (continuous_const.mul (continuous_abs.comp Complex.continuous_im))
      (continuous_abs.comp (Complex.continuous_re.sub continuous_const))).mem_nhds
        (show (k + 2 * L + 1) * |ζ.im| < |ζ.re - 1| by
          simpa [him, sub_eq_zero] using hre)] with z hz
    by_contra h
    exact (bendShift_support hk hL hδ h).2.2.not_gt hz
  · have habs : ContDiffAt ℝ ∞ (fun z : ℂ => |z.im|) ζ :=
      (contDiffAt_norm ℝ (show Complex.imCLM ζ ≠ 0 from him)).comp ζ
        Complex.imCLM.contDiff.contDiffAt
    have e : bendShift k L δ g =ᶠ[𝓝 ζ] fun z =>
        (plateau (z.im / δ) * (g z.im - 1) - plateau (z.im / δ) * (k * |z.im|)) *
          plateau ((z.re - 1 - k * |z.im|) / |z.im| / L) := by
      filter_upwards [(isOpen_ne.preimage Complex.continuous_im).mem_nhds him] with z hz
      simp only [bendShift, if_neg (show z.im ≠ 0 from hz)]
      ring
    refine ContDiffAt.congr_of_eventuallyEq ?_ e
    refine ((hgc.comp Complex.imCLM.contDiff).contDiffAt.sub
      ((contDiff_plateau.comp (Complex.imCLM.contDiff.div_const δ)).contDiffAt.mul
        (contDiffAt_const.mul habs))).mul (contDiff_plateau.contDiffAt.comp ζ ?_)
    exact (((Complex.reCLM.contDiff.contDiffAt.sub contDiffAt_const).sub
      (contDiffAt_const.mul habs)).div habs (abs_ne_zero.2 him)).div_const L

/-- With a long cut-off the bend keeps the order on the lines. -/
theorem one_add_fderiv_bendShift_pos (hk : 0 < k) (hδ : 0 < δ) (hδ₀ : 2 * δ < δ₀)
    (hg : ContDiffOn ℝ ∞ g (Ioo (-δ₀) δ₀)) (hgΛ : ∀ v ∈ Ioo (-δ₀) δ₀, |g v - 1| ≤ Λ * |v|)
    (hΛ : 0 ≤ Λ) {M : ℝ} (hM : ∀ x, |deriv plateau x| ≤ M) (hML : M * (Λ + k) < L)
    (hL : 0 < L) {ζ : ℂ} (hζ : ζ ≠ 1) :
    0 < 1 + fderiv ℝ (bendShift k L δ g) ζ 1 := by
  have hl : HasDerivAt (fun u : ℝ => bendShift k L δ g ⟨u, ζ.im⟩)
      (fderiv ℝ (bendShift k L δ g) ζ 1) ζ.re :=
    hasDerivAt_line (u := ζ.re) (v := ζ.im)
      ((contDiffAt_bendShift hk hL hδ hδ₀ hg hζ).differentiableAt (by simp))
  by_cases him : ζ.im = 0
  · have : (fun u : ℝ => bendShift k L δ g ⟨u, ζ.im⟩) = fun _ => 0 := by
      funext u; simp [bendShift, him]
    rw [this] at hl
    rw [hl.unique (hasDerivAt_const _ _)]
    norm_num
  · set C := plateau (ζ.im / δ) * (g ζ.im - 1 - k * |ζ.im|)
    have hl' : HasDerivAt (fun u : ℝ => bendShift k L δ g ⟨u, ζ.im⟩)
        (C * (deriv plateau ((ζ.re - 1 - k * |ζ.im|) / |ζ.im| / L) * (1 / |ζ.im| / L)))
        ζ.re := by
      simp only [bendShift, if_neg him]
      refine HasDerivAt.const_mul C ?_
      exact ((contDiff_plateau.differentiable (by simp) _).hasDerivAt).comp ζ.re
        (((((hasDerivAt_id' ζ.re).sub_const 1).sub_const _).div_const _).div_const _)
    rw [hl.unique hl']
    have hC : |C| ≤ (Λ + k) * |ζ.im| := by
      simp only [C, abs_mul]
      by_cases hv : |ζ.im| < δ₀
      · refine le_trans (mul_le_of_le_one_left (abs_nonneg _)
          (by rw [abs_of_nonneg (plateau_mem_Icc _).1]; exact (plateau_mem_Icc _).2)) ?_
        refine (abs_sub _ _).trans ?_
        rw [abs_of_pos (mul_pos hk (abs_pos.2 him)), add_mul]
        linarith [hgΛ ζ.im (abs_lt.1 hv)]
      · rw [plateau_eq_zero, abs_zero, zero_mul]
        · positivity
        · rw [abs_div, abs_of_pos hδ, le_div_iff₀ hδ]
          linarith [not_lt.1 hv]
    have hv0 : 0 < |ζ.im| := abs_pos.2 him
    have hlt :
        |C * (deriv plateau ((ζ.re - 1 - k * |ζ.im|) / |ζ.im| / L) * (1 / |ζ.im| / L))| < 1 := by
      rw [abs_mul C, abs_mul (deriv plateau _),
        abs_of_pos (show 0 < 1 / |ζ.im| / L by positivity)]
      calc |C| * (|deriv plateau ((ζ.re - 1 - k * |ζ.im|) / |ζ.im| / L)| * (1 / |ζ.im| / L))
          ≤ (Λ + k) * |ζ.im| * (M * (1 / |ζ.im| / L)) :=
            mul_le_mul hC (mul_le_mul_of_nonneg_right (hM _) (by positivity))
              (by positivity) (by positivity)
        _ = M * (Λ + k) / L := by field_simp
        _ < 1 := (div_lt_one hL).2 hML
    linarith [(abs_lt.1 hlt).1]

/-- **The bend.** -/
theorem exists_bend (hk : 0 < k) (hδ₀ : 0 < δ₀) (hg : ContDiffOn ℝ ∞ g (Ioo (-δ₀) δ₀))
    (hgΛ : ∀ v ∈ Ioo (-δ₀) δ₀, |g v - 1| ≤ Λ * |v|) (hΛ : 0 ≤ Λ) (hτ : 0 < τ) :
    ∃ δ > 0, δ < δ₀ ∧ ∃ q : ℂ → ℝ,
      (∀ ζ, ζ ≠ 1 → ContDiffAt ℝ ∞ q ζ ∧ 0 < 1 + fderiv ℝ q ζ 1) ∧
      (∀ ζ, q ζ ≠ 0 → ζ.im ≠ 0 ∧ |ζ.re - 1| < τ ∧ |ζ.im| < τ) ∧
      (∀ v ≠ 0, StrictMono fun u : ℝ => u + q ⟨u, v⟩) ∧ Bijective (shear q) ∧
      ∀ v ≠ 0, |v| < δ → 1 + k * |v| + q ⟨1 + k * |v|, v⟩ = g v := by
  obtain ⟨M, hM, hMle⟩ := exists_abs_deriv_plateau_le
  set L := M * (Λ + k) + 1
  have hL : 0 < L := by positivity
  set W := k + 2 * L + 1
  have hW : 1 < W := by simp only [W]; linarith
  set δ := min (δ₀ / 4) (τ / (2 * W))
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ0 : 2 * δ < δ₀ := by linarith [min_le_left (δ₀ / 4) (τ / (2 * W))]
  have hδW : 2 * δ * W ≤ τ := by
    have : δ ≤ τ / (2 * W) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set q := bendShift k L δ g
  have hs : ∀ ζ, ζ ≠ 1 → ContDiffAt ℝ ∞ q ζ ∧ 0 < 1 + fderiv ℝ q ζ 1 := fun ζ hζ =>
    ⟨contDiffAt_bendShift hk hL hδ hδ0 hg hζ,
      one_add_fderiv_bendShift_pos hk hδ hδ0 hg hgΛ hΛ hMle (by simp only [L]; linarith) hL hζ⟩
  have hsupp : ∀ ζ, q ζ ≠ 0 → ζ.im ≠ 0 ∧ |ζ.re - 1| < τ ∧ |ζ.im| < τ := fun ζ hζ => by
    obtain ⟨him, hv, hu⟩ := bendShift_support hk hL hδ hζ
    have h2 : W * |ζ.im| ≤ W * (2 * δ) := mul_le_mul_of_nonneg_left hv.le (by linarith)
    refine ⟨him, by linarith, hv.trans_le (le_trans ?_ hδW)⟩
    nlinarith
  have hline : ∀ v ≠ 0, StrictMono (fun u : ℝ => u + q ⟨u, v⟩) ∧
      Bijective (fun u : ℝ => u + q ⟨u, v⟩) := fun v hv =>
    strictMono_line (fun u => (hs _ fun h => hv (congrArg Complex.im h)).1.differentiableAt
      (by simp)) (fun u => (hs _ fun h => hv (congrArg Complex.im h)).2) (R := τ + 1) fun u hu => by
        by_contra h
        obtain ⟨-, h0, -⟩ := hsupp ⟨u, v⟩ h
        simp only at h0
        linarith [abs_add_le (u - 1) 1, show |u| ≤ |u - 1| + 1 by
          simpa using abs_add_le (u - 1) 1]
  refine ⟨δ, hδ, by linarith, q, hs, hsupp, fun v hv => (hline v hv).1,
    bijective_shear fun v => ?_, fun v hv hvδ => ?_⟩
  · by_cases hv : v = 0
    · subst hv
      simp only [q, bendShift, if_true, add_zero]
      exact bijective_id
    · exact (hline v hv).2
  · simp only [q, bendShift, if_neg hv, plateau_eq_one (show |v / δ| ≤ 1 by
        rw [abs_div, abs_of_pos hδ, div_le_one hδ]; exact hvδ.le),
      sub_self, zero_div, add_sub_cancel_left, plateau_eq_one (show |(0 : ℝ)| ≤ 1 by simp)]
    ring

end Canon.SlitPush

end
