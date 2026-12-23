/-
The field on the solid torus with four longitudinal sutures is gradient-like.
-/
import Canon.Lemmas.Manifold.InteriorFlatChart
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Sutured.Models.FourSutures.Height

/-!
# The zeros of the field

Near the point `σ = ±1` of the core the sum and the difference of the disc coordinates and the
stereographic coordinate of the circle are coordinates in which the field is linear: the
difference decays, the sum grows and the last one decays for `σ = 1` and grows for `σ = -1`.  So
`-1` is a zero of index one, below the level zero of the height, and `1` one of index two, above.

## Main results

* `Sutured.FourSutures.isGradientLike_field`: the field is gradient-like.
-/

open scoped Manifold ContDiff Topology
open Module Set Filter Manifold Manifold3

noncomputable section

namespace Sutured.FourSutures

open SolidTorusExample (derivEquiv turned re_sq_add_im_sq)

/-- Euclidean space of dimension three. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean space of dimension two. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The coordinates near the point `σ` of the core. -/
def nearCoord (σ : ℝ) (q : ℂ × E2) : E3 :=
  !₂[2 + (q.2 0 - q.2 1), q.1.im / (1 + σ * q.1.re), q.2 0 + q.2 1]

theorem contDiffAt_nearCoord {σ : ℝ} {q : ℂ × E2} (h : 1 + σ * q.1.re ≠ 0) :
    ContDiffAt ℝ ∞ (nearCoord σ) q := by
  have hc : ∀ i, ContDiffAt ℝ ∞ (fun q : ℂ × E2 => q.2 i) q := fun i =>
    ((contDiff_piLp_apply 2).comp contDiff_snd).contDiffAt
  have hre : ContDiffAt ℝ ∞ (fun q : ℂ × E2 => q.1.re) q :=
    (Complex.reCLM.contDiff.comp contDiff_fst).contDiffAt
  have him : ContDiffAt ℝ ∞ (fun q : ℂ × E2 => q.1.im) q :=
    (Complex.imCLM.contDiff.comp contDiff_fst).contDiffAt
  refine contDiffAt_piLp' 2 fun i => ?_
  fin_cases i
  · exact contDiffAt_const.add ((hc 0).sub (hc 1))
  · exact him.div (contDiffAt_const.add (contDiffAt_const.mul hre)) h
  · exact (hc 0).add (hc 1)

/-- The coordinates are coordinates at the point `σ`. -/
theorem bijective_mfderiv_nearCoord {σ : ℝ} (hσ : σ ^ 2 = 1) {p : SolidTorus}
    (hp : pair p = ((σ : ℂ), 0)) :
    Function.Bijective (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) (fun q => nearCoord σ (pair q)) p) := by
  have hinj : Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) (fun q => nearCoord σ (pair q)) p) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    -- the coordinates of the vector in the turned frame
    set x := derivEquiv p v with hx
    set c : E3 := !₂[σ * x 0, σ * x 1, x 2] with hc
    have hcx : turned (pair p).1 c = x := by
      rw [hp]
      ext i
      fin_cases i
      · simp [turned, hc]; linear_combination x 0 * hσ
      · simp [turned, hc]; linear_combination x 1 * hσ
      · simp [turned, hc]
    have hvc : v = (derivEquiv p).symm (turned (pair p).1 c) := by
      rw [hcx]; exact ((derivEquiv p).symm_apply_apply v).symm
    have hd : HasDerivAt (fun s : ℝ => nearCoord σ (pair p + s • ((c 1 / (2 + (pair p).2 0)) •
        (Complex.I * (pair p).1), !₂[c 0, c 2]))) !₂[c 0 - c 2, c 1 * σ / 4, c 0 + c 2] 0 := by
      have hs : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id 0
      refine SolidTorusExample.hasDerivAt_coords fun i => ?_
      rw [hp]
      fin_cases i
      · refine (((hs.mul_const (c 0)).sub (hs.mul_const (c 2))).const_add 2).congr_deriv ?_
          |>.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        · simp
        · simp [nearCoord]
      · refine (hs.mul_const (c 1 * σ / 4)).congr_deriv ?_
          |>.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        · simp
        · have h2 : 1 + σ * σ = 2 := by linarith
          simp [nearCoord, h2]
          ring
      · refine ((hs.mul_const (c 0)).add (hs.mul_const (c 2))).congr_deriv ?_
          |>.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        · simp
        · simp [nearCoord]
    have h2 : 1 + σ * (pair p).1.re ≠ 0 := by
      rw [hp]
      show 1 + σ * σ ≠ 0
      nlinarith
    have h := mvfderiv_comp_pair_turned p c
      ((contDiffAt_nearCoord h2).differentiableAt (by simp)) hd
    rw [← hvc] at h
    have h0 : (!₂[c 0 - c 2, c 1 * σ / 4, c 0 + c 2] : E3) = 0 := h.symm.trans hv
    have e : ∀ i, (!₂[c 0 - c 2, c 1 * σ / 4, c 0 + c 2] : E3) i = 0 := fun i => by rw [h0]; rfl
    have e0 := e 0; have e1 := e 1; have e2 := e 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2
    have hc0 : c = 0 := by
      have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
      ext i
      fin_cases i
      · show c 0 = 0
        linarith
      · show c 1 = 0
        exact (mul_eq_zero.1 ((div_eq_zero_iff.1 e1).resolve_right (by norm_num))).resolve_right hσ0
      · show c 2 = 0
        linarith
    rw [hvc, hc0, show turned (pair p).1 (0 : E3) = 0 from
      (turned_eq_zero_iff (SolidTorus.angle p) 0).2 rfl]
    exact map_zero _
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (show E3 →ₗ[ℝ] E3 from
    (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) (fun q => nearCoord σ (pair q)) p).toLinearMap))).1 hinj⟩

/-- In the coordinates the field is linear. -/
theorem mvfderiv_nearCoord_field {σ : ℝ} (hσ : σ ^ 2 = 1) {q : SolidTorus}
    (h : 1 + σ * (pair q).1.re ≠ 0) (hN : sqNorm (pair q).2 ≤ 1 / 4) :
    mvfderiv (𝓡∂ 3) (fun r => nearCoord σ (pair r)) q (field q) =
      (!₂[-((pair q).2 0 - (pair q).2 1), -σ * ((pair q).1.im / (1 + σ * (pair q).1.re)),
        (pair q).2 0 + (pair q).2 1] : E3) := by
  refine mvfderiv_comp_pair q ((contDiffAt_nearCoord h).differentiableAt (by simp))
    (SolidTorusExample.hasDerivAt_coords fun i => ?_)
  have hz : (pair q).1.re ^ 2 + (pair q).1.im ^ 2 = 1 := re_sq_add_im_sq (SolidTorus.angle q)
  have hb : bend (pair q).2 = 0 := by rw [bend, rise_of_le (by linarith), zero_mul]
  have hf := fade_of_le hN
  set y := pair q with hy
  have hv : velocity y = ((-y.1.im) • (Complex.I * y.1), !₂[y.2 1, y.2 0]) := by
    simp [velocity, hb, hf]
  have hs : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id 0
  rw [hv]
  fin_cases i
  · have h0 := (hs.mul_const (y.2 1)).sub (hs.mul_const (y.2 0))
    refine (h0.const_add (2 + (y.2 0 - y.2 1))).congr_deriv ?_
      |>.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp
    · simp [nearCoord]; ring
  · have hre : HasDerivAt (fun s : ℝ => y.1.re + s * y.1.im ^ 2) (y.1.im ^ 2) 0 := by
      simpa using (hs.mul_const (y.1.im ^ 2)).const_add y.1.re
    have him : HasDerivAt (fun s : ℝ => y.1.im - s * (y.1.im * y.1.re)) (-(y.1.im * y.1.re)) 0 := by
      simpa using (hs.mul_const (y.1.im * y.1.re)).const_sub y.1.im
    refine (him.div ((hre.const_mul σ).const_add 1) (by simpa using h)).congr_deriv ?_
      |>.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp only [zero_mul, add_zero, sub_zero]
      rw [div_eq_iff (pow_ne_zero 2 h)]
      show _ = -σ * (y.1.im / (1 + σ * y.1.re)) * (1 + σ * y.1.re) ^ 2
      have e : -σ * (y.1.im / (1 + σ * y.1.re)) * (1 + σ * y.1.re) ^ 2 =
          -σ * y.1.im * (1 + σ * y.1.re) := by field_simp
      rw [e]
      linear_combination (-(σ * y.1.im)) * hz + y.1.im * y.1.re * hσ
    · simp [nearCoord]
      rw [← sub_eq_add_neg, ← sq]
  · have h0 := (hs.mul_const (y.2 1)).add (hs.mul_const (y.2 0))
    refine (h0.const_add (y.2 0 + y.2 1)).congr_deriv ?_
      |>.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp; ring
    · simp [nearCoord]; ring

/-- The points `±1` of the core are standard zeros. -/
theorem hasStandardZero_field {σ : ℝ} (hσ : σ ^ 2 = 1) {p : SolidTorus}
    (hp : pair p = ((σ : ℂ), 0)) {k : ℕ}
    (hk : ∀ y : E3, (!₂[-y 0, -σ * y 1, y 2] : E3) =
      WithLp.toLp 2 fun i : Fin 3 => (if (i : ℕ) < k then -1 else 1) * y i) :
    HasStandardZero field p k := by
  have hint : p ∈ (𝓡∂ 3).interior SolidTorus := by
    rw [SolidTorus.interior_eq]
    show ‖(pair p).2‖ < 1
    rw [hp]
    simp
  -- the set where the field is linear
  let V : Set SolidTorus := {q | 0 < 1 + σ * (pair q).1.re ∧ sqNorm (pair q).2 < 1 / 4}
  have hV : IsOpen V := by
    have hc := contMDiff_pair.continuous
    exact (isOpen_lt continuous_const (continuous_const.add (continuous_const.mul
      (Complex.continuous_re.comp (continuous_fst.comp hc))))).inter
      (isOpen_lt (contDiff_sqNorm.continuous.comp (continuous_snd.comp hc)) continuous_const)
  have hpV : p ∈ V := by
    refine ⟨?_, ?_⟩
    · rw [hp]
      show 0 < 1 + σ * σ
      nlinarith
    · rw [hp]
      simp [sqNorm]
  have hsm : ∀ q ∈ V, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, E3) ∞ (fun r => nearCoord σ (pair r)) q :=
    fun q hq => (contDiffAt_nearCoord hq.1.ne').comp_contMDiffAt (contMDiff_pair q)
  obtain ⟨Φ, hpΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (I := 𝓡∂ 3)
    (J := 𝓘(ℝ, E3)) (n := ∞) (by simp) hint
    ((hV.mem_nhds hpV) |> fun h => eventually_of_mem h hsm) (bijective_mfderiv_nearCoord hσ hp)
  obtain ⟨e, he, hes, hea, -, -⟩ := Manifold.exists_mem_maximalAtlas_of_flat Φ (fun z hz => by
    obtain ⟨q, hq, rfl⟩ := Φ.surjOn hz
    rw [← hΦ hq]
    show 0 < 2 + ((pair q).2 0 - (pair q).2 1)
    have h1 : sqNorm (pair q).2 ≤ 1 := sqNorm_le_one (SolidTorus.disc q).norm_val_le
    unfold sqNorm at h1
    nlinarith [sq_nonneg ((pair q).2 0 + (pair q).2 1)])
  have hread : ∀ r ∈ e.source, (e r).1 = nearCoord σ (pair r) := fun r hr =>
    (hea r hr).trans (hΦ (hes ▸ hr)).symm
  have hsrc : (e.restr V).source = e.source ∩ V := e.restr_source' V hV
  have hpe : p ∈ e.source := hes ▸ hpΦ
  refine ⟨hint, e.restr V, restr_mem_maximalAtlas _ he hV, hsrc ▸ ⟨hpe, hpV⟩, fun q hq => ?_⟩
  rw [hsrc] at hq
  have hloc : (fun r => ((e.restr V) r).1) =ᶠ[𝓝 q] fun r => nearCoord σ (pair r) :=
    eventually_of_mem (e.open_source.mem_nhds hq.1) hread
  refine (congrArg (fun L : TangentSpace (𝓡∂ 3) q →L[ℝ] E3 => L (field q)) hloc.mfderiv_eq).trans ?_
  refine (mvfderiv_nearCoord_field hσ hq.2.1.ne' hq.2.2.le).trans ?_
  show _ = WithLp.toLp 2 fun i : Fin 3 => (if (i : ℕ) < k then -1 else 1) * ((e q).1 i - (e p).1 i)
  rw [hread q hq.1, hread p hpe, hp]
  have h := hk (nearCoord σ (pair q) - nearCoord σ ((σ : ℂ), 0))
  refine Eq.trans ?_ h
  ext i
  fin_cases i <;> simp [nearCoord]

/-! ### The field is gradient-like -/

/-- The zero of index one. -/
def lowZero : SolidTorus := SolidTorus.core (Circle.exp Real.pi)

/-- The zero of index two. -/
def highZero : SolidTorus := SolidTorus.core 1

theorem pair_lowZero : pair lowZero = (((-1 : ℝ) : ℂ), 0) := by
  refine Prod.ext ?_ rfl
  show ((Circle.exp Real.pi : Circle) : ℂ) = _
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  norm_num

theorem pair_highZero : pair highZero = (((1 : ℝ) : ℂ), 0) :=
  Prod.ext (by show ((1 : Circle) : ℂ) = _; simp) rfl

theorem field_eq_zero_iff' (p : SolidTorus) : field p = 0 ↔ p = lowZero ∨ p = highZero := by
  have hext : ∀ {p q : SolidTorus}, pair p = pair q → p = q := fun h =>
    SolidTorus.ext (Circle.ext (congrArg Prod.fst h)) (ClosedBall.ext (congrArg Prod.snd h))
  rw [field_eq_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := re_sq_add_im_sq (SolidTorus.angle p)
    rw [h2, zero_pow two_ne_zero, add_zero] at h3
    rcases sq_eq_one_iff.1 h3 with h | h
    · refine Or.inr (hext ?_)
      rw [pair_highZero]
      exact Prod.ext (Complex.ext h h2) h1
    · refine Or.inl (hext ?_)
      rw [pair_lowZero]
      exact Prod.ext (Complex.ext (h.trans (by simp)) (h2.trans (by simp))) h1
  · rintro (rfl | rfl)
    · have h := pair_lowZero
      exact ⟨congrArg Prod.snd h, by
        rw [show (SolidTorus.angle lowZero : ℂ) = _ from congrArg Prod.fst h]; simp⟩
    · have h := pair_highZero
      exact ⟨congrArg Prod.snd h, by
        rw [show (SolidTorus.angle highZero : ℂ) = _ from congrArg Prod.fst h]; simp⟩

/-- The lifted saddle over the core. -/
theorem lifted_core (z : ℂ) : lifted (z, 0) = expNegInvGlue (1 / 2) * z.re / 4 := by
  simp [lifted, saddle, sqNorm]

theorem isLowerSaddle_lowZero : IsLowerSaddle field height lowZero := by
  refine ⟨hasStandardZero_field (σ := -1) (by norm_num) pair_lowZero fun y => ?_, ?_⟩
  · ext i
    fin_cases i <;> simp
  · rw [height_neg_iff, pair_lowZero, lifted_core, Complex.ofReal_re]
    linarith [expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]

theorem isUpperSaddle_highZero : IsUpperSaddle field height highZero := by
  refine ⟨hasStandardZero_field (σ := 1) (by norm_num) pair_highZero fun y => ?_, ?_⟩
  · ext i
    fin_cases i <;> simp
  · rw [height_pos_iff, pair_highZero, lifted_core, Complex.ofReal_re]
    linarith [expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]

/-- The height on the boundary. -/
theorem height_of_norm_eq_one {p : SolidTorus} (hp : ‖(SolidTorus.disc p).val‖ = 1) :
    lifted (pair p) = saddle (SolidTorus.disc p).val ∧ wall (pair p).2 = 0 := by
  have h : sqNorm (pair p).2 = 1 := by
    rw [sqNorm_eq]
    show ‖(SolidTorus.disc p).val‖ ^ 2 = 1
    rw [hp, one_pow]
  refine ⟨?_, by rw [wall, h, rise_one]; norm_num⟩
  rw [lifted, h, expNegInvGlue.zero_of_nonpos (by norm_num)]
  show saddle (SolidTorus.disc p).val + _ = _
  ring

theorem isGradientLike_field :
    IsGradientLike sutures (d := 1) field height (fun _ => lowZero) fun _ => highZero := by
  have hne : lowZero ≠ highZero := fun h => by
    have h1 := (congrArg (fun p => (pair p).1.re) h)
    simp only [pair_lowZero, pair_highZero, Complex.ofReal_re] at h1
    norm_num at h1
  refine ⟨contMDiff_field, contMDiff_height, ⟨Function.injective_of_subsingleton _,
    Function.injective_of_subsingleton _, by simpa using hne⟩, fun p => ?_,
    fun _ => isLowerSaddle_lowZero, fun _ => isUpperSaddle_highZero,
    ⟨height_mem, fun p hp => ?_, fun p hp => ?_, fun i z => ?_⟩, fun p hp h0 => ?_,
    isBoundaryVector_field⟩
  · rw [field_eq_zero_iff']
    simp [or_comm]
  · obtain ⟨h1, h2⟩ := height_of_norm_eq_one hp.1
    have h3 : (Real.sqrt 2)⁻¹ ≤ -saddle (SolidTorus.disc p).val := by simpa using hp.2
    have h4 := denom_pos (q := pair p) (SolidTorus.disc p).norm_val_le
    rw [h2, h1, expNegInvGlue.zero_of_nonpos (x := (Real.sqrt 2)⁻¹ + _) (by linarith)] at h4
    rw [height, pairHeight, h2, h1,
      expNegInvGlue.zero_of_nonpos (x := (Real.sqrt 2)⁻¹ + _) (by linarith), div_eq_iff h4.ne']
    ring
  · obtain ⟨h1, h2⟩ := height_of_norm_eq_one hp.1
    have h3 : (Real.sqrt 2)⁻¹ ≤ saddle (SolidTorus.disc p).val := by simpa using hp.2
    have h4 := denom_pos (q := pair p) (SolidTorus.disc p).norm_val_le
    rw [h2, h1, expNegInvGlue.zero_of_nonpos (x := (Real.sqrt 2)⁻¹ - _) (by linarith)] at h4
    rw [height, pairHeight, h2, h1,
      expNegInvGlue.zero_of_nonpos (x := (Real.sqrt 2)⁻¹ - _) (by linarith), div_eq_iff h4.ne']
    ring
  · have h : ∀ i : Fin 4, height (band i (z, 0)) = 0 := fun i => by
      have h1 := (height_of_norm_eq_one (p := band i (z, 0)) (norm_armPoint i 0)).1
      rw [height_eq_zero_iff, h1, disc_band, saddle_armPoint, zero_mul]
    exact h i
  · refine mfderiv_height_pos p h0 fun hn h2 => hp ?_
    have habs : |saddle (SolidTorus.disc p).val| = (Real.sqrt 2)⁻¹ := by
      rw [← sq_eq_sq₀ (abs_nonneg _) (by positivity), sq_abs, h2, inv_pow,
        Real.sq_sqrt (by norm_num)]
      norm_num
    obtain ⟨i, ⟨z, t⟩, -, rfl⟩ := exists_band_eq hn habs.le
    rw [disc_band, saddle_armPoint] at habs
    have hc : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
    rcases (abs_eq hc.le).1 habs with h | h
    · rw [← SolidTorusExample.height_one] at h
      obtain rfl : t = 1 := SolidTorusExample.strictMono_height.injective h
      exact ⟨i, z, Or.inr rfl⟩
    · rw [← SolidTorusExample.height_neg_one] at h
      obtain rfl : t = -1 := SolidTorusExample.strictMono_height.injective h
      exact ⟨i, z, Or.inl rfl⟩

end Sutured.FourSutures
