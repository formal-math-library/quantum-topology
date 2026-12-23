/-
A field on the solid torus with four longitudinal sutures.
-/
import Canon.Sutured.Diagram
import Canon.Sutured.Models.BallField
import Canon.Sutured.Models.FourSutures.Sutures

/-!
# A field on the solid torus with four longitudinal sutures

Over the disc the field is the saddle `(w₁, w₀)`, bent near the boundary so that it is vertical on
the bands; near the core it also runs along the circle, towards the point `1` and away from `-1`.
So it has two zeros, both on the core.

## Main definitions

* `Sutured.FourSutures.field`: the field.
-/

open scoped Manifold ContDiff Topology
open Module Set Filter Manifold Manifold3

noncomputable section

namespace Sutured.FourSutures

open SolidTorusExample (immersion derivEquiv scale scale_pos scale_sq turned fieldOf radius discBack
  angleBack contMDiff_discVal contMDiff_angleCoe contMDiff_immersion isOutwardPointing_iff
  re_sq_add_im_sq two_add_pos radius_immersion discBack_immersion angleBack_immersion
  differentiableAt_back)

/-- Euclidean space of dimension three. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean space of dimension two. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-! ### The coordinates of a vector along the circle and in the disc -/

/-- The differentials of the disc coordinate and of the circle coordinate on a vector with the
coordinates `c` in the turned frame. -/
theorem mvfderiv_discVal_angleCoe (p : SolidTorus) (c : E3) :
    mvfderiv (𝓡∂ 3) (fun q : SolidTorus => (SolidTorus.disc q).val) p
        ((derivEquiv p).symm (turned (SolidTorus.angle p : ℂ) c)) = !₂[c 0, c 2] ∧
      mvfderiv (𝓡∂ 3) (fun q : SolidTorus => (SolidTorus.angle q : ℂ)) p
        ((derivEquiv p).symm (turned (SolidTorus.angle p : ℂ) c)) =
        (c 1 / (2 + (SolidTorus.disc p).val 0)) •
          (Complex.I * (SolidTorus.angle p : ℂ)) := by
  set z := (SolidTorus.angle p : ℂ) with hz
  set w := (SolidTorus.disc p).val with hw
  set u := immersion p with hu
  set v := turned z c with hv
  have hpos : 0 < 2 + w 0 := two_add_pos p
  have hzz : z.re ^ 2 + z.im ^ 2 = 1 := re_sq_add_im_sq _
  have hu0 : u 0 = (2 + w 0) * z.re := rfl
  have hu1 : u 1 = (2 + w 0) * z.im := rfl
  have hv0 : v 0 = z.re * c 0 - z.im * c 1 := rfl
  have hv1 : v 1 = z.im * c 0 + z.re * c 1 := rfl
  have hline : ∀ i, HasDerivAt (fun s : ℝ => (u + s • v) i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (u i)
  have e0 : u + (0 : ℝ) • v = u := by simp
  have hru : radius u = 2 + w 0 := radius_immersion p
  have hr : HasDerivAt (fun s : ℝ => radius (u + s • v)) (c 0) 0 := by
    have hsum : (u + (0 : ℝ) • v) 0 ^ 2 + (u + (0 : ℝ) • v) 1 ^ 2 = (2 + w 0) ^ 2 := by
      rw [e0, hu0, hu1]; linear_combination (2 + w 0) ^ 2 * hzz
    refine ((((hline 0).pow 2).add ((hline 1).pow 2)).sqrt (by
      simp only [Pi.add_apply, Pi.pow_apply]; rw [hsum]; positivity)).congr_deriv ?_
    simp only [Pi.add_apply, Pi.pow_apply]
    rw [hsum, Real.sqrt_sq hpos.le, e0, hu0, hu1, hv0, hv1]
    field_simp
    linear_combination (2 * c 0 * (2 + w 0)) * hzz
  have key : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : E3 → V}
      {f : SolidTorus → V} {d : V}, DifferentiableAt ℝ G u → (∀ q, G (immersion q) = f q) →
      HasDerivAt (fun s : ℝ => G (u + s • v)) d 0 →
      mvfderiv (𝓡∂ 3) f p ((derivEquiv p).symm v) = d := by
    intro V _ _ G f d hG hf hd
    have hline' : HasDerivAt (fun s : ℝ => u + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
    obtain rfl : G ∘ immersion = f := funext hf
    rw [mvfderiv, mfderiv_comp p hG.mdifferentiableAt
      ((contMDiff_immersion p).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    refine Eq.trans (show _ = fderiv ℝ G u (derivEquiv p ((derivEquiv p).symm v)) from rfl) ?_
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (hG.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline' e0.symm).unique hd
  have hne : radius (u + (0 : ℝ) • v) ≠ 0 := by rw [e0, hru]; exact hpos.ne'
  refine ⟨key (differentiableAt_back p).2 discBack_immersion ?_,
    key (differentiableAt_back p).1 angleBack_immersion ?_⟩
  · refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (hasDerivAt_pi.2 fun i => ?_)
    fin_cases i
    · exact hr.sub_const 2
    · exact hline 2
  · refine (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (((hline 0).mul (hr.inv hne)).prodMk ((hline 1).mul (hr.inv hne)))).congr_deriv ?_
    obtain ⟨k, hk⟩ : ∃ k, k = c 1 / (2 + w 0) := ⟨_, rfl⟩
    rw [e0, hu0, hu1, hv0, hv1, ← hk, (div_eq_iff hpos.ne').1 hk.symm]
    apply Complex.ext
    · simp [hru]
      field_simp
      ring
    · simp [hru]
      field_simp
      ring

/-! ### The field -/

/-- The squared norm of a point of the disc. -/
def sqNorm (w : E2) : ℝ := w 0 ^ 2 + w 1 ^ 2

theorem sqNorm_eq (w : E2) : sqNorm w = ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [sqNorm, Fin.sum_univ_two]

theorem sqNorm_le_one {w : E2} (hw : ‖w‖ ≤ 1) : sqNorm w ≤ 1 := by
  rw [sqNorm_eq]
  exact pow_le_one₀ (norm_nonneg _) hw

theorem abs_saddle_le (w : E2) : |saddle w| ≤ sqNorm w := by
  unfold saddle sqNorm
  exact abs_le.2 ⟨by nlinarith [sq_nonneg (w 0 + w 1)], by nlinarith [sq_nonneg (w 0 - w 1)]⟩

/-- A function that rises from zero at `1 / 2` to one at `3 / 4`. -/
def rise (r : ℝ) : ℝ := Real.smoothTransition (4 * r - 2)

/-- A function that falls from one at `1 / 4` to zero at `1 / 2`. -/
def fade (r : ℝ) : ℝ := 1 - Real.smoothTransition (4 * r - 1)

theorem rise_mem (r : ℝ) : rise r ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem rise_of_le {r : ℝ} (h : r ≤ 1 / 2) : rise r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem rise_one : rise 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)

theorem fade_of_le {r : ℝ} (h : r ≤ 1 / 4) : fade r = 1 := by
  rw [fade, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem fade_of_ge {r : ℝ} (h : 1 / 2 ≤ r) : fade r = 0 := by
  rw [fade, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem fade_nonneg (r : ℝ) : 0 ≤ fade r :=
  sub_nonneg.2 (Real.smoothTransition.le_one _)

/-- The weight of the radial correction: one on the bands, less beyond. -/
def weight (w : E2) : ℝ := 1 - expNegInvGlue (saddle w ^ 2 - 1 / 2)

theorem weight_le_one (w : E2) : weight w ≤ 1 := sub_le_self _ (expNegInvGlue.nonneg _)

theorem weight_lt_one {w : E2} (h : 1 / 2 < saddle w ^ 2) : weight w < 1 :=
  sub_lt_self _ (expNegInvGlue.pos_of_pos (sub_pos.2 h))

theorem weight_of_le {w : E2} (h : saddle w ^ 2 ≤ 1 / 2) : weight w = 1 := by
  rw [weight, expNegInvGlue.zero_of_nonpos (by linarith), sub_zero]

theorem weight_nonneg (w : E2) : 0 ≤ weight w := by
  rw [weight, sub_nonneg]
  rcases le_or_gt (saddle w ^ 2 - 1 / 2) 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos h]; norm_num
  · rw [expNegInvGlue, if_neg (not_le.2 h)]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 h.le))

/-- The radial correction at a point of the disc. -/
def bend (w : E2) : ℝ := rise (sqNorm w) * (weight w * saddle w)

theorem bend_sq_lt_one {w : E2} (hw : ‖w‖ ≤ 1) : bend w ^ 2 < 1 := by
  have h1 : saddle w ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) ((abs_saddle_le w).trans (sqNorm_le_one hw))
  have h2 : (weight w * saddle w) ^ 2 < 1 := by
    rcases le_or_gt (saddle w ^ 2) (1 / 2) with h | h
    · rw [weight_of_le h, one_mul]; linarith
    · have h3 : weight w ^ 2 < 1 := pow_lt_one₀ (weight_nonneg w) (weight_lt_one h) two_ne_zero
      rw [mul_pow]
      nlinarith [sq_nonneg (weight w)]
  have h4 : rise (sqNorm w) ^ 2 ≤ 1 := pow_le_one₀ (rise_mem _).1 (rise_mem _).2
  rw [bend, mul_pow]
  nlinarith [sq_nonneg (weight w * saddle w), sq_nonneg (rise (sqNorm w))]

/-- The coordinates of the field in the frame turned along the circle. -/
def coords (q : ℂ × E2) : E3 :=
  !₂[q.2 1 - bend q.2 * q.2 0, -((2 + q.2 0) * (fade (sqNorm q.2) * q.1.im)),
    q.2 0 - bend q.2 * q.2 1]

/-- The field. -/
def field (p : SolidTorus) : TangentSpace (𝓡∂ 3) p :=
  (derivEquiv p).symm (turned (SolidTorus.angle p : ℂ)
    (coords ((SolidTorus.angle p : ℂ), (SolidTorus.disc p).val)))

theorem contDiff_sqNorm : ContDiff ℝ ∞ sqNorm :=
  ((contDiff_piLp_apply 2).pow 2).add ((contDiff_piLp_apply 2).pow 2)

theorem contDiff_saddle : ContDiff ℝ ∞ saddle :=
  contDiff_const.mul ((contDiff_piLp_apply 2).mul (contDiff_piLp_apply 2))

theorem contDiff_rise : ContDiff ℝ ∞ rise :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem contDiff_fade : ContDiff ℝ ∞ fade :=
  contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem contDiff_bend : ContDiff ℝ ∞ bend :=
  (contDiff_rise.comp contDiff_sqNorm).mul ((contDiff_const.sub (expNegInvGlue.contDiff.comp
    ((contDiff_saddle.pow 2).sub contDiff_const))).mul contDiff_saddle)

theorem contDiff_coords : ContDiff ℝ ∞ coords := by
  have h : ∀ i, ContDiff ℝ ∞ fun q : ℂ × E2 => q.2 i := fun i =>
    (contDiff_piLp_apply 2).comp contDiff_snd
  have hb : ContDiff ℝ ∞ fun q : ℂ × E2 => bend q.2 := contDiff_bend.comp contDiff_snd
  have hf : ContDiff ℝ ∞ fun q : ℂ × E2 => fade (sqNorm q.2) :=
    contDiff_fade.comp (contDiff_sqNorm.comp contDiff_snd)
  have him : ContDiff ℝ ∞ fun q : ℂ × E2 => q.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (h 1).sub (hb.mul (h 0))
  · exact ((contDiff_const.add (h 0)).mul (hf.mul him)).neg
  · exact (h 0).sub (hb.mul (h 1))

/-- The field is smooth. -/
theorem contMDiff_field :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun p => (⟨p, field p⟩ : TangentBundle (𝓡∂ 3) SolidTorus)) := by
  have h2 : ContDiff ℝ ∞ fun q : ℂ × E2 => turned q.1 (coords q) := by
    have hre : ContDiff ℝ ∞ fun q : ℂ × E2 => q.1.re := Complex.reCLM.contDiff.comp contDiff_fst
    have him : ContDiff ℝ ∞ fun q : ℂ × E2 => q.1.im := Complex.imCLM.contDiff.comp contDiff_fst
    have hc : ∀ i, ContDiff ℝ ∞ fun q : ℂ × E2 => coords q i := fun i =>
      (contDiff_piLp_apply 2).comp contDiff_coords
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact (hre.mul (hc 0)).sub (him.mul (hc 1))
    · exact (him.mul (hc 0)).add (hre.mul (hc 1))
    · exact hc 2
  exact Manifold.contMDiff_totalSpaceMk_symm_mvfderiv contMDiff_immersion derivEquiv
    (fun _ _ => rfl) (h2.comp_contMDiff (contMDiff_angleCoe.prodMk_space contMDiff_discVal))

/-- The saddle has its only zero at the centre. -/
theorem eq_zero_of_saddle_zero {w : E2} (hw : ‖w‖ ≤ 1) {r : ℝ} (hr : r ^ 2 ≤ bend w ^ 2)
    (h0 : w 1 = r * w 0) (h1 : w 0 = r * w 1) : w = 0 := by
  have hb := hr.trans_lt (bend_sq_lt_one hw)
  have e0 : (1 - r ^ 2) * w 0 = 0 := by linear_combination h1 + r * h0
  have e1 : (1 - r ^ 2) * w 1 = 0 := by linear_combination h0 + r * h1
  ext i
  fin_cases i
  · exact (mul_eq_zero.1 e0).resolve_left (by linarith)
  · exact (mul_eq_zero.1 e1).resolve_left (by linarith)

/-- The coordinates vanish at two points only. -/
theorem coords_eq_zero_iff {z : ℂ} {w : E2} (hw : ‖w‖ ≤ 1) :
    coords (z, w) = 0 ↔ w = 0 ∧ z.im = 0 := by
  constructor
  · intro h
    have e : ∀ i, coords (z, w) i = 0 := fun i => by rw [h]; rfl
    have e0 := e 0; have e1 := e 1; have e2 := e 2
    simp only [coords, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2
    obtain rfl := eq_zero_of_saddle_zero hw le_rfl (sub_eq_zero.1 e0) (sub_eq_zero.1 e2)
    refine ⟨rfl, ?_⟩
    simpa [sqNorm, fade_of_le] using e1
  · rintro ⟨rfl, h⟩
    ext i
    fin_cases i <;> simp [coords, h]

/-- A vector with zero coordinates is zero. -/
theorem turned_eq_zero_iff (z : Circle) (c : E3) : turned (z : ℂ) c = 0 ↔ c = 0 := by
  constructor
  · intro h
    have h' : ∀ i, turned (z : ℂ) c i = 0 := fun i => by rw [h]; rfl
    have hz := re_sq_add_im_sq z
    have e0 := h' 0; have e1 := h' 1; have e2 := h' 2
    simp [turned] at e0 e1 e2
    ext i
    fin_cases i
    · simp; linear_combination (z : ℂ).re * e0 + (z : ℂ).im * e1 - c 0 * hz
    · simp; linear_combination (z : ℂ).re * e1 - (z : ℂ).im * e0 - c 1 * hz
    · simpa using e2
  · rintro rfl
    ext i
    fin_cases i <;> simp [turned]

/-- The field vanishes at the points `±1` of the core. -/
theorem field_eq_zero_iff (p : SolidTorus) :
    field p = 0 ↔ (SolidTorus.disc p).val = 0 ∧ (SolidTorus.angle p : ℂ).im = 0 := by
  rw [← coords_eq_zero_iff (SolidTorus.disc p).norm_val_le, ← turned_eq_zero_iff]
  exact (derivEquiv p).symm.map_eq_zero_iff

/-- The velocity of the pair of both coordinates. -/
def velocity (q : ℂ × E2) : ℂ × E2 :=
  ((-(fade (sqNorm q.2) * q.1.im)) • (Complex.I * q.1),
    !₂[q.2 1 - bend q.2 * q.2 0, q.2 0 - bend q.2 * q.2 1])

/-- The pair of both coordinates. -/
def pair (p : SolidTorus) : ℂ × E2 := ((SolidTorus.angle p : ℂ), (SolidTorus.disc p).val)

theorem contMDiff_pair : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ × E2) ∞ pair :=
  contMDiff_angleCoe.prodMk_space contMDiff_discVal

/-- The derivative of a function of the coordinates along a vector with given coordinates. -/
theorem mvfderiv_comp_pair_turned {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ℂ × E2 → V} {d : V} (p : SolidTorus) (c : E3) (hF : DifferentiableAt ℝ F (pair p))
    (hd : HasDerivAt (fun s : ℝ => F (pair p + s • ((c 1 / (2 + (pair p).2 0)) •
      (Complex.I * (pair p).1), !₂[c 0, c 2]))) d 0) :
    mvfderiv (𝓡∂ 3) (fun q => F (pair q)) p ((derivEquiv p).symm (turned (pair p).1 c)) = d := by
  set v := (derivEquiv p).symm (turned (pair p).1 c) with hv
  set u : ℂ × E2 := ((c 1 / (2 + (pair p).2 0)) • (Complex.I * (pair p).1), !₂[c 0, c 2]) with hu
  have hp := (contMDiff_pair p).mdifferentiableAt (by simp)
  have hcomp : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {G : ℂ × E2 → W},
      DifferentiableAt ℝ G (pair p) → mvfderiv (𝓡∂ 3) (fun q => G (pair q)) p v =
        fderiv ℝ G (pair p) (mvfderiv (𝓡∂ 3) pair p v) := by
    intro W _ _ G hG
    have h := congrArg (fun L => L v) (mfderiv_comp p hG.mdifferentiableAt hp)
    rw [mfderiv_eq_fderiv] at h
    exact h
  have hvel : mvfderiv (𝓡∂ 3) pair p v = u := by
    refine Prod.ext ?_ ?_
    · refine Eq.trans ?_ (mvfderiv_discVal_angleCoe p c).2
      refine Eq.trans ?_ (hcomp (G := Prod.fst) differentiableAt_fst).symm
      rw [fderiv_fst]
      rfl
    · refine Eq.trans ?_ (mvfderiv_discVal_angleCoe p c).1
      refine Eq.trans ?_ (hcomp (G := Prod.snd) differentiableAt_snd).symm
      rw [fderiv_snd]
      rfl
  rw [hcomp hF, hvel]
  have hline : HasDerivAt (fun s : ℝ => pair p + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (pair p)
  exact (hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).unique hd

/-- The derivative along the field of a function of the coordinates. -/
theorem mvfderiv_comp_pair {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : ℂ × E2 → V}
    {d : V} (p : SolidTorus) (hF : DifferentiableAt ℝ F (pair p))
    (hd : HasDerivAt (fun s : ℝ => F (pair p + s • velocity (pair p))) d 0) :
    mvfderiv (𝓡∂ 3) (fun q => F (pair q)) p (field p) = d := by
  refine mvfderiv_comp_pair_turned p (coords (pair p)) hF ?_
  have h : velocity (pair p) = ((coords (pair p) 1 / (2 + (pair p).2 0)) •
      (Complex.I * (pair p).1), !₂[coords (pair p) 0, coords (pair p) 2]) := by
    refine Prod.ext ?_ rfl
    show _ • _ = _ • _
    congr 1
    have : 2 + (pair p).2 0 ≠ 0 := (two_add_pos p).ne'
    simp only [coords, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
  rwa [← h]

/-! ### The boundary values -/

/-- The coordinates over the boundary of the disc. -/
theorem coords_of_norm_eq_one (z : ℂ) {w : E2} (hw : ‖w‖ = 1) :
    coords (z, w) = !₂[w 1 - weight w * saddle w * w 0, 0, w 0 - weight w * saddle w * w 1] := by
  have h : sqNorm w = 1 := by rw [sqNorm_eq, hw, one_pow]
  ext i
  fin_cases i <;> simp [coords, bend, h, rise_one, fade_of_ge (show (1 : ℝ) / 2 ≤ 1 by norm_num)]

/-- The field leaves through `R₊`, enters through `R₋` and runs across the bands. -/
theorem isBoundaryVector_field (p : SolidTorus) : sutures.IsBoundaryVector p (field p) := by
  set w := (SolidTorus.disc p).val with hw
  set z := (SolidTorus.angle p : ℂ) with hz
  have hz1 : z.re ^ 2 + z.im ^ 2 = 1 := re_sq_add_im_sq (SolidTorus.angle p)
  have happ : derivEquiv p (field p) = turned z (coords (z, w)) := (derivEquiv p).apply_symm_apply _
  have hout : ‖w‖ = 1 → w 0 * (z.re * turned z (coords (z, w)) 0 +
      z.im * turned z (coords (z, w)) 1) + w 1 * turned z (coords (z, w)) 2 =
      (1 - weight w) * saddle w := by
    intro hn
    have hs : w 0 ^ 2 + w 1 ^ 2 = 1 := by
      have : sqNorm w = 1 := by rw [sqNorm_eq, hn, one_pow]
      exact this
    rw [coords_of_norm_eq_one z hn]
    simp [turned]
    unfold saddle
    linear_combination (w 0 * (w 1 - weight w * (2 * (w 0 * w 1)) * w 0)) * hz1 -
      (weight w * (2 * (w 0 * w 1))) * hs
  have hA : ∀ i q, q.2 ∈ Icc (-1 : ℝ) 1 → band i q = p → p ∈ sutures.annuli :=
    fun i q hq e => mem_iUnion.2 ⟨i, q, hq, e⟩
  have hlt : ‖w‖ = 1 → (Real.sqrt 2)⁻¹ ≤ |saddle w| → p ∉ sutures.annuli → weight w < 1 := by
    intro hn h hp
    refine weight_lt_one ?_
    have h1 : (Real.sqrt 2)⁻¹ < |saddle w| := h.lt_of_ne fun e => by
      obtain ⟨i, q, hq, e'⟩ := exists_band_eq hn e.symm.le
      exact hp (hA i q hq e')
    rw [← sq_abs]
    refine lt_of_eq_of_lt ?_ (pow_lt_pow_left₀ h1 (by positivity) two_ne_zero)
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  refine ⟨fun hp => ?_, fun hp => ?_, fun (i : Fin 4) ζ t ht (he : band i (ζ, t) = p) => ?_⟩
  · have h1 : (Real.sqrt 2)⁻¹ ≤ saddle w := by simpa using hp.1.2
    rw [isOutwardPointing_iff hp.1.1, happ, ← hw, ← hz, hout hp.1.1]
    exact mul_pos (sub_pos.2 (hlt hp.1.1 (h1.trans (le_abs_self _)) hp.2)) (hpos.trans_le h1)
  · have h1 : (Real.sqrt 2)⁻¹ ≤ -saddle w := by simpa using hp.1.2
    rw [isOutwardPointing_iff hp.1.1, show derivEquiv p (-field p) = -turned z (coords (z, w)) from
      (map_neg (derivEquiv p) _).trans (congrArg Neg.neg happ), ← hw, ← hz]
    have h2 := mul_pos (sub_pos.2 (hlt hp.1.1 (h1.trans (neg_le_abs _)) hp.2)) (hpos.trans_le h1)
    have h3 := hout hp.1.1
    simp only [PiLp.neg_apply]
    linarith
  · subst he
    refine ⟨(scale t / 2)⁻¹, inv_pos.2 (half_pos (scale_pos t)), ?_⟩
    show field (band i (ζ, t)) = (scale t / 2)⁻¹ •
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band i (ζ, s)) t (1 : ℝ)
    refine (derivEquiv (band i (ζ, t))).injective (happ.trans
      (Eq.trans ?_ ((derivEquiv (band i (ζ, t))).map_smul _ _).symm))
    rw [derivEquiv_band_vertical]
    have hw' : w = armPoint i t := rfl
    have hz' : z.re = (ζ : ℂ).re ∧ z.im = sense i * (ζ : ℂ).im := coe_turn i ζ
    have hn : ‖w‖ = 1 := norm_armPoint i t
    rw [coords_of_norm_eq_one z hn]
    have hwt : weight w = 1 := by
      refine weight_of_le ?_
      rw [hw', saddle_armPoint]
      have := scale_sq t
      have : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      nlinarith [pow_pos (scale_pos t) 2]
    have hs : w 0 ^ 2 + w 1 ^ 2 = 1 := by
      have : sqNorm w = 1 := by rw [sqNorm_eq, hn, one_pow]
      exact this
    have hd : sense i * (w 0 ^ 2 - w 1 ^ 2) = scale t := sense_mul_armPoint i t
    have hse := sense_sq i
    have hcancel : ∀ x, 2 / scale t * (scale t ^ 2 / 2 * x) = scale t * x := fun x => by
      have := (scale_pos t).ne'
      field_simp
    rw [← hw', hwt]
    unfold saddle
    ext j
    fin_cases j
    · simp [turned, hz'.1, hz'.2, hcancel]
      linear_combination ((ζ : ℂ).re * w 1) *
        (-hs - sense i * hd + (w 0 ^ 2 - w 1 ^ 2) * hse)
    · simp [turned, hz'.1, hz'.2, hcancel]
      linear_combination ((ζ : ℂ).im * w 1) * (-sense i * hs - hd)
    · simp [turned, hcancel]
      linear_combination w 0 * (-hs + sense i * hd - (w 0 ^ 2 - w 1 ^ 2) * hse)

end Sutured.FourSutures
