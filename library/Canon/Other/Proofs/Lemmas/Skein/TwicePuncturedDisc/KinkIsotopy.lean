import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.EightIsotopy

/-!
# The plumbed diagonal that is a twisted loop around both punctures

The plumbing takes the slid diagonal of slope `1` to a curve that is star shaped about the origin.
Its framing by the normal of the surface turns once about it, so it is isotopic to a round circle
whose framing makes one full turn in the plane of the radius and the vertical.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set

namespace Canon.Skein.TwicePuncturedDisc

open Skein.Torus

/-- The curve at stage `v` of rounding. -/
def kinkShape (a v t : ℝ) : (ℝ × ℝ) × ℝ :=
  ((48 * cos (2 * π * t) / (16 + 9 * (1 - v) * sin (2 * π * t) ^ 2),
    (60 - 12 * v) * sin (2 * π * t) / (16 + 9 * (1 - v) * sin (2 * π * t) ^ 2)),
    1 / 2 - 24 * a * (1 - v) * (sin (2 * π * t) * cos (2 * π * t)) /
      (16 + 9 * (1 - v) * sin (2 * π * t) ^ 2))

/-- The normal of the surface along the plumbed diagonal. -/
def kinkNormal (a t : ℝ) : (ℝ × ℝ) × ℝ :=
  (16 + 9 * sin (2 * π * t) ^ 2)⁻¹ •
    ((2 * a * (25 * sin (2 * π * t) ^ 2 - 16), -(40 * a * (sin (2 * π * t) * cos (2 * π * t)))),
      36 * sin (2 * π * t))

/-- The radial and vertical framing at stage `v`, turning once about the curve. -/
def kinkFrame (a v t : ℝ) : (ℝ × ℝ) × ℝ :=
  ((-a * (1 + 3 / 2 * v) * 4 * cos (2 * π * t) ^ 2,
    -a * (1 + 3 / 2 * v) * (5 - v) * (cos (2 * π * t) * sin (2 * π * t))), sin (2 * π * t))

/-- The round circle of radius `3` whose framing turns once. -/
def twistedCircle (σ t : ℝ) : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) :=
  (((3 * cos (2 * π * t), 3 * sin (2 * π * t)), 1 / 2),
    ((σ * cos (2 * π * t) ^ 2, σ * (cos (2 * π * t) * sin (2 * π * t))), sin (2 * π * t)))

lemma contDiff_kinkShape (a : ℝ) {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    (hm : ∀ p, v p ∈ Icc (0 : ℝ) 1) : ContDiff ℝ ∞ fun p : ℝ × ℝ => kinkShape a (v p) p.2 := by
  have hd : ∀ p : ℝ × ℝ, 16 + 9 * (1 - v p) * sin (2 * π * p.2) ^ 2 ≠ 0 :=
    fun p => (eightDenom_pos (hm p) p.2).ne'
  unfold kinkShape
  fun_prop (disch := exact hd)

lemma contDiff_kinkShape_stage (a : ℝ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ (kinkShape a v) := by
  have hd : ∀ t : ℝ, 16 + 9 * (1 - v) * sin (2 * π * t) ^ 2 ≠ 0 :=
    fun t => (eightDenom_pos hv t).ne'
  unfold kinkShape
  fun_prop (disch := exact hd)

lemma contDiff_kinkNormal (a : ℝ) : ContDiff ℝ ∞ (kinkNormal a) := by
  have hd : ∀ t : ℝ, 16 + 9 * sin (2 * π * t) ^ 2 ≠ 0 := fun t => by positivity
  unfold kinkNormal
  fun_prop (disch := exact hd)

lemma contDiff_kinkFrame (a : ℝ) {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => kinkFrame a (v p) p.2 := by
  unfold kinkFrame
  fun_prop

lemma kinkShape_mem {a v : ℝ} (ha : a ^ 2 = 1 / 100) (hv : v ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    kinkShape a v t ∈ discRegion := by
  have hd := eightDenom_pos hv t
  have hcs := sin_sq_add_cos_sq (2 * π * t)
  unfold kinkShape
  set C := cos (2 * π * t)
  set S := sin (2 * π * t)
  set D := 16 + 9 * (1 - v) * S ^ 2 with hD
  have hD16 : 16 ≤ D := by nlinarith [mul_nonneg (sub_nonneg.2 hv.2) (sq_nonneg S)]
  have hv2 : (1 - v) ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
  have hSC : (S * C) ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (S ^ 2 - C ^ 2)]
  have hh : |24 * a * (1 - v) * (S * C) / D| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, ← sqrt_sq_eq_abs, sqrt_le_left (by positivity)]
    calc (24 * a * (1 - v) * (S * C)) ^ 2 = 576 / 100 * ((1 - v) ^ 2 * (S * C) ^ 2) := by
          rw [mul_pow, mul_pow, mul_pow, ha]; ring
      _ ≤ 576 / 100 * (1 * (1 / 4)) := by gcongr
      _ ≤ (1 / 4 * D) ^ 2 := by nlinarith
  rw [abs_le] at hh
  refine ⟨mem_twicePuncturedDisc.2 ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · show (48 * C / D) ^ 2 + ((60 - 12 * v) * S / D) ^ 2 < 16
    rw [div_pow, div_pow, ← add_div, div_lt_iff₀ (by positivity)]
    have h1 : (60 - 12 * v) ^ 2 ≤ 60 ^ 2 := by nlinarith [hv.1, hv.2]
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg S),
      mul_self_le_mul_self (by norm_num) hD16]
  iterate 2
    intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hx, hy⟩ := h
    rw [div_eq_iff hd.ne'] at hx hy
    have h0 : S = 0 := (mul_eq_zero.1 (show (60 - 12 * v) * S = 0 by linarith)).resolve_left
      (by linarith [hv.2])
    have hC : C ^ 2 = 1 := by rw [h0] at hcs; linarith
    rw [hD, h0] at hx
    rcases sq_eq_one_iff.1 hC with e | e <;> rw [e] at hx <;> norm_num at hx
  all_goals
    show _ < _
    linarith

lemma periodic_kinkShape (a v t : ℝ) : kinkShape a v (t + 1) = kinkShape a v t := by
  simp only [kinkShape, sin_two_pi_mul_add_one, cos_two_pi_mul_add_one]

lemma periodic_kinkNormal (a t : ℝ) : kinkNormal a (t + 1) = kinkNormal a t := by
  simp only [kinkNormal, sin_two_pi_mul_add_one, cos_two_pi_mul_add_one]

lemma periodic_kinkFrame (a v t : ℝ) : kinkFrame a v (t + 1) = kinkFrame a v t := by
  simp only [kinkFrame, sin_two_pi_mul_add_one, cos_two_pi_mul_add_one]

lemma kinkShape_injective {a v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) {s t : ℝ}
    (h : kinkShape a v s = kinkShape a v t) : ∃ k : ℤ, t = s + k := by
  have hs := eightDenom_pos hv s
  have ht := eightDenom_pos hv t
  have e1 := sin_sq_add_cos_sq (2 * π * s)
  have e2 := sin_sq_add_cos_sq (2 * π * t)
  simp only [kinkShape, Prod.mk.injEq] at h
  obtain ⟨⟨hx, hy⟩, -⟩ := h
  rw [div_eq_div_iff hs.ne' ht.ne'] at hx hy
  set Ds := 16 + 9 * (1 - v) * sin (2 * π * s) ^ 2
  set Dt := 16 + 9 * (1 - v) * sin (2 * π * t) ^ 2
  have hx' : cos (2 * π * s) * Dt = cos (2 * π * t) * Ds := by linarith
  have hy' : sin (2 * π * s) * Dt = sin (2 * π * t) * Ds :=
    mul_left_cancel₀ (show (60 - 12 * v) ≠ 0 by linarith [hv.2]) (by linear_combination hy)
  have hD : Dt = Ds := by
    refine (sq_eq_sq₀ ht.le hs.le).1 ?_
    linear_combination (cos (2 * π * s) * Dt + cos (2 * π * t) * Ds) * hx' +
      (sin (2 * π * s) * Dt + sin (2 * π * t) * Ds) * hy' - Dt ^ 2 * e1 + Ds ^ 2 * e2
  rw [hD] at hx' hy'
  exact exists_int_of_cos_sin (mul_right_cancel₀ hs.ne' hx') (mul_right_cancel₀ hs.ne' hy')

/-- The velocity of the plumbed loop at stage `v`. -/
lemma hasDerivAt_kinkShape (a : ℝ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    HasDerivAt (kinkShape a v)
      ((-(96 * π) * sin (2 * π * t) *
          (16 + 9 * (1 - v) * sin (2 * π * t) ^ 2 + 18 * (1 - v) * cos (2 * π * t) ^ 2) /
            (16 + 9 * (1 - v) * sin (2 * π * t) ^ 2) ^ 2,
        2 * π * (60 - 12 * v) * cos (2 * π * t) * (16 - 9 * (1 - v) * sin (2 * π * t) ^ 2) /
            (16 + 9 * (1 - v) * sin (2 * π * t) ^ 2) ^ 2),
        -(48 * π * a * (1 - v)) *
          ((cos (2 * π * t) ^ 2 - sin (2 * π * t) ^ 2) *
              (16 + 9 * (1 - v) * sin (2 * π * t) ^ 2) -
            18 * (1 - v) * sin (2 * π * t) ^ 2 * cos (2 * π * t) ^ 2) /
            (16 + 9 * (1 - v) * sin (2 * π * t) ^ 2) ^ 2) t := by
  have hne := (eightDenom_pos hv t).ne'
  have hC := hasDerivAt_cos_two_pi_mul t
  have hS := hasDerivAt_sin_two_pi_mul t
  have hD : HasDerivAt (fun t => 16 + 9 * (1 - v) * sin (2 * π * t) ^ 2) _ t :=
    ((hS.fun_pow 2).const_mul (9 * (1 - v))).const_add 16
  refine HasDerivAt.prodMk (HasDerivAt.prodMk (((hC.const_mul 48).div hD hne).congr_deriv ?_)
    (((hS.const_mul (60 - 12 * v)).div hD hne).congr_deriv ?_))
    (((((hS.fun_mul hC).const_mul (24 * a * (1 - v))).div hD hne).const_sub (1 / 2)).congr_deriv ?_)
  all_goals
    push_cast
    field_simp
    ring

lemma kinkShape_turns (a : ℝ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    0 < (kinkShape a v t).1.1 * (deriv (kinkShape a v) t).1.2 -
      (kinkShape a v t).1.2 * (deriv (kinkShape a v) t).1.1 := by
  rw [(hasDerivAt_kinkShape a hv t).deriv]
  have hd := eightDenom_pos hv t
  have e := sin_sq_add_cos_sq (2 * π * t)
  simp only [kinkShape]
  set C := cos (2 * π * t)
  set S := sin (2 * π * t)
  calc (0 : ℝ) < 96 * π * (60 - 12 * v) / (16 + 9 * (1 - v) * S ^ 2) ^ 2 :=
        div_pos (mul_pos (mul_pos (by norm_num) pi_pos) (by linarith [hv.2])) (pow_pos hd 2)
    _ = _ := by
        rw [eq_comm]
        field_simp
        linear_combination (96 * (60 - 12 * v) * (16 + 9 * (1 - v) * S ^ 2)) * e

lemma kinkShape_deriv_ne_zero (a : ℝ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    deriv (kinkShape a v) t ≠ 0 := fun h => by
  simpa [h] using kinkShape_turns a hv t

lemma kinkFrame_radial {a v : ℝ} (t : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : ∃ k : ℝ,
    (kinkFrame a v t).1 = k • (kinkShape a v t).1 := by
  refine ⟨-a * (1 + 3 / 2 * v) * cos (2 * π * t) *
    (16 + 9 * (1 - v) * sin (2 * π * t) ^ 2) / 12, ?_⟩
  have hd := (eightDenom_pos hv t).ne'
  simp only [kinkFrame, kinkShape, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  generalize 16 + 9 * (1 - v) * sin (2 * π * t) ^ 2 = D at hd ⊢
  constructor <;> field_simp <;> ring

lemma kinkFrame_ne_zero {a v : ℝ} (ha : a ≠ 0) (hv : v ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    kinkFrame a v t ≠ 0 := fun h => by
  simp only [kinkFrame, Prod.mk_eq_zero, neg_mul, neg_eq_zero] at h
  obtain ⟨⟨h1, -⟩, h3⟩ := h
  have hC : cos (2 * π * t) ^ 2 = 0 :=
    (mul_eq_zero.1 h1).resolve_left
        (mul_ne_zero (mul_ne_zero ha (by linarith [hv.1])) (by norm_num))
  have := sin_sq_add_cos_sq (2 * π * t)
  rw [h3, hC] at this
  norm_num at this

lemma isDiscSpaceLink_kinkShape {a v : ℝ} (ha : a ^ 2 = 1 / 100) (hv : v ∈ Icc (0 : ℝ) 1) :
    IsDiscSpaceLink (n := 1) (fun _ => kinkShape a v) fun _ => kinkFrame a v := by
  have ha0 : a ≠ 0 := fun h => by rw [h] at ha; norm_num at ha
  refine ⟨fun _ => contDiff_kinkShape_stage a hv, fun _ => ?_, fun _ t => kinkShape_mem ha hv t,
    fun _ t => periodic_kinkShape a v t, fun _ t => periodic_kinkFrame a v t,
    fun i j s t h => ⟨Subsingleton.elim i j, kinkShape_injective hv h⟩, fun _ t => ?_⟩
  · unfold kinkFrame
    fun_prop
  · obtain ⟨k, hk⟩ := kinkFrame_radial (a := a) t hv
    exact independent_of_radial (kinkShape_turns a hv t).ne' hk (kinkFrame_ne_zero ha0 hv t)

lemma isDiscSpaceLink_kinkTurn {a d v : ℝ} (ha : a ^ 2 = 1 / 100) (hd : 0 < d)
    (hv : v ∈ Icc (0 : ℝ) 1) :
    IsDiscSpaceLink (n := 1) (fun _ => kinkShape a 0)
      fun _ t => ((1 - v) * d) • kinkNormal a t + v • kinkFrame a 0 t := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have ha0 : a ≠ 0 := fun h => by rw [h] at ha; norm_num at ha
  refine ⟨fun _ => contDiff_kinkShape_stage a h0, fun _ => ?_, fun _ t => kinkShape_mem ha h0 t,
    fun _ t => periodic_kinkShape a 0 t,
    fun _ t => by simp [periodic_kinkNormal, periodic_kinkFrame],
    fun i j s t h => ⟨Subsingleton.elim i j, kinkShape_injective h0 h⟩, fun _ t => ?_⟩
  · have hf : ContDiff ℝ ∞ fun t => kinkFrame a 0 t := by unfold kinkFrame; fun_prop
    exact ((contDiff_kinkNormal a).const_smul _).add (hf.const_smul v)
  refine independent_of_dot (N := kinkNormal a t) (kinkShape_deriv_ne_zero a h0 t) ?_ ?_
  · rw [(hasDerivAt_kinkShape a h0 t).deriv]
    have e := sin_sq_add_cos_sq (2 * π * t)
    simp only [kinkNormal, Prod.smul_mk, smul_eq_mul]
    set C := cos (2 * π * t)
    set S := sin (2 * π * t)
    have hC : C ^ 2 = 1 - S ^ 2 := by linarith
    field_simp
    simp only [hC]
    ring
  · have e := sin_sq_add_cos_sq (2 * π * t)
    simp only [kinkNormal, kinkFrame, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
    set C := cos (2 * π * t)
    set S := sin (2 * π * t)
    set D := 16 + 9 * S ^ 2
    have hD : 0 < D := by positivity
    set n₁ := 2 * a * (25 * S ^ 2 - 16)
    set n₂ := -(40 * a * (S * C))
    set n₃ := 36 * S
    have h1 : 0 < 128 * a ^ 2 * C ^ 2 + 36 * S ^ 2 := by
      rcases eq_or_ne S 0 with hs | hs
      · have : C ^ 2 = 1 := by rw [hs] at e; linarith
        rw [hs, this]; positivity
      · nlinarith [mul_pos (show (0 : ℝ) < 36 by norm_num) (sq_pos_of_ne_zero hs),
          mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 128 by norm_num) (sq_nonneg a)) (sq_nonneg C)]
    have h2 : 0 < n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 := by
      rcases eq_or_ne S 0 with hs | hs
      · have : n₁ ≠ 0 := by simp [n₁, hs, ha0]
        positivity
      · have : n₃ ≠ 0 := by simp [n₃, hs]
        positivity
    have hsum : 0 < (1 - v) * (d * (n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2) / D ^ 2) +
        v * ((128 * a ^ 2 * C ^ 2 + 36 * S ^ 2) / D) := by
      have p1 : 0 < d * (n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2) / D ^ 2 := by positivity
      have p2 : 0 < (128 * a ^ 2 * C ^ 2 + 36 * S ^ 2) / D := by positivity
      rcases eq_or_lt_of_le hv.2 with rfl | hv1
      · simpa using p2
      · nlinarith [mul_pos (sub_pos.2 hv1) p1, mul_nonneg hv.1 p2.le]
    refine ne_of_gt (hsum.trans_eq ?_)
    simp only [n₁, n₂, n₃, D]
    field_simp
    linear_combination (0 : ℝ) * e

/-- The plumbed diagonal of slope `1` in space coordinates. -/
lemma plumbAngle_slid_one (a d t : ℝ) :
    plumbAngle a d (slidDiagonal 1 (1 / 3) t, 1 / 2) = kinkShape a 0 t ∧
      plumbNormalAngle a (slidDiagonal 1 (1 / 3) t) = kinkNormal a t := by
  have hu : |(1 / 3 : ℝ)| < 1 := by norm_num
  have e := sin_sq_add_cos_sq (2 * π * t)
  have h1 := slide_denom_pos hu (2 * π * t)
  have h2 := slide_denom_pos hu (π + 1 * (2 * π * t))
  have hc : cos (π + 1 * (2 * π * t)) = -cos (2 * π * t) := by rw [one_mul, add_comm, cos_add_pi]
  have hs : sin (π + 1 * (2 * π * t)) = -sin (2 * π * t) := by rw [one_mul, add_comm, sin_add_pi]
  rw [hc] at h2
  set C := cos (2 * π * t) with hC
  set S := sin (2 * π * t) with hS
  have hp : 0 < 5 + 3 * C := by linarith [neg_one_le_cos (2 * π * t)]
  have hm : 0 < 5 - 3 * C := by linarith [cos_le_one (2 * π * t)]
  have hprod : (16 : ℝ) + 9 * S ^ 2 = (5 + 3 * C) * (5 - 3 * C) := by linear_combination 9 * e
  have k1 : cos (slide (1 / 3) (2 * π * t)) = (5 * C + 3) / (5 + 3 * C) := by
    rw [cos_slide hu, ← hC, div_eq_div_iff h1.ne' hp.ne']; ring
  have k2 : sin (slide (1 / 3) (2 * π * t)) = 4 * S / (5 + 3 * C) := by
    rw [sin_slide hu, ← hC, ← hS, div_eq_div_iff h1.ne' hp.ne']; ring
  have k3 : cos (slide (1 / 3) (π + 1 * (2 * π * t))) = (3 - 5 * C) / (5 - 3 * C) := by
    rw [cos_slide hu, hc, div_eq_div_iff h2.ne' hm.ne']; ring
  have k4 : sin (slide (1 / 3) (π + 1 * (2 * π * t))) = -(4 * S) / (5 - 3 * C) := by
    rw [sin_slide hu, hc, hs, div_eq_div_iff h2.ne' hm.ne']; ring
  simp only [plumbAngle, plumbSurfaceAngle, plumbNormalAngle, slidDiagonal, k1, k2, k3, k4,
    sub_self, mul_zero, zero_smul, add_zero, plumbSurface, plumbNormal, kinkShape, kinkNormal,
    sub_zero, mul_one, ← hC, ← hS, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, hprod]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> field_simp
  all_goals
    first
      | ring1
      | linear_combination (-25 * a * (25 - C ^ 2 * 9)⁻¹) * e

lemma isDiscSpaceLink_twistedCircle {σ : ℝ} (hσ : σ ≠ 0) :
    IsDiscSpaceLink (n := 1) (fun _ t => (twistedCircle σ t).1) fun _ t =>
        (twistedCircle σ t).2 := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have ha : ∀ t, kinkShape (1 / 10) 1 t = (twistedCircle σ t).1 := fun t => by
    simp [kinkShape, twistedCircle]
    constructor <;> ring
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ t => ha t ▸ kinkShape_mem (by norm_num) h1 t,
    fun _ t => by simp only [twistedCircle, sin_two_pi_mul_add_one, cos_two_pi_mul_add_one],
    fun _ t => by simp only [twistedCircle, sin_two_pi_mul_add_one, cos_two_pi_mul_add_one],
    fun i j s t h => ⟨Subsingleton.elim i j, kinkShape_injective (a := 1 / 10) h1
      (by rw [ha, ha]; exact h)⟩, fun _ t => ?_⟩
  · unfold twistedCircle; fun_prop
  · unfold twistedCircle; fun_prop
  · have hd := kinkShape_turns (1 / 10) h1 t
    rw [show kinkShape (1 / 10) 1 = fun t => (twistedCircle σ t).1 from funext ha] at hd
    refine independent_of_radial (p := ((twistedCircle σ t).1).1) (k := σ / 3 * cos (2 * π * t))
      hd.ne' ?_ fun h => ?_
    · simp [twistedCircle]; constructor <;> ring
    · simp only [twistedCircle, Prod.mk_eq_zero] at h
      obtain ⟨⟨h1, -⟩, h3⟩ := h
      have := sin_sq_add_cos_sq (2 * π * t)
      rw [h3, (mul_eq_zero.1 h1).resolve_left hσ] at this
      norm_num at this

/-- **The plumbed diagonal of slope `1` is a twisted circle.** -/
theorem isIsotopic_twisted {a d σ : ℝ} (ha : a ^ 2 = 1 / 100) (hd : 0 < d) (hσ : σ = -10 * a)
    (h : IsDiscSpaceLink (n := 1) (fun _ t => plumbAngle a d (slidDiagonal 1 (1 / 3) t, 1 / 2))
      fun _ t => ((1 : ℝ) * d) • plumbNormalAngle a (slidDiagonal 1 (1 / 3) t))
    (h' : IsDiscSpaceLink (n := 1) (fun _ t => (twistedCircle σ t).1)
      fun _ t => (twistedCircle σ t).2) :
    h.link.IsIsotopic h'.link := by
  have hmid := isDiscSpaceLink_kinkShape ha (v := 0) (by simp)
  refine .trans _ hmid.link _ (h.isIsotopic hmid (fun _ p => kinkShape a 0 p.2)
    (fun _ p => ((1 - smoothTransition p.1) * d) • kinkNormal a p.2 +
      smoothTransition p.1 • kinkFrame a 0 p.2)
    (fun _ => contDiff_kinkShape a contDiff_const fun _ => by simp) (fun _ => ?_)
    (fun u _ => isDiscSpaceLink_kinkTurn ha hd (smoothTransition_mem u)) (fun _ t => ?_)
    fun _ t => by simp [smoothTransition.one]) ?_
  · exact (((contDiff_const.sub
      ((smoothTransition.contDiff : ContDiff ℝ ∞ _).comp contDiff_fst)).mul
      contDiff_const).smul ((contDiff_kinkNormal a).comp contDiff_snd)).add
      (((smoothTransition.contDiff : ContDiff ℝ ∞ _).comp contDiff_fst).smul
        (contDiff_kinkFrame a contDiff_const))
  · obtain ⟨e1, e2⟩ := plumbAngle_slid_one a d t
    simp only [smoothTransition.zero, e1, e2, sub_zero, one_mul, zero_smul, add_zero, true_and]
  refine hmid.isIsotopic h' (fun _ p => kinkShape a (smoothTransition p.1) p.2)
    (fun _ p => kinkFrame a (smoothTransition p.1) p.2)
    (fun _ => contDiff_kinkShape a ((smoothTransition.contDiff : ContDiff ℝ ∞ _).comp contDiff_fst)
      fun p => smoothTransition_mem p.1)
    (fun _ => contDiff_kinkFrame a ((smoothTransition.contDiff : ContDiff ℝ ∞ _).comp contDiff_fst))
    (fun u _ => isDiscSpaceLink_kinkShape ha (smoothTransition_mem u))
    (fun _ t => by simp [smoothTransition.zero]) fun _ t => ?_
  simp only [smoothTransition.one, kinkShape, kinkFrame, twistedCircle, hσ, Prod.mk.injEq]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩, trivial⟩ <;> ring

end Canon.Skein.TwicePuncturedDisc

end
