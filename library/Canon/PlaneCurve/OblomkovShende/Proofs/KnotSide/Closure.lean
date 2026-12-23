/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Levels
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Page
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Unitary
import Canon.PlaneCurve.OblomkovShende.Proofs.Branches.Oriented

/-!
# The link of a singularity as a closed braid

If the zeros of a germ, in unitary coordinates, are the points of a centred root system, the link
of the singularity is the closure of the braid of that system: at a small radius the points of
the system on the sphere run positively and exhaust the zeros.

## Main results

* `SkeinStructure.PlaneCurve.exists_isClosure_equivalent`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Filter Metric

noncomputable section

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve Braid

variable {n k : ℕ}

/-- A turn that permutes the members, repeated. -/
theorem shift_zpow {A α : Type*} {π : Equiv.Perm A} {F : A → ℝ → α}
    (hF : ∀ a θ, F a (θ + 2 * Real.pi) = F (π a) θ) (j : ℤ) :
    ∀ a θ, F a (θ + j * (2 * Real.pi)) = F ((π ^ j) a) θ := by
  induction j using Int.induction_on with
  | zero => simp
  | succ j ih =>
    intro a θ
    rw [show θ + ((j + 1 : ℤ) : ℝ) * (2 * Real.pi) =
      θ + (j : ℤ) * (2 * Real.pi) + 2 * Real.pi by push_cast; ring, hF, ih, zpow_add_one,
      Equiv.Perm.mul_apply]
  | pred j ih =>
    intro a θ
    have h := hF (π⁻¹ a) (θ + ((-(j : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, show θ + ((-(j : ℤ) - 1 : ℤ) : ℝ) *
      (2 * Real.pi) + 2 * Real.pi = θ + ((-(j : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      ih] at h
    rw [← h, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

namespace RootSystem

variable {S : RootSystem n} {δ r : ℝ}

variable (S) in
/-- The point of the root `i` on the sphere of radius `r ^ N`, over the angle `θ` of `x`, divided
by the radius. -/
def spherePair (r : ℝ) (i : Fin n) (θ : ℝ) : ℂ × ℂ :=
  (((r ^ S.N : ℝ) : ℂ))⁻¹ • (S.param (S.levelRadius i 1 r θ) θ ^ S.N,
    S.root i (S.param (S.levelRadius i 1 r θ) θ))

variable (h : S.IsTameRadius δ) (hr : 0 < r) (hrδ : r < δ)
include h hr hrδ

/-- The pair on the sphere in terms of the level loop. -/
theorem IsTameRadius.spherePair_eq (i : Fin n) (θ : ℝ) :
    S.spherePair r i θ = ((Real.sqrt (1 - ‖S.levelLoop 1 r i θ‖ ^ 2) : ℂ) *
      Complex.exp ((θ : ℂ) * Complex.I), S.levelLoop 1 r i θ) := by
  have e := h.level_eq hr hrδ zero_le_one i θ
  rw [one_mul] at e
  have hpos := h.levelRadius_pos hr hrδ zero_le_one i θ
  have hs : Real.sqrt (1 - ‖S.levelLoop 1 r i θ‖ ^ 2) = S.levelRadius i 1 r θ ^ S.N / r ^ S.N := by
    rw [show 1 - ‖S.levelLoop 1 r i θ‖ ^ 2 = (S.levelRadius i 1 r θ ^ S.N / r ^ S.N) ^ 2 by
      linarith, Real.sqrt_sq (by positivity)]
  refine Prod.ext ?_ ?_
  · simp only [spherePair, Prod.smul_fst, smul_eq_mul, param_pow, hs]
    push_cast
    ring
  · simp only [spherePair, Prod.smul_snd, smul_eq_mul, levelLoop, div_eq_inv_mul]

/-- The level loop stays in the unit disc. -/
theorem IsTameRadius.norm_levelLoop_lt (i : Fin n) (θ : ℝ) : ‖S.levelLoop 1 r i θ‖ < 1 := by
  have e := h.level_eq hr hrδ zero_le_one i θ
  have hpos := h.levelRadius_pos hr hrδ zero_le_one i θ
  have : 0 < (S.levelRadius i 1 r θ ^ S.N / r ^ S.N) ^ 2 := by positivity
  nlinarith [norm_nonneg (S.levelLoop 1 r i θ)]

/-- The pair lies on the unit sphere. -/
theorem IsTameRadius.herm_spherePair (i : Fin n) (θ : ℝ) :
    (herm (S.spherePair r i θ) (S.spherePair r i θ)).re = 1 := by
  have e := h.level_eq hr hrδ zero_le_one i θ
  rw [one_mul] at e
  have hlt := h.norm_levelLoop_lt hr hrδ i θ
  have h0 : 0 ≤ 1 - ‖S.levelLoop 1 r i θ‖ ^ 2 := by nlinarith [norm_nonneg (S.levelLoop 1 r i θ)]
  rw [h.spherePair_eq hr hrδ]
  simp only [herm, Complex.conj_mul', norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_one, ← Complex.ofReal_pow, ← Complex.ofReal_add,
    Complex.ofReal_re, Real.sq_sqrt h0]
  ring

/-- A full turn moves a pair to the next root. -/
theorem IsTameRadius.spherePair_shift (i : Fin n) (θ : ℝ) :
    S.spherePair r i (θ + 2 * Real.pi) = S.spherePair r (S.perm i) θ := by
  rw [h.spherePair_eq hr hrδ, h.spherePair_eq hr hrδ,
    (h.isPlaneLoop_levelLoop hr hrδ zero_le_one).shift]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The pairs depend smoothly on the angle. -/
theorem IsTameRadius.contDiff_spherePair (i : Fin n) :
    ContDiff ℝ ∞ (S.spherePair r i) := by
  have hρ : ContDiff ℝ ∞ fun θ => S.levelRadius i 1 r θ :=
    ContDiff.comp (g := fun p : ℝ × ℝ => S.levelRadius i 1 r p.2) (f := fun θ => ((0 : ℝ), θ))
      (h.contDiff_levelRadius hr hrδ i (c := fun _ => (1 : ℝ)) contDiff_const fun _ => zero_le_one)
      (contDiff_const.prodMk contDiff_id)
  have hp : ContDiff ℝ ∞ fun θ => S.param (S.levelRadius i 1 r θ) θ :=
    S.contDiff_param.comp (hρ.prodMk contDiff_id)
  refine ContDiff.const_smul _ ((hp.pow _).prodMk (contDiff_iff_contDiffAt.2 fun θ => ?_))
  exact ContDiffAt.comp (f := fun θ => S.param (S.levelRadius i 1 r θ) θ) θ
    (h.contDiffAt_root (by
      rw [abs_of_pos (h.levelRadius_pos hr hrδ zero_le_one i θ)]
      exact h.levelRadius_lt hr hrδ zero_le_one i θ) i θ) hp.contDiffAt

/-- Along a root on the sphere the Hermitian product with the velocity is positive imaginary. -/
theorem IsTameRadius.im_herm_deriv_spherePair_pos (i : Fin n) (θ : ℝ) :
    0 < (herm (S.spherePair r i θ) (deriv (S.spherePair r i) θ)).im := by
  set T : ℝ → ℂ := fun θ => S.param (S.levelRadius i 1 r θ) θ with hTdef
  have hρd : HasDerivAt (fun θ => S.levelRadius i 1 r θ)
      (deriv (fun θ => S.levelRadius i 1 r θ) θ) θ := by
    have hρ : ContDiff ℝ ∞ fun θ => S.levelRadius i 1 r θ :=
      ContDiff.comp (g := fun p : ℝ × ℝ => S.levelRadius i 1 r p.2) (f := fun θ => ((0 : ℝ), θ))
        (h.contDiff_levelRadius hr hrδ i (c := fun _ => (1 : ℝ)) contDiff_const
          fun _ => zero_le_one) (contDiff_const.prodMk contDiff_id)
    exact (hρ.differentiable (by simp) θ).hasDerivAt
  set ρ' := deriv (fun θ => S.levelRadius i 1 r θ) θ
  set ρ := S.levelRadius i 1 r θ with hρdef
  have hρ0 : 0 < ρ := h.levelRadius_pos hr hrδ zero_le_one i θ
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ0.ne'
  set a : ℂ := (ρ' / ρ : ℝ) + Complex.I / S.N with ha
  have hT : HasDerivAt T (a * T θ) θ := by
    refine ((hρd.ofReal_comp).mul ((((hasDerivAt_id θ).ofReal_comp.div_const (S.N : ℂ)).mul_const
      Complex.I).cexp)).congr_deriv ?_
    simp only [hTdef, param, ha, id, ← hρdef, Complex.ofReal_div]
    push_cast
    field_simp
  have hmem : T θ ∈ ball (0 : ℂ) δ := param_mem_ball S (by
    rw [abs_of_pos hρ0]
    exact h.levelRadius_lt hr hrδ zero_le_one i θ) θ
  set B := deriv (S.root i) (T θ)
  have hA : HasDerivAt (fun θ => S.root i (T θ)) (a * (T θ * B)) θ :=
    ((h.analyticOnNhd i _ hmem).differentiableAt.hasDerivAt.scomp θ hT).congr_deriv
      (by rw [smul_eq_mul]; ring)
  have hX : HasDerivAt (fun θ => T θ ^ S.N) (a * ((S.N : ℂ) * T θ ^ S.N)) θ := by
    refine (hT.pow S.N).congr_deriv ?_
    rw [mul_comm a (T θ), show (S.N : ℂ) * T θ ^ (S.N - 1) * (T θ * a) =
      (S.N : ℂ) * (T θ ^ (S.N - 1) * T θ) * a by ring, ← pow_succ, Nat.sub_add_cancel S.N_pos]
    ring
  set κ : ℂ := (((r ^ S.N : ℝ) : ℂ))⁻¹ with hκ
  have hP : HasDerivAt (S.spherePair r i)
      (κ • (a * ((S.N : ℂ) * T θ ^ S.N), a * (T θ * B))) θ :=
    (hX.prodMk hA).const_smul κ
  set c : ℂ := ((((r ^ S.N)⁻¹) ^ 2 : ℝ) : ℂ) *
    (((S.N : ℝ) * ‖T θ ^ S.N‖ ^ 2 : ℝ) + conj (S.root i (T θ)) * (T θ * B)) with hc
  have hherm : herm (S.spherePair r i θ) (deriv (S.spherePair r i) θ) = c * a := by
    rw [hP.deriv]
    simp only [spherePair, ← hκ, herm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul, hc,
      show conj κ = κ by rw [hκ, map_inv₀, Complex.conj_ofReal]]
    push_cast
    rw [← Complex.conj_mul', hκ]
    push_cast
    ring
  have hre : (c * a).re = 0 := by
    have h1 : HasDerivAt (fun s => (herm (S.spherePair r i s) (S.spherePair r i s)).re)
        (2 * (herm (S.spherePair r i θ) (deriv (S.spherePair r i) θ)).re) θ := by
      have hd := hP
      rw [← hP.deriv] at hd
      have h2 := ((hasFDerivAt_fst.comp_hasDerivAt θ hd).norm_sq.add
        (hasFDerivAt_snd.comp_hasDerivAt θ hd).norm_sq)
      simp only [herm, Complex.add_re, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      refine h2.congr_deriv ?_
      simp [Complex.inner, mul_comm]
      ring
    rw [hherm] at h1
    have h2 : (fun s => (herm (S.spherePair r i s) (S.spherePair r i s)).re) = fun _ => 1 :=
      funext fun s => h.herm_spherePair hr hrδ i s
    rw [h2] at h1
    linarith [h1.unique (hasDerivAt_const θ (1 : ℝ))]
  have hcre : 0 < c.re := by
    rw [hc, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re]
    have hT0 : 0 < ‖T θ ^ S.N‖ := by
      rw [norm_pow, hTdef, norm_param, ← hρdef, abs_of_pos hρ0]
      positivity
    have := h.grows i _ hmem
    have := S.N_pos
    positivity
  have haim : a.im = 1 / S.N := by
    simp [ha]
  rw [hherm]
  rw [Complex.mul_re, haim] at hre
  rw [Complex.mul_im, haim]
  have hN : (0 : ℝ) < 1 / S.N := by
    have := S.N_pos
    positivity
  have e : c.re * (c.re * (1 / S.N) + c.im * a.re) = (c.re ^ 2 + c.im ^ 2) * (1 / S.N) := by
    linear_combination c.im * hre
  by_contra hneg
  have : 0 < (c.re ^ 2 + c.im ^ 2) * (1 / (S.N : ℝ)) := by positivity
  nlinarith

omit h hr hrδ

variable (S) in
/-- The curve on the sphere of the cycle of the root `i`, in the coordinates given by `Φ`. -/
def sphereCurve (Φ : (ℂ × ℂ) →L[ℂ] ℂ × ℂ) (r : ℝ) (i : Fin n) (t : ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  toReal (Φ (S.spherePair r i (Function.minimalPeriod S.perm i * t)))

include h hr hrδ

/-- The curves on the sphere are positively transverse. -/
theorem IsTameRadius.isPositiveCurve_sphereCurve {Φ : (ℂ × ℂ) →L[ℂ] ℂ × ℂ}
    (hΦ : ∀ q q', herm (Φ q) (Φ q') = herm q q') (i : Fin n) :
    IsPositiveCurve (S.sphereCurve Φ r i) := fun t => by
  have hℓ : 0 < (Function.minimalPeriod S.perm i : ℝ) := by
    exact_mod_cast (MulAction.period_pos_of_orderOf_pos (orderOf_pos S.perm) i :
      0 < MulAction.period S.perm i)
  set ℓ : ℝ := (Function.minimalPeriod S.perm i : ℝ)
  have hd : HasDerivAt (S.sphereCurve Φ r i)
      (toReal (Φ (ℓ • deriv (S.spherePair r i) (ℓ * t)))) t := by
    have h1 : HasDerivAt (S.spherePair r i) (deriv (S.spherePair r i) (ℓ * t)) (ℓ * t) :=
      ((h.contDiff_spherePair hr hrδ i).differentiable (by simp) _).hasDerivAt
    have h2 : HasDerivAt (fun t => S.spherePair r i (ℓ * t))
        (ℓ • deriv (S.spherePair r i) (ℓ * t)) t :=
      h1.scomp t (by simpa using (hasDerivAt_id t).const_mul ℓ)
    exact ((toReal.comp (Φ.restrictScalars ℝ)).hasFDerivAt).comp_hasDerivAt t h2
  rw [hd.deriv, sphereCurve, sum_conj_complexCoords_toReal, hΦ,
    show herm (S.spherePair r i (ℓ * t)) (ℓ • deriv (S.spherePair r i) (ℓ * t)) =
      (ℓ : ℂ) * herm (S.spherePair r i (ℓ * t)) (deriv (S.spherePair r i) (ℓ * t)) by
        simp [herm, Complex.real_smul]; ring, Complex.im_ofReal_mul]
  exact mul_pos hℓ (h.im_herm_deriv_spherePair_pos hr hrδ i _)

/-- The curves lie on the unit sphere. -/
theorem IsTameRadius.sphereCurve_mem {Φ : (ℂ × ℂ) →L[ℂ] ℂ × ℂ}
    (hΦ : ∀ q q', herm (Φ q) (Φ q') = herm q q') (i : Fin n)
    (t : ℝ) : S.sphereCurve Φ r i t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero,
    one_pow, sphereCurve, norm_toReal_sq, hΦ, h.herm_spherePair hr hrδ]

/-- The curves on the sphere of the cycles, in the coordinates given by `Φ` with inverse `Ψ`,
exhaust the points of the sphere of radius `r ^ N` over which the system has a root. -/
theorem IsTameRadius.exists_sphereCurve_eq_iff {Φ : (ℂ × ℂ) →L[ℂ] ℂ × ℂ} {Ψ : ℂ × ℂ → ℂ × ℂ}
    (hΦ : ∀ q q', herm (Φ q) (Φ q') = herm q q') (hΦΨ : ∀ q, Φ (Ψ q) = q)
    (hΨΦ : ∀ q, Ψ (Φ q) = q) {G : ℂ × ℂ → ℂ} {η δ₀ : ℝ}
    (hzero : ∀ q ∈ ball (0 : ℂ × ℂ) η,
      G q = 0 ↔ ∃ i, ∃ T ∈ ball (0 : ℂ) δ₀, q = (T ^ S.N, S.root i T))
    (hrδ₀ : r < δ₀) (hrη : r ^ S.N < η) {k : ℕ} {b : Fin k → Fin n}
    (hb : ∀ a, ∃! c : Fin k, S.perm.SameCycle (b c) a) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : ‖p‖ = 1) :
    (∃ c t, S.sphereCurve Φ r (b c) t = p) ↔ G (Ψ (((r ^ S.N : ℝ) : ℂ) * complexCoords p 0,
      ((r ^ S.N : ℝ) : ℂ) * complexCoords p 1)) = 0 := by
  set ε : ℝ := r ^ S.N with hεdef
  have hε : 0 < ε := by positivity
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  constructor
  · rintro ⟨c, t, rfl⟩
    set i := b c
    set θ : ℝ := Function.minimalPeriod S.perm i * t
    set T := S.param (S.levelRadius i 1 r θ) θ with hT
    have hTn : ‖T‖ = S.levelRadius i 1 r θ := by
      rw [hT, RootSystem.norm_param, abs_of_pos (h.levelRadius_pos hr hrδ zero_le_one i θ)]
    have he : ((ε : ℂ) * complexCoords (S.sphereCurve Φ r i t) 0,
        (ε : ℂ) * complexCoords (S.sphereCurve Φ r i t) 1) = Φ (T ^ S.N, S.root i T) := by
      rw [RootSystem.sphereCurve, complexCoords_toReal, RootSystem.spherePair, map_smul]
      have hrC : (r : ℂ) ^ S.N ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 hr.ne')
      simp [θ, hT, hεdef, mul_inv_cancel_left₀ hrC]
    rw [he, hΨΦ]
    have hmem : (T ^ S.N, S.root i T) ∈ ball (0 : ℂ × ℂ) η := by
      have e := (h.levelRadius_spec hr hrδ zero_le_one i θ).2
      rw [RootSystem.level, one_mul, ← hT] at e
      have e1 : ‖T ^ S.N‖ ≤ ε := by
        rw [norm_pow, hTn]
        exact pow_le_pow_left₀ (h.levelRadius_pos hr hrδ zero_le_one i θ).le
          (h.levelRadius_spec hr hrδ zero_le_one i θ).1.2 _
      have e2 : ‖S.root i T‖ ≤ ε := by
        nlinarith [norm_nonneg (S.root i T), sq_nonneg (S.levelRadius i 1 r θ ^ S.N), hε.le,
          hεdef]
      rw [mem_ball_zero_iff, Prod.norm_def]
      exact max_lt (e1.trans_lt hrη) (e2.trans_lt hrη)
    refine (hzero _ hmem).2 ⟨i, T, mem_ball_zero_iff.2 ?_, rfl⟩
    rw [hTn]
    exact (h.levelRadius_spec hr hrδ zero_le_one i θ).1.2.trans_lt hrδ₀
  · intro hG
    set z : ℂ × ℂ := ((ε : ℂ) * complexCoords p 0, (ε : ℂ) * complexCoords p 1) with hz
    have hnorm : (herm (Ψ z) (Ψ z)).re = ε ^ 2 := by
      rw [← hΦ, hΦΨ]
      have hn := norm_sq_complexCoords p
      rw [hp, one_pow] at hn
      have e : herm z z = ((ε ^ 2 : ℝ) : ℂ) *
          herm (complexCoords p 0, complexCoords p 1) (complexCoords p 0, complexCoords p 1) := by
        simp [hz, herm]
        ring
      rw [e, Complex.re_ofReal_mul, hn, mul_one]
    obtain ⟨i, T, hT, hqT⟩ := (hzero _ (mem_ball_zero_iff.2
      ((norm_le_of_herm_le hε.le hnorm.le).trans_lt hrη))).1 hG
    have hT0 : T ≠ 0 := fun e => by
      rw [hqT, e, zero_pow S.N_pos.ne', h.centred i] at hnorm
      simp [herm] at hnorm
      nlinarith
    have hlev : (‖T‖ ^ S.N) ^ 2 + ‖S.root i T‖ ^ 2 = ε ^ 2 := by
      rw [← hnorm, hqT]
      simp only [herm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_add,
        Complex.ofReal_re, norm_pow]
    have hTr : ‖T‖ ≤ r := (pow_le_pow_iff_left₀ (norm_nonneg _) hr.le S.N_pos.ne').1
      ((pow_le_pow_iff_left₀ (by positivity) hε.le two_ne_zero).1
        (by nlinarith [sq_nonneg ‖S.root i T‖]))
    set θ : ℝ := S.N * T.arg with hθ
    have hpar : S.param ‖T‖ θ = T := by
      have hN : (S.N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 S.N_pos.ne'
      rw [RootSystem.param, hθ]
      push_cast
      rw [mul_div_cancel_left₀ _ hN, Complex.norm_mul_exp_arg_mul_I]
    have hlr : ‖T‖ = S.levelRadius i 1 r θ := h.eq_levelRadius hr hrδ zero_le_one i θ
      ⟨norm_pos_iff.2 hT0, hTr.trans_lt hrδ⟩ (by rw [RootSystem.level, hpar, one_mul, hlev])
    obtain ⟨c, ⟨m, hm⟩, -⟩ := hb i
    have hℓ : (Function.minimalPeriod S.perm (b c) : ℝ) ≠ 0 := by
      exact_mod_cast (MulAction.period_pos_of_orderOf_pos (orderOf_pos S.perm) (b c) :
        0 < MulAction.period S.perm (b c)).ne'
    refine ⟨c, (θ + m * (2 * Real.pi)) / Function.minimalPeriod S.perm (b c), ?_⟩
    rw [RootSystem.sphereCurve, mul_div_cancel₀ _ hℓ,
      shift_zpow (h.spherePair_shift hr hrδ) m, hm, RootSystem.spherePair, ← hlr, hpar, ← hqT,
      map_smul, hΦΨ, show z = (ε : ℂ) • (complexCoords p 0, complexCoords p 1) by simp [hz],
      smul_smul, inv_mul_cancel₀ hεC, one_smul, toReal_complexCoords]

/-- The curves have period `2 π`. -/
theorem IsTameRadius.periodic_sphereCurve (Φ : (ℂ × ℂ) →L[ℂ] ℂ × ℂ) (i : Fin n) :
    Function.Periodic (S.sphereCurve Φ r i) (2 * Real.pi) := fun t => by
  set ℓ := Function.minimalPeriod S.perm i
  have hper : (S.perm ^ (ℓ : ℤ)) i = i :=
    (MulAction.zpow_smul_eq_iff_period_dvd (g := S.perm) (a := i)).2 dvd_rfl
  rw [sphereCurve, sphereCurve, show (ℓ : ℝ) * (t + 2 * Real.pi) =
    (ℓ : ℝ) * t + ((ℓ : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    shift_zpow (h.spherePair_shift hr hrδ) (ℓ : ℤ), hper]

/-- Two curves meet only on one component, at one parameter modulo the period. -/
theorem IsTameRadius.sphereCurve_eq {Φ : (ℂ × ℂ) →L[ℂ] ℂ × ℂ} (hinj : Function.Injective Φ)
    {i j : Fin n} {s t : ℝ} (e : S.sphereCurve Φ r i s = S.sphereCurve Φ r j t) :
    S.perm.SameCycle i j ∧ (i = j → ∃ m : ℤ, s - t = m * (2 * Real.pi)) := by
  have e' : S.spherePair r i (Function.minimalPeriod S.perm i * s) =
      S.spherePair r j (Function.minimalPeriod S.perm j * t) := hinj (toReal_injective e)
  set α : ℝ := Function.minimalPeriod S.perm i * s
  set β : ℝ := Function.minimalPeriod S.perm j * t with hβ
  rw [h.spherePair_eq hr hrδ, h.spherePair_eq hr hrδ] at e'
  obtain ⟨hX, hY⟩ := Prod.mk.injEq _ _ _ _ ▸ e'
  have hY' : ‖S.levelLoop 1 r i α‖ = ‖S.levelLoop 1 r j β‖ := congrArg _ hY
  rw [hY'] at hX
  have hne : (Real.sqrt (1 - ‖S.levelLoop 1 r j β‖ ^ 2) : ℂ) ≠ 0 := by
    have := h.norm_levelLoop_lt hr hrδ j β
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    nlinarith [norm_nonneg (S.levelLoop 1 r j β)]
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ hne hX)
  have hαβ : α = β + m * (2 * Real.pi) := by
    have := congrArg Complex.im hm
    simpa using this
  rw [hαβ, shift_zpow (h.isPlaneLoop_levelLoop hr hrδ zero_le_one).shift m] at hY
  have hj := (h.isPlaneLoop_levelLoop hr hrδ zero_le_one).injective β _ _ hY
  refine ⟨⟨m, hj⟩, ?_⟩
  rintro rfl
  obtain ⟨q, hq⟩ := (MulAction.zpow_smul_eq_iff_period_dvd (g := S.perm) (a := i)).1 hj
  refine ⟨q, ?_⟩
  have hℓ : (Function.minimalPeriod S.perm i : ℝ) ≠ 0 := by
    exact_mod_cast (MulAction.period_pos_of_orderOf_pos (orderOf_pos S.perm) i :
      0 < MulAction.period S.perm i).ne'
  refine mul_left_cancel₀ hℓ ?_
  have hq' : (m : ℝ) = (Function.minimalPeriod S.perm i : ℝ) * q := by
    have : m = (Function.minimalPeriod S.perm i : ℤ) * q := hq
    exact_mod_cast this
  simp only [α, hβ, hq'] at hαβ
  linarith

end RootSystem

/-- **The link of the singularity is the closure of the braid of its roots.** -/
theorem exists_isClosure_equivalent {f : convergentSeries} {w : ℂ × ℂ}
    (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1) {S : RootSystem n} (hc : S.IsCentred)
    (hp : S.Parametrizes (germFun f ∘ rotate w)) {β : BraidGroup n} (hβ : S.HasBraid β)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (hL : IsSingularityLink f L) :
    ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k,
      IsClosure β K ∧ L.Equivalent K.toSphere := by
  classical
  obtain ⟨ε₀, hε₀, hlink⟩ := hL
  obtain ⟨δ₀, hδ₀, hev⟩ := hp
  obtain ⟨δ, hδ⟩ := hc.exists_isTameRadius
  obtain ⟨η, hη, hzero⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < δ ∧ r < δ₀ ∧ r ^ S.N < ε₀ ∧ r ^ S.N < η := by
    have ht : Tendsto (fun r : ℝ => r ^ S.N) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by
        simpa [zero_pow S.N_pos.ne'] using (continuous_pow S.N).tendsto (0 : ℝ))
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hδ.pos),
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hδ₀.pos),
      ht.eventually_lt_const hε₀, ht.eventually_lt_const hη] with r h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨r, ⟨hrδ, hrδ₀, hrε, hrη⟩, hr : 0 < r, hbraid⟩ :=
    (hsmall.and (Eventually.and self_mem_nhdsWithin hβ)).exists
  set ε : ℝ := r ^ S.N with hεdef
  have hε : 0 < ε := by positivity
  let s := Equiv.Perm.SameCycle.setoid S.perm
  obtain ⟨k', ⟨idx⟩⟩ := Finite.exists_equiv_fin (Quotient s)
  let b : Fin k' → Fin n := fun c => (idx.symm c).out
  have hb : ∀ a, ∃! c : Fin k', S.perm.SameCycle (b c) a := fun a =>
    ⟨idx ⟦a⟧, Quotient.exact (s := s) (by simp [b]), fun c hc' => by
      have : ⟦b c⟧ = (⟦a⟧ : Quotient s) := Quotient.sound hc'
      simp only [b, Quotient.out_eq] at this
      rw [← this, Equiv.apply_symm_apply]⟩
  have hinj : ∀ Φ : (ℂ × ℂ) →L[ℂ] ℂ × ℂ, Function.Injective Φ →
      ∀ (c d : Fin k') (x y : ℝ), S.sphereCurve Φ r (b c) x = S.sphereCurve Φ r (b d) y →
        c = d ∧ ∃ m : ℤ, x - y = m * (2 * Real.pi) := by
    intro Φ hΦ c d x y e
    obtain ⟨h1, h2⟩ := hδ.sphereCurve_eq hr hrδ hΦ e
    obtain rfl : c = d := (hb (b d)).unique h1 (Equiv.Perm.SameCycle.refl _ _)
    exact ⟨rfl, h2 rfl⟩
  have hsmooth : ∀ (Φ : (ℂ × ℂ) →L[ℂ] ℂ × ℂ) c, ContDiff ℝ ∞ (S.sphereCurve Φ r (b c)) :=
    fun Φ c => (toReal.comp (Φ.restrictScalars ℝ)).contDiff.comp
      ((hδ.contDiff_spherePair hr hrδ (b c)).comp (contDiff_const.mul contDiff_id))
  have hne : ∀ Φ : (ℂ × ℂ) →L[ℂ] ℂ × ℂ, (∀ q q', herm (Φ q) (Φ q') = herm q q') → ∀ c t,
      deriv (S.sphereCurve Φ r (b c)) t ≠ 0 := fun Φ hΦ c t e => by
    have h' := hδ.isPositiveCurve_sphereCurve hr hrδ hΦ (b c) t
    simp [e, complexCoords, show (⟨0, 0⟩ : ℂ) = 0 from rfl, Fin.sum_univ_two] at h'
  let mkLink : (Φ : (ℂ × ℂ) →L[ℂ] ℂ × ℂ) → (∀ q q', herm (Φ q) (Φ q') = herm q q') →
      Function.Injective Φ →
      Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k' := fun Φ hΦ hΦi =>
    Knot.Link.ofSphereCurve (fun c => S.sphereCurve Φ r (b c)) (hsmooth Φ)
      (fun c t => hδ.sphereCurve_mem hr hrδ hΦ (b c) t)
      (fun c => hδ.periodic_sphereCurve hr hrδ Φ (b c)) (hne Φ hΦ) (hinj Φ hΦi)
  set L' := mkLink (rotate w) (herm_rotate hw)
    (Function.LeftInverse.injective (g := unrotate w) (unrotate_rotate hw))
  set L₀ := mkLink (ContinuousLinearMap.id ℂ (ℂ × ℂ)) (fun _ _ => rfl) Function.injective_id
  have hat : IsLinkAtRadius f ε L' := by
    refine ⟨Set.ext fun p => ?_, fun c =>
      hδ.isPositiveCurve_sphereCurve hr hrδ (herm_rotate hw) (b c)⟩
    simp only [Knot.Link.carrier, Set.mem_iUnion, Set.mem_range, zeroLocus, Set.mem_ofPred_eq]
    have e := hδ.exists_sphereCurve_eq_iff hr hrδ (herm_rotate hw) (rotate_unrotate hw)
      (unrotate_rotate hw) hzero hrδ₀ hrη hb (mem_sphere_zero_iff_norm.1 p.2)
    rw [Function.comp_apply, rotate_unrotate hw] at e
    refine Iff.trans ?_ e
    exact exists_congr fun c => exists_congr fun t =>
      ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  obtain ⟨L₁, hL₁, hL₁L⟩ := hlink ε hε hrε
  obtain rfl : k' = k := numComponents_eq_of_carrier_eq L' L₁ (hat.1.trans hL₁.1.symm)
  have hsame : L'.Equivalent L₁ :=
    equivalent_of_isPositiveCurve L' L₁ (hat.1.trans hL₁.1.symm) hat.2 hL₁.2
  obtain ⟨K, hK, hKL⟩ := exists_isClosure_of_sweep
    (hδ.isPlaneLoop_levelLoop hr hrδ zero_le_one) (hδ.norm_levelLoop_lt hr hrδ)
    (hδ.hasPlaneBraid_levelLoop hr hrδ hbraid) hb L₀ fun c t => by
      show S.sphereCurve (ContinuousLinearMap.id ℂ (ℂ × ℂ)) r (b c) t = _
      rw [RootSystem.sphereCurve, ContinuousLinearMap.id_apply, hδ.spherePair_eq hr hrδ]
  refine ⟨K, hK, ?_⟩
  rw [hKL]
  refine ((hsame.trans hL₁L).symm).trans (equivalent_of_rotate hw L₀ L' fun c t => ?_)
  show S.sphereCurve (rotate w) r (b c) t = toReal (rotate w
    (complexCoords (S.sphereCurve (ContinuousLinearMap.id ℂ (ℂ × ℂ)) r (b c) t) 0,
      complexCoords (S.sphereCurve (ContinuousLinearMap.id ℂ (ℂ × ℂ)) r (b c) t) 1))
  rw [RootSystem.sphereCurve, RootSystem.sphereCurve, ContinuousLinearMap.id_apply,
    complexCoords_toReal]
  simp

end SkeinStructure.PlaneCurve
