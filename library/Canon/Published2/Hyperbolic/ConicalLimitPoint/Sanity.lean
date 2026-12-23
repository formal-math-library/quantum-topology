/-
Tests for the conical limit points of a group of isometries of hyperbolic 3-space.
-/
import Canon.Published2.Hyperbolic.ConicalLimitPoint
import Canon.Hyperbolic.LimitSet.Sanity
import Canon.Lemmas.Kleinian.Uniformisation.LimitSetConj

/-!
# Tests for `Published2.Hyperbolic.IsConicalLimitPoint`

* Two geodesic rays with the same end are never farther apart than at the start, so neither the ray
  nor the base point matters; every point at infinity is the end of a ray.
* A point of the plane is conical exactly when orbit points accumulate at it inside a cone.
* Conical limit points are limit points and are permuted by the group.
* For a cocompact group every point at infinity is conical; for a loxodromic cyclic group the two
  fixed points are, for a finite group none is.
* The fixed point of a parabolic cyclic group is a limit point that is not conical.
-/

noncomputable section

namespace Published2.Hyperbolic.ConicalLimitPointSanity

open Filter Topology Set Complex _root_.Hyperbolic
open scoped NNReal OnePoint MatrixGroups

/-! ### Geodesic rays -/

/-- The squared Euclidean distance from the origin tends to infinity along a map to `∞`. -/
theorem tendsto_normSq_add {c : ℝ≥0 → UpperHalfSpace} (h : Tendsto c atTop (idealNhds ∞)) :
    Tendsto (fun u => normSq (c u).z + (c u).t ^ 2) atTop atTop := by
  rw [tendsto_idealNhds_infty_iff, ← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded] at h
  refine tendsto_atTop_mono (fun u => ?_) (h.atTop_mul_atTop₀ h)
  rw [Prod.norm_def]
  rcases le_total ‖(c u).z‖ ‖(c u).t‖ with h' | h'
  · rw [max_eq_right h', Real.norm_eq_abs, abs_mul_abs_self, ← sq]
    exact le_add_of_nonneg_left (normSq_nonneg _)
  · rw [max_eq_left h', ← sq, ← normSq_eq_norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- Along a map to `∞` the squared distances to two points have ratio tending to one. -/
theorem tendsto_ratio {c : ℝ≥0 → UpperHalfSpace} (h : Tendsto c atTop (idealNhds ∞))
    (x : UpperHalfSpace) :
    Tendsto (fun u => 2 * x.t * (c u).t * Real.cosh (dist x (c u)) /
      (normSq (c u).z + (c u).t ^ 2)) atTop (𝓝 1) := by
  have hN := tendsto_normSq_add h
  have hsqrt : Tendsto (fun u => (√(normSq (c u).z + (c u).t ^ 2))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp hN).inv_tendsto_atTop
  have hinv : Tendsto (fun u => (normSq (c u).z + (c u).t ^ 2)⁻¹) atTop (𝓝 0) :=
    hN.inv_tendsto_atTop
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (g := fun u => (normSq x.z + x.t ^ 2) * (normSq (c u).z + (c u).t ^ 2)⁻¹ +
    2 * ‖x.z‖ * (√(normSq (c u).z + (c u).t ^ 2))⁻¹) (fun _ => dist_nonneg) (fun u => ?_) ?_
  · set N := normSq (c u).z + (c u).t ^ 2
    have hNpos : 0 < N := add_pos_of_nonneg_of_pos (normSq_nonneg _) (pow_pos (c u).t_pos 2)
    have hx := x.t_pos
    have hc := (c u).t_pos
    have hre : |(x.z * starRingEnd ℂ (c u).z).re| ≤ ‖x.z‖ * √N := by
      refine (abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
      gcongr
      rw [Complex.norm_def]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have heq : 2 * x.t * (c u).t * Real.cosh (dist x (c u)) / N - 1 =
        ((normSq x.z + x.t ^ 2) - 2 * (x.z * starRingEnd ℂ (c u).z).re) * N⁻¹ := by
      rw [UpperHalfSpace.cosh_dist, normSq_sub]
      field_simp
      ring
    have hs : √N * N⁻¹ = (√N)⁻¹ := by
      have := Real.mul_self_sqrt hNpos.le
      have h0 : √N ≠ 0 := (Real.sqrt_pos.2 hNpos).ne'
      field_simp
      nlinarith
    rw [Real.dist_eq, heq, abs_mul, abs_of_pos (inv_pos.2 hNpos)]
    calc |normSq x.z + x.t ^ 2 - 2 * (x.z * starRingEnd ℂ (c u).z).re| * N⁻¹
        ≤ (|normSq x.z + x.t ^ 2| + |2 * (x.z * starRingEnd ℂ (c u).z).re|) * N⁻¹ := by
          gcongr
          exact abs_sub _ _
      _ ≤ ((normSq x.z + x.t ^ 2) + 2 * (‖x.z‖ * √N)) * N⁻¹ := by
          gcongr
          · exact (abs_of_nonneg (add_nonneg (normSq_nonneg _) (sq_nonneg _))).le
          · rw [abs_mul, abs_two]
            gcongr
      _ = _ := by rw [← hs]; ring
  · simpa using (hinv.const_mul (normSq x.z + x.t ^ 2)).add (hsqrt.const_mul (2 * ‖x.z‖))

/-- The quotient `cosh u / cosh (u - s)` tends to `exp s`. -/
theorem tendsto_cosh_div (s : ℝ≥0) :
    Tendsto (fun u : ℝ≥0 => Real.cosh (u : ℝ) / Real.cosh ((u : ℝ) - s)) atTop
      (𝓝 (Real.exp s)) := by
  have hcoe : Tendsto (fun u : ℝ≥0 => ((u : ℝ))) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  have h0 : Tendsto (fun u : ℝ≥0 => Real.exp (-(2 * (u : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hcoe.const_mul_atTop two_pos)
  have h1 : Tendsto (fun u : ℝ≥0 => (1 + Real.exp (-(2 * (u : ℝ)))) /
      (Real.exp (-s) + Real.exp s * Real.exp (-(2 * (u : ℝ))))) atTop
      (𝓝 ((1 + 0) / (Real.exp (-s) + Real.exp s * 0))) :=
    (h0.const_add 1).div ((h0.const_mul _).const_add _) (by simp [(Real.exp_pos _).ne'])
  have h2 : (1 + 0) / (Real.exp (-s) + Real.exp s * 0) = Real.exp s := by
    rw [mul_zero, add_zero, add_zero, Real.exp_neg, one_div, inv_inv]
  rw [h2] at h1
  refine h1.congr fun u => ?_
  have hu := Real.exp_pos (u : ℝ)
  rw [Real.cosh_eq, Real.cosh_eq, div_div_div_cancel_right₀ two_ne_zero,
    show -(2 * (u : ℝ)) = -u + -u by ring, Real.exp_add,
    show -((u : ℝ) - s) = s + -u by ring, sub_eq_add_neg, Real.exp_add, Real.exp_add,
    Real.exp_neg (u : ℝ), Real.exp_neg (s : ℝ)]
  field_simp

/-- **Geodesic rays ending at `∞` are vertical.** -/
theorem ray_infty {c : ℝ≥0 → UpperHalfSpace} (hc : Isometry c)
    (h : Tendsto c atTop (idealNhds ∞)) (s : ℝ≥0) :
    (c s).z = (c 0).z ∧ (c s).t = (c 0).t * Real.exp s := by
  have hd : ∀ a b : ℝ≥0, dist (c a) (c b) = |(a : ℝ) - b| := fun a b => by
    rw [hc.dist_eq, NNReal.dist_eq]
  have ht0 := (c 0).t_pos
  have hts := (c s).t_pos
  have h1 : Tendsto (fun u : ℝ≥0 => (c 0).t / (c s).t *
      (Real.cosh (u : ℝ) / Real.cosh ((u : ℝ) - s))) atTop (𝓝 (1 / 1)) := by
    refine ((tendsto_ratio h (c 0)).div (tendsto_ratio h (c s)) one_ne_zero).congr fun u => ?_
    have hN : 0 < normSq (c u).z + (c u).t ^ 2 :=
      add_pos_of_nonneg_of_pos (normSq_nonneg _) (pow_pos (c u).t_pos 2)
    have hu := (c u).t_pos
    have hch := Real.cosh_pos ((u : ℝ) - s)
    rw [Pi.div_apply, hd, hd, NNReal.coe_zero, zero_sub, abs_neg, Real.cosh_abs, Real.cosh_abs,
      ← Real.cosh_neg ((s : ℝ) - u), neg_sub]
    field_simp
  have h2 := tendsto_nhds_unique h1 ((tendsto_cosh_div s).const_mul _)
  have h3 : (c s).t = (c 0).t * Real.exp s := by
    rw [div_one, div_mul_eq_mul_div, eq_comm, div_eq_one_iff_eq hts.ne'] at h2
    exact h2.symm
  refine ⟨?_, h3⟩
  have h4 := UpperHalfSpace.cosh_dist (c s) (c 0)
  have hE := Real.exp_pos (s : ℝ)
  rw [hd, NNReal.coe_zero, sub_zero, Real.cosh_abs, h3, Real.cosh_eq, Real.exp_neg] at h4
  have h5 : normSq ((c s).z - (c 0).z) = 0 := by
    field_simp at h4
    nlinarith
  exact sub_eq_zero.1 (normSq_eq_zero.1 h5)

/-- Some Möbius transformation moves a given point at infinity to `∞`. -/
theorem exists_smul_eq_infty (p : OnePoint ℂ) :
    ∃ g : SL(2, ℂ), Matrix.SpecialLinearGroup.toGL g • p = ∞ := by
  induction p using OnePoint.rec with
  | infty => exact ⟨1, by simp⟩
  | coe z =>
    refine ⟨⟨!![0, -1; 1, -z], by simp [Matrix.det_fin_two]⟩, ?_⟩
    rw [OnePoint.smul_some_eq_ite, if_pos]
    simp [Matrix.SpecialLinearGroup.toGL]

/-- **Two rays with the same end** are never farther apart than at the start. -/
theorem dist_ray_le {c c' : ℝ≥0 → UpperHalfSpace} (hc : Isometry c) (hc' : Isometry c')
    {p : OnePoint ℂ} (h : Tendsto c atTop (idealNhds p)) (h' : Tendsto c' atTop (idealNhds p))
    (s : ℝ≥0) : dist (c s) (c' s) ≤ dist (c 0) (c' 0) := by
  obtain ⟨g, hg⟩ := exists_smul_eq_infty p
  have key : ∀ {b b' : ℝ≥0 → UpperHalfSpace}, Isometry b → Isometry b' →
      Tendsto b atTop (idealNhds ∞) → Tendsto b' atTop (idealNhds ∞) →
      dist (b s) (b' s) ≤ dist (b 0) (b' 0) := by
    intro b b' hb hb' k k'
    rw [← abs_of_nonneg (dist_nonneg (x := b s)), ← abs_of_nonneg (dist_nonneg (x := b 0)),
      ← Real.cosh_le_cosh, UpperHalfSpace.cosh_dist, UpperHalfSpace.cosh_dist,
      (ray_infty hb k s).1, (ray_infty hb k s).2, (ray_infty hb' k' s).1, (ray_infty hb' k' s).2]
    have ht := (b 0).t_pos
    have ht' := (b' 0).t_pos
    have hE := Real.exp_pos (s : ℝ)
    have hE1 : 1 ≤ Real.exp (s : ℝ) := Real.one_le_exp s.2
    have hn := normSq_nonneg ((b 0).z - (b' 0).z)
    gcongr 1 + ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : normSq ((b 0).z - (b' 0).z) ≤ normSq ((b 0).z - (b' 0).z) * Real.exp s ^ 2 :=
      le_mul_of_one_le_right hn (one_le_pow₀ hE1)
    have h2 : 0 ≤ 2 * (b 0).t * (b' 0).t := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h1 h2]
  have := key ((isometry_smul _ g).comp hc) ((isometry_smul _ g).comp hc')
    (hg ▸ (tendsto_smul_idealNhds g p).comp h) (hg ▸ (tendsto_smul_idealNhds g p).comp h')
  simpa [dist_smul] using this

/-- The vertical ray over `0` that goes up to `∞`. -/
def upRay (s : ℝ≥0) : UpperHalfSpace :=
  UpperHalfSpace.mk 0 (Real.exp s) (Real.exp_pos _)

/-- The vertical ray that goes down to the point `z` of the plane. -/
def downRay (z : ℂ) (s : ℝ≥0) : UpperHalfSpace :=
  UpperHalfSpace.mk z (Real.exp (-s)) (Real.exp_pos _)

/-- The vertical ray upwards is parametrised by arc length. -/
theorem isometry_upRay : Isometry upRay := Isometry.of_dist_eq fun a b => by
  rw [upRay, upRay, dist_mk_mk_of_z_eq, ← Real.exp_sub, Real.log_exp, NNReal.dist_eq, abs_sub_comm]

/-- The vertical ray downwards is parametrised by arc length. -/
theorem isometry_downRay (z : ℂ) : Isometry (downRay z) := Isometry.of_dist_eq fun a b => by
  rw [downRay, downRay, dist_mk_mk_of_z_eq, ← Real.exp_sub, Real.log_exp, NNReal.dist_eq]
  ring_nf

/-- The vertical ray upwards ends at `∞`. -/
theorem tendsto_upRay : Tendsto upRay atTop (idealNhds ∞) :=
  tendsto_idealNhds_infty_of_t
    (Real.tendsto_exp_atTop.comp (NNReal.tendsto_coe_atTop.2 tendsto_id))

/-- The vertical ray downwards over `z` ends at `z`. -/
theorem tendsto_downRay (z : ℂ) : Tendsto (downRay z) atTop (idealNhds (z : OnePoint ℂ)) :=
  tendsto_idealNhds_coe_iff.2 (tendsto_const_nhds.prodMk_nhds
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)))

/-- Every point at infinity is the end of a ray. -/
theorem exists_ray (p : OnePoint ℂ) :
    ∃ ray : ℝ≥0 → UpperHalfSpace, Isometry ray ∧ Tendsto ray atTop (idealNhds p) := by
  induction p using OnePoint.rec with
  | infty => exact ⟨upRay, isometry_upRay, tendsto_upRay⟩
  | coe z => exact ⟨downRay z, isometry_downRay z, tendsto_downRay z⟩

/-! ### First properties -/

variable {Γ Γ' : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- **Independence of the ray and of the base point**: for any ray that ends at `p` and any point
`x`, the point `p` is conical when the ray comes within a bounded distance of the orbit of `x`
arbitrarily far out. -/
theorem isConicalLimitPoint_iff {c : ℝ≥0 → UpperHalfSpace} (hc : Isometry c) {p : OnePoint ℂ}
    (h : Tendsto c atTop (idealNhds p)) (x : UpperHalfSpace) :
    IsConicalLimitPoint Γ p ↔ ∃ C : ℝ, ∃ᶠ s in atTop, ∃ γ ∈ Γ, dist (c s) (γ x) ≤ C := by
  set o := UpperHalfSpace.mk 0 1 one_pos with ho
  constructor
  · rintro ⟨C, ray, hray, hp, hC⟩
    refine ⟨dist (c 0) (ray 0) + C + dist o x, hC.mono ?_⟩
    rintro s ⟨γ, hγ, hs⟩
    refine ⟨γ, hγ, (dist_triangle4 (c s) (ray s) (γ o) (γ x)).trans ?_⟩
    rw [γ.dist_eq]
    gcongr
    exact dist_ray_le hc hray h hp s
  · rintro ⟨C, hC⟩
    refine ⟨C + dist x o, c, hc, h, hC.mono ?_⟩
    rintro s ⟨γ, hγ, hs⟩
    refine ⟨γ, hγ, (dist_triangle (c s) (γ x) (γ o)).trans ?_⟩
    rw [γ.dist_eq]
    gcongr

/-- A conical limit point is a limit point. -/
theorem mem_limitSet_of_isConicalLimitPoint {p : OnePoint ℂ} (h : IsConicalLimitPoint Γ p) :
    p ∈ limitSet Γ := by
  obtain ⟨C, ray, hray, hp, hC⟩ := h
  set o := UpperHalfSpace.mk 0 1 one_pos with ho
  classical
  let y : ℝ≥0 → UpperHalfSpace := fun s =>
    if hs : ∃ γ ∈ Γ, dist (ray s) (γ o) ≤ C then hs.choose o else ray s
  have hy : Tendsto y atTop (idealNhds p) := by
    refine UpperHalfSpace.tendsto_idealNhds_of_dist_le (R := max C 0) (fun s => ?_) hp
    by_cases hs : ∃ γ ∈ Γ, dist (ray s) (γ o) ≤ C
    · simp only [y, dif_pos hs]
      rw [dist_comm]
      exact hs.choose_spec.2.trans (le_max_left _ _)
    · simp [y, dif_neg hs]
  refine hy.frequently (hC.mono fun s hs => ?_)
  exact ⟨hs.choose, hs.choose_spec.1, by simp only [y, dif_pos hs]; rfl⟩

/-- A larger group has more conical limit points. -/
theorem isConicalLimitPoint_mono {p : OnePoint ℂ} (h : IsConicalLimitPoint Γ p) (hΓ : Γ ≤ Γ') :
    IsConicalLimitPoint Γ' p := by
  obtain ⟨C, ray, hray, hp, hC⟩ := h
  exact ⟨C, ray, hray, hp, hC.mono fun s ⟨γ, hγ, hs⟩ => ⟨γ, hΓ hγ, hs⟩⟩

/-- **The orbit approaches inside a cone**: a point `z` of the plane is a conical limit point when
orbit points `(w, t)` with `|w - z| ≤ K t` accumulate at it. -/
theorem isConicalLimitPoint_coe_iff (z : ℂ) :
    IsConicalLimitPoint Γ (z : OnePoint ℂ) ↔ ∃ K : ℝ, ∃ᶠ x in idealNhds (z : OnePoint ℂ),
      (∃ γ ∈ Γ, γ (UpperHalfSpace.mk 0 1 one_pos) = x) ∧ ‖x.z - z‖ ≤ K * x.t := by
  set o := UpperHalfSpace.mk 0 1 one_pos with ho
  rw [isConicalLimitPoint_iff (isometry_downRay z) (tendsto_downRay z) o]
  constructor
  · rintro ⟨C, hC⟩
    classical
    let y : ℝ≥0 → UpperHalfSpace := fun s =>
      if hs : ∃ γ ∈ Γ, dist (downRay z s) (γ o) ≤ C then hs.choose o else downRay z s
    have hy : Tendsto y atTop (idealNhds (z : OnePoint ℂ)) := by
      refine UpperHalfSpace.tendsto_idealNhds_of_dist_le (R := max C 0) (fun s => ?_)
        (tendsto_downRay z)
      by_cases hs : ∃ γ ∈ Γ, dist (downRay z s) (γ o) ≤ C
      · simp only [y, dif_pos hs]
        rw [dist_comm]
        exact hs.choose_spec.2.trans (le_max_left _ _)
      · simp [y, dif_neg hs]
    refine ⟨√(2 * Real.exp C * Real.cosh C), hy.frequently (hC.mono fun s hs => ?_)⟩
    have hys : y s = hs.choose o := by simp only [y, dif_pos hs]
    refine ⟨⟨hs.choose, hs.choose_spec.1, hys.symm⟩, ?_⟩
    have hd : dist (downRay z s) (y s) ≤ C := hys ▸ hs.choose_spec.2
    have hC0 : 0 ≤ C := dist_nonneg.trans hd
    have ht := (y s).t_pos
    have hr : 0 < (downRay z s).t := (downRay z s).t_pos
    have h1 : (downRay z s).t ≤ (y s).t * Real.exp C :=
      (UpperHalfSpace.t_le_mul_exp_dist _ _).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hd) ht.le)
    have h2 : Real.cosh (dist (downRay z s) (y s)) ≤ Real.cosh C := by
      rwa [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg hC0]
    rw [UpperHalfSpace.cosh_dist] at h2
    have h3 : normSq ((downRay z s).z - (y s).z) ≤ 2 * (downRay z s).t * (y s).t * Real.cosh C := by
      have h4 : (normSq ((downRay z s).z - (y s).z) + ((downRay z s).t - (y s).t) ^ 2) /
          (2 * (downRay z s).t * (y s).t) ≤ Real.cosh C := by linarith
      rw [div_le_iff₀ (by positivity)] at h4
      nlinarith [sq_nonneg ((downRay z s).t - (y s).t)]
    rw [← Real.sqrt_sq ht.le, ← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [← normSq_eq_norm_sq, ← normSq_neg, neg_sub]
    refine h3.trans ?_
    have h5 : 2 * (downRay z s).t * (y s).t * Real.cosh C ≤
        2 * ((y s).t * Real.exp C) * (y s).t * Real.cosh C := by
      gcongr
    exact h5.trans_eq (by ring)
  · rintro ⟨K, hK⟩
    have hcosh : ∀ a : ℝ, 1 + a ^ 2 / 2 ≤ Real.cosh a := fun a => by
      have h1 : |a / 2| ≤ |Real.sinh (a / 2)| := by
        rw [Real.abs_sinh]
        exact Real.self_le_sinh_iff.2 (abs_nonneg _)
      have h2 := sq_le_sq.2 h1
      have h3 := Real.cosh_two_mul (a / 2)
      rw [mul_div_cancel₀ _ two_ne_zero, Real.cosh_sq'] at h3
      nlinarith
    have hlim : Tendsto (fun x : UpperHalfSpace => (-Real.log x.t).toNNReal)
        (idealNhds (z : OnePoint ℂ)) atTop := by
      have h1 : Tendsto (fun x : UpperHalfSpace => x.t) (idealNhds (z : OnePoint ℂ)) (𝓝 0) :=
        (continuous_snd.tendsto ((z, 0) : ℂ × ℝ)).comp (tendsto_idealNhds_coe_iff.1 tendsto_id)
      have h2 : Tendsto (fun x : UpperHalfSpace => x.t) (idealNhds (z : OnePoint ℂ)) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun x => x.t_pos⟩
      exact tendsto_real_toNNReal_atTop.comp
        (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h2))
    have hsmall : ∀ᶠ x : UpperHalfSpace in idealNhds (z : OnePoint ℂ), x.t < 1 :=
      ((continuous_snd.tendsto ((z, 0) : ℂ × ℝ)).comp
        (tendsto_idealNhds_coe_iff.1 tendsto_id)).eventually (gt_mem_nhds one_pos)
    refine ⟨|K|, hlim.frequently ((hK.and_eventually hsmall).mono ?_)⟩
    rintro x ⟨⟨⟨γ, hγ, rfl⟩, hx⟩, hx1⟩
    refine ⟨γ, hγ, ?_⟩
    have ht := (γ o).t_pos
    have hray : (downRay z (-Real.log (γ o).t).toNNReal).t = (γ o).t := by
      rw [downRay, UpperHalfSpace.mk_t, Real.coe_toNNReal _ (neg_nonneg.2
        (Real.log_nonpos ht.le hx1.le)), neg_neg, Real.exp_log ht]
    rw [← abs_of_nonneg (dist_nonneg (x := downRay z _)), ← Real.cosh_le_cosh,
      UpperHalfSpace.cosh_dist, hray]
    refine le_trans ?_ (hcosh K)
    rw [sub_self, zero_pow two_ne_zero, add_zero, ← normSq_neg, neg_sub, normSq_eq_norm_sq]
    gcongr 1 + ?_
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have h1 : ‖(γ o).z - z‖ ^ 2 ≤ (K * (γ o).t) ^ 2 := by
      gcongr
    calc ‖(γ o).z - z‖ ^ 2 * 2 ≤ (K * (γ o).t) ^ 2 * 2 := by gcongr
      _ = _ := by ring

/-- Conjugating a group by a matrix moves its conical limit points by the Möbius transformation. -/
theorem isConicalLimitPoint_conj (g : SL(2, ℂ)) {p : OnePoint ℂ} (h : IsConicalLimitPoint Γ p) :
    IsConicalLimitPoint (Γ.map (MulAut.conj (moebius g)).toMonoidHom) (moebiusAtInfinity g p) := by
  obtain ⟨C, ray, hray, hp, hC⟩ := h
  change IsConicalLimitPoint _ (Matrix.SpecialLinearGroup.toGL g • p)
  rw [isConicalLimitPoint_iff ((isometry_smul _ g).comp hray)
    ((tendsto_smul_idealNhds g p).comp hp) (g • UpperHalfSpace.mk 0 1 one_pos)]
  refine ⟨C, hC.mono ?_⟩
  rintro s ⟨γ, hγ, hs⟩
  refine ⟨_, Subgroup.mem_map_of_mem _ hγ, le_trans (le_of_eq ?_) hs⟩
  rw [← dist_smul g (ray s)]
  congr 1
  exact congrArg (fun x => moebius g (γ x)) ((moebius g).symm_apply_apply _)

/-- The orientation preserving elements of a group permute its conical limit points. -/
theorem isConicalLimitPoint_moebiusAtInfinity {g : SL(2, ℂ)} (hg : moebius g ∈ Γ) {p : OnePoint ℂ}
    (h : IsConicalLimitPoint Γ p) : IsConicalLimitPoint Γ (moebiusAtInfinity g p) := by
  refine isConicalLimitPoint_mono (isConicalLimitPoint_conj g h) ?_
  rintro _ ⟨γ, hγ, rfl⟩
  exact Γ.mul_mem (Γ.mul_mem hg hγ) (Γ.inv_mem hg)

/-! ### Examples -/

/-- **Cocompact groups**: if every point of hyperbolic space is within distance `C` of the orbit of
`(0, 1)`, every point at infinity is a conical limit point with constant `C`. -/
theorem isConicalLimitPointWith_of_forall {C : ℝ}
    (h : ∀ x, ∃ γ ∈ Γ, dist x (γ (UpperHalfSpace.mk 0 1 one_pos)) ≤ C) (p : OnePoint ℂ) :
    IsConicalLimitPointWith Γ C p := by
  obtain ⟨ray, hray, hp⟩ := exists_ray p
  exact ⟨ray, hray, hp, Frequently.of_forall fun s => h (ray s)⟩

/-- The group generated by the dilation `z ↦ exp 2 * z`. -/
def dilationGroup : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  Subgroup.zpowers (moebius (affineMatrix 2 0))

/-- The powers of the dilation on the base point. -/
theorem dilation_zpow_apply (n : ℤ) :
    (moebius (affineMatrix 2 0) ^ n) (UpperHalfSpace.mk 0 1 one_pos) =
      UpperHalfSpace.mk 0 (Real.exp (2 * n)) (Real.exp_pos _) := by
  rw [← map_zpow, LimitSetSanity.affineMatrix_zpow]
  refine UpperHalfSpace.ext ?_ ?_
  · exact (affineMatrix_smul_z _ _ _).trans (by simp)
  · exact (affineMatrix_smul_t _ _ _).trans (by simp [mul_comm])

/-- The fixed points `0` and `∞` of a loxodromic element are conical, here with constant `0`. -/
theorem isConicalLimitPointWith_dilationGroup {p : OnePoint ℂ} (hp : p ∈ limitSet dilationGroup) :
    IsConicalLimitPointWith dilationGroup 0 p := by
  rw [dilationGroup, LimitSetSanity.limitSet_dilation (by norm_num)] at hp
  have hfreq : ∃ᶠ s : ℝ≥0 in atTop, ∃ n : ℕ, s = 2 * n :=
    frequently_atTop.2 fun a => ⟨2 * (⌈a⌉₊ : ℝ≥0), (Nat.le_ceil a).trans
      (le_mul_of_one_le_left zero_le one_le_two), _, rfl⟩
  rcases hp with rfl | rfl
  · refine ⟨downRay 0, isometry_downRay 0, tendsto_downRay 0, hfreq.mono ?_⟩
    rintro _ ⟨n, rfl⟩
    refine ⟨_, Subgroup.zpow_mem_zpowers _ (-(n : ℤ)), le_of_eq ?_⟩
    rw [dilation_zpow_apply, dist_eq_zero]
    refine UpperHalfSpace.ext rfl ?_
    simp [downRay]
  · refine ⟨upRay, isometry_upRay, tendsto_upRay, hfreq.mono ?_⟩
    rintro _ ⟨n, rfl⟩
    refine ⟨_, Subgroup.zpow_mem_zpowers _ (n : ℤ), le_of_eq ?_⟩
    rw [dilation_zpow_apply, dist_eq_zero]
    refine UpperHalfSpace.ext rfl ?_
    simp [upRay]

/-- The conical limit points of the dilation are its two fixed points; `1` is none of them. -/
theorem isConicalLimitPoint_dilationGroup_iff (p : OnePoint ℂ) :
    IsConicalLimitPoint dilationGroup p ↔ p = ((0 : ℂ) : OnePoint ℂ) ∨ p = ∞ := by
  have h : limitSet dilationGroup = {((0 : ℂ) : OnePoint ℂ), ∞} :=
    LimitSetSanity.limitSet_dilation (by norm_num)
  constructor
  · intro hp
    simpa [h] using mem_limitSet_of_isConicalLimitPoint hp
  · intro hp
    exact ⟨0, isConicalLimitPointWith_dilationGroup (by simpa [h] using hp)⟩

/-- The group generated by the translation `z ↦ z + 1`. -/
def translationGroup : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  Subgroup.zpowers (moebius (affineMatrix 0 1))

/-- **A limit point that is not conical**: the fixed point `∞` of the parabolic element
`z ↦ z + 1`. -/
theorem not_isConicalLimitPoint_translationGroup :
    ∞ ∈ limitSet translationGroup ∧ ¬ IsConicalLimitPoint translationGroup ∞ := by
  have ht : ∀ γ ∈ translationGroup, (γ (UpperHalfSpace.mk 0 1 one_pos)).t = 1 := by
    intro γ hγ
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hγ
    rw [← map_zpow, LimitSetSanity.affineMatrix_translation_zpow]
    exact (affineMatrix_smul_t _ _ _).trans (by simp)
  refine ⟨?_, fun h => ?_⟩
  · rw [translationGroup, LimitSetSanity.limitSet_translation]
    rfl
  · obtain ⟨C, hC⟩ := (isConicalLimitPoint_iff isometry_upRay tendsto_upRay _).1 h
    obtain ⟨s, ⟨γ, hγ, hs⟩, hsC⟩ := (hC.and_eventually (eventually_gt_atTop C.toNNReal)).exists
    have h1 := (UpperHalfSpace.abs_log_t_sub_log_t_le _ _).trans hs
    rw [ht γ hγ, Real.log_one, sub_zero, upRay, UpperHalfSpace.mk_t, Real.log_exp] at h1
    exact (lt_irrefl _ (((Real.le_coe_toNNReal C).trans_lt hsC).trans_le ((le_abs_self _).trans h1)))

/-- A finite group has no conical limit point. -/
theorem not_isConicalLimitPoint_of_finite [Finite Γ] (p : OnePoint ℂ) :
    ¬ IsConicalLimitPoint Γ p := fun h => by
  simpa [LimitSetSanity.limitSet_eq_empty_of_finite] using mem_limitSet_of_isConicalLimitPoint h

end Published2.Hyperbolic.ConicalLimitPointSanity

end
