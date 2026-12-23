import Canon.Other.Proofs.Lemmas.Skein.Transverse
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Circles
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.TwistLoops

/-!
# Circles of the upper sheet about consecutive holes

The circle in the middle of the annulus of a twist about consecutive holes lifts to a simple
closed curve of the upper sheet. It represents the product of the loops about these holes, and it
crosses the curve across each of them, on either side, transversely in one point.

## Main definitions

* `Canon.StandardSurface.rangeCurve`: the curve.

## Main results

* `Canon.StandardSurface.loopRepresents_rangeCurve`
* `Canon.StandardSurface.exists_rangeCurve_eq_arcCurve`,
  `Canon.StandardSurface.isTransverse_rangeCurve_arcCurve`
-/

noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff
open Canon.CharacterVariety.HandlebodyDensity

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g i j k : ℕ}

/-- The radius of the middle circle of an annulus. -/
def middleRadius (i j : ℕ) : ℝ := (innerRadius i j + outerRadius i j) / 2

/-- The horizontal coordinates of a point of the middle circle of an annulus. -/
def rangePlane (i j : ℕ) (t : ℝ) : ℝ × ℝ :=
  (centreBetween i j - middleRadius i j * Real.cos (2 * Real.pi * t),
    -(middleRadius i j * Real.sin (2 * Real.pi * t)))

variable (g) in
/-- The point of space of the upper sheet over the middle circle. -/
def rangePoint (i j : ℕ) (t : ℝ) : Space :=
  !₂[(rangePlane i j t).1, (rangePlane i j t).2,
    √(profile g !₂[(rangePlane i j t).1, (rangePlane i j t).2, 0])]

/-- The middle circle lies over the open planar domain. -/
theorem profile_rangePlane_pos (h : i < j) (hj : j ≤ g) (t : ℝ) :
    0 < profile g !₂[(rangePlane i j t).1, (rangePlane i j t).2, 0] := by
  obtain ⟨h0, h1⟩ := radius_lt h
  have hd : sqDist i j (rangePlane i j t) = middleRadius i j ^ 2 := by
    simp only [sqDist, rangePlane]
    linear_combination middleRadius i j ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  refine profile_pos_of_annulus h hj ?_ ?_ <;> rw [hd]
  · exact pow_le_pow_left₀ h0.le (by unfold middleRadius; linarith) 2
  · exact pow_le_pow_left₀ (by unfold middleRadius; linarith) (by unfold middleRadius; linarith) 2

/-- The middle circle is smooth. -/
theorem contDiff_rangePoint (h : i < j) (hj : j ≤ g) : ContDiff ℝ ∞ (rangePoint g i j) := by
  have h1 : ContDiff ℝ ∞ fun t => (rangePlane i j t).1 :=
    contDiff_const.sub (contDiff_const.mul (Real.contDiff_cos.comp (by fun_prop)))
  have h2 : ContDiff ℝ ∞ fun t => (rangePlane i j t).2 :=
    (contDiff_const.mul (Real.contDiff_sin.comp (by fun_prop))).neg
  have hq : ContDiff ℝ ∞ fun t => (!₂[(rangePlane i j t).1, (rangePlane i j t).2, 0] : Space) :=
    contDiff_piLp' 2 fun l => by
      fin_cases l
      · simpa using h1
      · simpa using h2
      · simpa using contDiff_const
  refine contDiff_piLp' 2 fun l => ?_
  fin_cases l
  · simpa [rangePoint] using h1
  · simpa [rangePoint] using h2
  · simpa [rangePoint] using
      ((contDiff_profile g).comp hq).sqrt fun t => (profile_rangePlane_pos h hj t).ne'

/-- The derivative of the abscissa along the middle circle. -/
theorem hasDerivAt_rangePlane_fst (t : ℝ) :
    HasDerivAt (fun u => (rangePlane i j u).1)
      (2 * Real.pi * middleRadius i j * Real.sin (2 * Real.pi * t)) t := by
  have hl : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  exact (((hl.cos).const_mul (middleRadius i j)).const_sub _).congr_deriv (by ring)

/-- There is a simple closed curve over the middle circle. -/
theorem exists_rangeCurve (h : i < j) (hj : j ≤ g) :
    ∃ γ : SimpleClosedCurve (𝓡 2) (Surface g), ∀ t, incl (γ t) = rangePoint g i j t := by
  have hM : 0 < middleRadius i j := by
    obtain ⟨h0, h1⟩ := radius_lt h; unfold middleRadius; linarith
  refine exists_simpleClosedCurve_of_incl (contDiff_rangePoint h hj) (fun t => ?_) (fun t => ?_)
    (fun s t e => ?_) fun t ht => ?_
  · rw [rounded, profile_congr (q' := !₂[(rangePlane i j t).1, (rangePlane i j t).2, 0])
      (by simp [rangePoint]) (by simp [rangePoint])]
    simp [rangePoint, Real.sq_sqrt (profile_rangePlane_pos h hj t).le]
  · simp [rangePoint, rangePlane, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have hc := congrArg (· 0) e
    have hs := congrArg (· 1) e
    simp [rangePoint, rangePlane, hM.ne'] at hc hs
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    exact ⟨-m, by push_cast; nlinarith [Real.pi_pos]⟩
  · have hl : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have hd := ((contDiff_rangePoint h hj).differentiable (by simp) t).hasDerivAt
    rw [ht] at hd
    have hp : ∀ l : Fin 3, HasDerivAt (fun u => rangePoint g i j u l) 0 t := fun l =>
      (EuclideanSpace.proj l : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd |>.congr_deriv
        (by simp)
    have e0 := ((hp 0).congr_of_eventuallyEq (f₁ := fun u => (rangePlane i j u).1)
      (.of_forall fun u => by simp [rangePoint])).unique (hasDerivAt_rangePlane_fst t)
    have e1 := ((hp 1).congr_of_eventuallyEq (f₁ := fun u => (rangePlane i j u).2)
      (.of_forall fun u => by simp [rangePoint])).unique
        ((hl.sin.const_mul (middleRadius i j)).neg)
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    simp [hM.ne', Real.pi_ne_zero] at e0 e1
    rw [e0, e1] at this
    norm_num at this

variable (g) in
/-- The closed curve of the upper sheet round the holes from the `i`-th to before the `j`-th. -/
def rangeCurve (h : i < j) (hj : j ≤ g) : SimpleClosedCurve (𝓡 2) (Surface g) :=
  (exists_rangeCurve h hj).choose

/-- The coordinates of the points of the curve. -/
theorem incl_rangeCurve (h : i < j) (hj : j ≤ g) (t : ℝ) :
    incl (rangeCurve g h hj t) = rangePoint g i j t :=
  (exists_rangeCurve h hj).choose_spec t

/-- The halves of the curve are in the quarters of their sides of the axis. -/
theorem rangeCurve_mem_quarter (h : i < j) (hj : j ≤ g) {s : Bool} {t : ℝ}
    (ht : sign s * Real.sin (2 * Real.pi * t) ≤ 0) :
    rangeCurve g h hj t ∈ quarter g (s, true) := by
  obtain ⟨h0, h1⟩ := radius_lt h
  have hM : 0 ≤ middleRadius i j := by unfold middleRadius; linarith
  simp only [quarter, mem_ofPred_eq, incl_rangeCurve h hj, rangePoint, rangePlane, Matrix.cons_val]
  exact ⟨by nlinarith, by simp [sign, Real.sqrt_nonneg]⟩

/-- The switches where the curve crosses the axis compose to the crossings at its ends. -/
theorem switch_rangeCurve (h : i < j) (hj : j ≤ g)
    (ha : rangeCurve g h hj 0 ∈ quarter g (false, true))
    (ha' : rangeCurve g h hj 0 ∈ quarter g (true, true))
    (hb : rangeCurve g h hj (1 / 2) ∈ quarter g (false, true))
    (hb' : rangeCurve g h hj (1 / 2) ∈ quarter g (true, true)) :
    switch ha ha' = crossing g (false, true) (true, true) i ∧
      switch hb' hb = crossing g (true, true) (false, true) j := by
  set b := rangeCurve g h hj
  obtain ⟨e0, e1, e2, e3⟩ := annulus_bounds (i := i) (j := j)
  have hi : (i : ℝ) ≤ g := by exact_mod_cast h.le.trans hj
  have hj' : (j : ℝ) ≤ g := by exact_mod_cast hj
  have hp0 : b 0 = lift g true (3 * (i : ℝ) + 3 / 2, 0) := by
    rw [← lift_plane (p := b 0) (b := true) ha'.2]
    congr 1
    simp [plane, b, incl_rangeCurve h hj, rangePoint, rangePlane, middleRadius]
    linarith
  have hp2 : b (1 / 2) = lift g true (3 * (j : ℝ) + 3 / 2, 0) := by
    rw [← lift_plane (p := b (1 / 2)) (b := true) hb'.2]
    congr 1
    simp [plane, b, incl_rangeCurve h hj, rangePoint, rangePlane, middleRadius,
      show 2 * Real.pi * 2⁻¹ = Real.pi by ring]
    linarith
  have ei : switch ha ha' =
      crossing g (false, true) (true, true) i :=
    switch_eq_of_joinedIn (by
      rw [hp0]
      exact (joinedIn_segment (h.le.trans hj) (by linarith [i.cast_nonneg (α := ℝ)])
        (Or.inr (by linarith)) (by linarith) false true true).symm) _ _ _ _
  have ej : switch hb' hb =
      crossing g (true, true) (false, true) j :=
    switch_eq_of_joinedIn (by
      rw [hp2]
      exact (joinedIn_segment hj (by linarith [j.cast_nonneg (α := ℝ)])
        (Or.inr (by linarith)) (by linarith) true false true).symm) _ _ _ _
  exact ⟨ei, ej⟩

/-- The curve represents the inverse of the product of the loops about the holes it goes round. -/
theorem loopRepresents_rangeCurve (h : i < j) (hj : j ≤ g) :
    LoopRepresents (rangeCurve g h hj).toFun
      ((prefixProd (loops g).x i)⁻¹ * prefixProd (loops g).x j)⁻¹ := by
  have h0 : ∀ s, sign s * Real.sin (2 * Real.pi * 0) ≤ 0 := fun s => by simp
  have h2 : ∀ s, sign s * Real.sin (2 * Real.pi * (1 / 2)) ≤ 0 := fun s => by
    rw [sin_turn_half, mul_zero]
  have hl := loopRepresents_two_quarters (rangeCurve g h hj).contMDiff_toFun.continuous
    (rangeCurve g h hj).periodic
    (fun t ht => rangeCurve_mem_quarter h hj (s := false)
      (by simpa [sign] using sin_turn_nonneg ht))
    (fun t ht => rangeCurve_mem_quarter h hj (s := true)
      (by simpa [sign] using sin_turn_nonpos ht))
    (rangeCurve_mem_quarter h hj (h0 false)) (rangeCurve_mem_quarter h hj (h0 true))
    (rangeCurve_mem_quarter h hj (h2 false)) (rangeCurve_mem_quarter h hj (h2 true))
  obtain ⟨ei, ej⟩ := switch_rangeCurve h hj (rangeCurve_mem_quarter h hj (h0 false))
    (rangeCurve_mem_quarter h hj (h0 true)) (rangeCurve_mem_quarter h hj (h2 false))
    (rangeCurve_mem_quarter h hj (h2 true))
  rw [ei, ej] at hl
  refine hl.of_isConj (isConj_iff.2 ⟨crossing g (true, true) (false, true) j, ?_⟩)
  rw [prefixProd_upperLoop, prefixProd_upperLoop,
    show crossing g (false, true) (true, true) i = (crossing g (true, true) (false, true) i)⁻¹ from
      (switch_inv _ _).symm]
  group

/-- The abscissae of the enclosed holes are inside the middle circle. -/
theorem abs_centreBetween_sub_lt (hik : i ≤ k) (hkj : k < j) :
    |centreBetween i j - holeAbscissa k| < middleRadius i j := by
  have h1 : (i : ℝ) ≤ k := by exact_mod_cast hik
  have h2 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hkj
  obtain ⟨e0, e1, e2, e3⟩ := annulus_bounds (i := i) (j := j)
  simp only [holeAbscissa, middleRadius]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- The curve round the holes meets the curve across each of them on either side in one point. -/
theorem exists_rangeCurve_eq_arcCurve (h : i < j) (hj : j ≤ g) (s : Bool) (hik : i ≤ k)
    (hkj : k < j) :
    ∃ u₀ t₀, rangeCurve g h hj u₀ = arcCurve g s (hkj.trans_le hj) t₀ ∧
      ∀ u t, rangeCurve g h hj u = arcCurve g s (hkj.trans_le hj) t →
        (∃ m : ℤ, u = u₀ + m) ∧ ∃ m : ℤ, t = t₀ + m := by
  have hk : k < g := hkj.trans_le hj
  have habs := abs_centreBetween_sub_lt hik hkj
  have hM : 0 < middleRadius i j := lt_of_le_of_lt (abs_nonneg _) habs
  set d := (centreBetween i j - holeAbscissa k) / middleRadius i j with hd
  have hd1 : -1 < d ∧ d < 1 := abs_lt.1 (by rwa [hd, abs_div, abs_of_pos hM, div_lt_one hM])
  set u₀ := -sign s * Real.arccos d / (2 * Real.pi) with hu₀
  have hφ : 2 * Real.pi * u₀ = -(sign s * Real.arccos d) := by
    rw [hu₀]; field_simp
  have hcos : Real.cos (2 * Real.pi * u₀) = d := by
    rw [hφ, Real.cos_neg]
    cases s <;> simp [sign, Real.cos_arccos hd1.1.le hd1.2.le]
  have hsin : sign s * Real.sin (2 * Real.pi * u₀) = -√(1 - d ^ 2) := by
    rw [hφ, Real.sin_neg]
    cases s <;> simp [sign, Real.sin_arccos]
  have hpos : 0 < √(1 - d ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  set y := middleRadius i j * √(1 - d ^ 2) with hy
  have hx : (rangePlane i j u₀).1 = holeAbscissa k := by
    simp only [rangePlane, hcos, hd]; field_simp; ring
  have hy' : sign s * (rangePlane i j u₀).2 = y := by
    simp only [rangePlane]
    linear_combination (-middleRadius i j) * hsin
  have hc : arcAbscissa k 0 = holeAbscissa k := by simp [arcAbscissa]
  obtain ⟨ha, hab, hA, hB⟩ := holeEdge_lt_rim hk (abs_arcAbscissa (k := k) 0)
  rw [hc] at ha hab hA hB
  have hp := profile_pos_iff.1 (profile_rangePlane_pos h hj u₀)
  have hsy : (rangePlane i j u₀).2 ^ 2 = y ^ 2 := by rw [← hy', mul_pow, sign_sq, one_mul]
  have hlo : holeEdge k (holeAbscissa k) < y := by
    refine (Real.sqrt_lt' (by positivity)).2 ?_
    have := hp (some ⟨k, hk⟩)
    simp [factor, hx, hsy] at this
    simp [holeAbscissa] at this ⊢
    linarith
  have hhi : y < rim g (holeAbscissa k) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have := hp none
    simp [factor, hx, hsy] at this
    linarith
  have hr : 0 < arcRadius g k (holeAbscissa k) := by unfold arcRadius; linarith
  set e := (y - arcMiddle g k (holeAbscissa k)) / arcRadius g k (holeAbscissa k) with he
  have he1 : -1 ≤ e ∧ e ≤ 1 := by
    rw [he, le_div_iff₀ hr, div_le_one hr]
    simp only [arcMiddle, arcRadius]
    constructor <;> linarith
  set t₀ := Real.arccos e / (2 * Real.pi) with ht₀
  have hψ : 2 * Real.pi * t₀ = Real.arccos e := by rw [ht₀]; field_simp
  have hmeet : rangeCurve g h hj u₀ = arcCurve g s hk t₀ := by
    have hz : 0 ≤ sign true * incl (rangeCurve g h hj u₀) 2 := by
      simp [incl_rangeCurve, rangePoint, sign, Real.sqrt_nonneg]
    have hz' : 0 ≤ sign true * incl (arcBand g k s (t₀, 0)) 2 := by
      simp only [incl_arcBand hk, arcPoint, Matrix.cons_val, sign, if_true, one_mul]
      refine mul_nonneg (mul_nonneg ?_ ?_) (Real.sqrt_nonneg _)
      · rw [hc]; exact hr.le
      · rw [hψ, Real.sin_arccos]; exact Real.sqrt_nonneg _
    show rangeCurve g h hj u₀ = arcBand g k s (t₀, 0)
    rw [← lift_plane (p := rangeCurve g h hj u₀) (b := true) hz,
      ← lift_plane (p := arcBand g k s (t₀, 0)) (b := true) hz']
    have h2 : (arcPlane g k (t₀, 0)).2 = y := by
      simp only [arcPlane, hc, hψ]
      rw [Real.cos_arccos he1.1 he1.2, he]
      field_simp
      ring
    congr 1
    refine Prod.ext ?_ ?_
    · simp [plane, incl_rangeCurve, rangePoint, hx, incl_arcBand hk, arcPoint, arcPlane, hc]
    · simp [plane, incl_rangeCurve, rangePoint, incl_arcBand hk, arcPoint, h2]
      rw [← hy', ← mul_assoc, sign_mul_self, one_mul]
  refine ⟨u₀, t₀, hmeet, fun u t e' => ?_⟩
  obtain ⟨hu0, hu1⟩ := arcCurve_coord hk (s := s) (p := rangeCurve g h hj u) ⟨t, e'.symm⟩
  simp [incl_rangeCurve, rangePoint, rangePlane] at hu0 hu1
  have hcu : Real.cos (2 * Real.pi * u) = Real.cos (2 * Real.pi * u₀) := by
    rw [hcos, hd, eq_div_iff hM.ne']; linarith
  have hsu : Real.sin (2 * Real.pi * u) = Real.sin (2 * Real.pi * u₀) := by
    have h2 : (sign s * Real.sin (2 * Real.pi * u)) ^ 2 = √(1 - d ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (by nlinarith), mul_pow, sign_sq, one_mul, ← hcos, ← hcu]
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * u)]
    have h3 : sign s * Real.sin (2 * Real.pi * u) < 0 := by
      by_contra hn
      rw [not_lt] at hn
      nlinarith
    have h4 : sign s * Real.sin (2 * Real.pi * u) = -√(1 - d ^ 2) := by
      have := (sq_eq_sq_iff_eq_or_eq_neg).1 h2
      rcases this with h5 | h5 <;> linarith
    exact mul_left_cancel₀ (show sign s ≠ 0 by cases s <;> simp [sign]) (h4.trans hsin.symm)
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcu hsu)
  have hum : u = u₀ + m := mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination hm)
  refine ⟨⟨m, hum⟩, ?_⟩
  have hper : rangeCurve g h hj u = rangeCurve g h hj u₀ := by
    rw [hum]
    refine isEmbedding_incl.injective ?_
    simp [incl_rangeCurve, rangePoint, rangePlane, mul_add,
      show 2 * Real.pi * (m : ℝ) = m * (2 * Real.pi) by ring]
  exact (arcCurve g s hk).injective_mod t₀ t (hmeet.symm.trans (hper.symm.trans e'))

/-- The curve round the holes crosses the curves across the holes transversely. -/
theorem isTransverse_rangeCurve_arcCurve (h : i < j) (hj : j ≤ g) (s : Bool) (hk : k < g) :
    (rangeCurve g h hj).IsTransverse (arcCurve g s hk) := by
  rw [SimpleClosedCurve.isTransverse_iff_linearIndependent finrank_euclideanSpace_fin]
  intro u t e
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  set γ := rangeCurve g h hj
  set δ := arcCurve g s hk
  have hdγ : HasDerivAt (fun r => incl (γ r)) (deriv (fun r => incl (γ r)) u) u :=
    ((contMDiff_incl.comp γ.contMDiff_toFun).contDiff.differentiable (by simp) u).hasDerivAt
  have hdδ : HasDerivAt (fun r => incl (δ r)) (deriv (fun r => incl (δ r)) t) t :=
    ((contMDiff_incl.comp δ.contMDiff_toFun).contDiff.differentiable (by simp) t).hasDerivAt
  have hδ0 : deriv (fun r => incl (δ r)) t 0 = 0 := by
    refine ((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      hdδ).unique ((hasDerivAt_const t (holeAbscissa k)).congr_of_eventuallyEq
        (.of_forall fun r => ?_))
    simpa using (arcCurve_coord hk (p := δ r) ⟨r, rfl⟩).1
  have hγ0 : deriv (fun r => incl (γ r)) u 0 =
      2 * Real.pi * middleRadius i j * Real.sin (2 * Real.pi * u) := by
    refine ((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u
      hdγ).unique ((hasDerivAt_rangePlane_fst u).congr_of_eventuallyEq
        (.of_forall fun r => ?_))
    simp [γ, incl_rangeCurve, rangePoint]
  have hne : middleRadius i j * Real.sin (2 * Real.pi * u) ≠ 0 := by
    obtain ⟨-, h1⟩ := arcCurve_coord (s := s) hk (p := γ u) ⟨t, e.symm⟩
    intro h0
    simp [γ, incl_rangeCurve, rangePoint, rangePlane, h0] at h1
  have he := congrArg (differential (𝓡 2) (𝓡 3) incl (γ u)) hab
  rw [map_add, map_smul, map_smul, map_zero, differential_incl_velocity (fun _ => rfl) hdγ, e,
    differential_incl_velocity (fun _ => rfl) hdδ] at he
  have ha : a = 0 := by
    have h0 := congrArg (· 0) he
    obtain ⟨hM, hS⟩ := mul_ne_zero_iff.1 hne
    simpa [hδ0, hγ0, hM, hS, Real.pi_ne_zero] using h0
  rw [ha, zero_smul, zero_add] at hab
  exact ⟨ha, (smul_eq_zero.1 hab).resolve_right (δ.immersion t)⟩

end Canon.StandardSurface

end
