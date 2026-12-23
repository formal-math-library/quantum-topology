import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.CrossingTurn.Links

/-!
# The turned crossing is `A⁶` times the other crossing

Beside the vertical framing of the raised crossing, the horizontal field along the axis of the box,
continued by the normal of the projection, is a second normal field. The turned framing makes one
turn towards it at each strand, so the turn multiplies the class by `A⁶`.

## Main results

* `Canon.Skein.TwicePuncturedDisc.CrossingTurn.mk_turnedLink`
-/

noncomputable section

open Real Set Module
open scoped ContDiff Manifold

namespace Canon.Skein.TwicePuncturedDisc.CrossingTurn

open Closure
open LineKink (oneTurn oneTurn_of_le oneTurn_of_ge windowCoord signum_neg)

variable {across : Bool} {k : ℝ}

/-- The side of the second field at the crossing. -/
def side (across : Bool) (S C : ℝ) : ℝ := if across then 1 else -C / √(C ^ 2 + farStep S)

variable (across k) in
/-- The second field along the figure eight. -/
def normalVector (t : ℝ) : ℝ × ℝ :=
  ((1 - farStep (sn t)) * k * side across (sn t) (cn t)) • axisVector across +
    farStep (sn t) • (4 * π * (cn t ^ 2 - sn t ^ 2), -(6 * π * cn t))

/-- The angle of the turned framing. -/
def angle (t : ℝ) : ℝ := turnAngle 0 (1 / 1000) t + turnAngle (1 / 2) (1 / 1000) t

lemma isAngle_angle : IsAngle angle 2 := by
  have h1 := isAngle_turnAngle (t₀ := 0) (δ := 1 / 1000) (by norm_num) (by norm_num)
  have h2 := isAngle_turnAngle (t₀ := 1 / 2) (δ := 1 / 1000) (by norm_num) (by norm_num)
  refine ⟨h1.1.add h2.1, fun t => ?_⟩
  simp only [angle, h1.2 t, h2.2 t]
  push_cast
  ring

lemma oneTurn_neg (x : ℝ) : oneTurn (-x) = 2 * π - oneTurn x := by
  simp only [oneTurn, mul_neg, signum_neg]
  ring

/-- The nearer of the two strands, and the offset from it. -/
lemma exists_near (t : ℝ) : ∃ (n : ℤ) (u ε : ℝ), |u| ≤ 1 / 4 ∧ t = u + n / 2 ∧ (ε = 1 ∨ ε = -1) ∧
    sn t = ε * sn u ∧ cn t = ε * cn u ∧
    ∃ m : ℤ, angle t = oneTurn (u * 1000) + m * (2 * π) := by
  have hnear : ∀ {u : ℝ}, |u| ≤ 1 / 4 → ∀ (m : ℤ) (t₀ : ℝ),
      turnAngle t₀ (1 / 1000) (t₀ + u + m) = oneTurn (u * 1000) + m * (2 * π) := fun {u} hu m t₀ =>
          by
    rw [turnAngle_eq (k := m) (by norm_num) (by norm_num)
      (by rw [show t₀ + u + m - t₀ - m = u by ring]; linarith)]
    congr 2
    ring
  have hfar : ∀ {u : ℝ}, |u| ≤ 1 / 4 → ∀ (m : ℤ) (t₀ : ℝ),
      ∃ j : ℤ, turnAngle t₀ (1 / 1000) (t₀ + 1 / 2 + u + m) = j * (2 * π) := fun {u} hu m t₀ => by
    refine exists_turnAngle_eq ?_
    rw [windowCoord, abs_div, le_div_iff₀
        (by norm_num), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000)]
    obtain ⟨u1, u2⟩ := abs_le.1 hu
    set j := round (t₀ + 1 / 2 + u + m - t₀) with hj
    rcases le_or_gt j m with h | h
    · have : (j : ℝ) ≤ m := by exact_mod_cast h
      refine le_trans ?_ (le_abs_self _)
      linarith
    · have : (m : ℝ) + 1 ≤ j := by exact_mod_cast h
      refine le_trans ?_ (neg_le_abs _)
      linarith
  set n := round (2 * t) with hn
  have hu : |t - n / 2| ≤ 1 / 4 := by
    have := abs_sub_round (2 * t)
    rw [← hn] at this
    rw [show t - n / 2 = (2 * t - n) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' n
  · refine ⟨n, t - n / 2, 1, hu, by ring, .inl rfl, ?_⟩
    have et : t = (t - n / 2) + m := by rw [hm]; push_cast; ring
    obtain ⟨j, hj⟩ := hfar hu (m - 1) (1 / 2)
    have e1 := hnear hu m 0
    rw [zero_add, ← et] at e1
    rw [show (1 : ℝ) / 2 + 1 / 2 + (t - n / 2) + ((m - 1 : ℤ) : ℝ) = t by
      push_cast; linarith] at hj
    refine ⟨?_, ?_, m + j, ?_⟩
    · nth_rw 1 [et]
      rw [sn, sn, one_mul, mul_add, mul_comm _ (m : ℝ), sin_add_int_mul_two_pi]
    · nth_rw 1 [et]
      rw [cn, cn, one_mul, mul_add, mul_comm _ (m : ℝ), cos_add_int_mul_two_pi]
    · rw [angle, e1, hj]; push_cast; ring
  · refine ⟨n, t - n / 2, -1, hu, by ring, .inr rfl, ?_⟩
    have et : t = (t - n / 2) + 1 / 2 + m := by rw [hm]; push_cast; ring
    obtain ⟨j, hj⟩ := hfar hu m 0
    have e1 := hnear hu m (1 / 2)
    rw [show (1 : ℝ) / 2 + (t - n / 2) + m = t by linarith] at e1
    rw [show (0 : ℝ) + 1 / 2 + (t - n / 2) + m = t by linarith] at hj
    refine ⟨?_, ?_, m + j, ?_⟩
    · nth_rw 1 [et]
      rw [sn, sn, mul_add, mul_comm _ (m : ℝ), sin_add_int_mul_two_pi, mul_add,
        show 2 * π * (1 / 2) = π by ring, sin_add_pi]
      ring
    · nth_rw 1 [et]
      rw [cn, cn, mul_add, mul_comm _ (m : ℝ), cos_add_int_mul_two_pi, mul_add,
        show 2 * π * (1 / 2) = π by ring, cos_add_pi]
      ring
    · rw [angle, hj, e1]; push_cast; ring

/-- The angle is that of the turn, taken towards the side of the second field. -/
lemma angle_spec (t : ℝ) :
    cos (angle t) = turnCos across (sn t) (cn t) ∧
      sin (angle t) • normalVector across k t =
        (k * turnSin across (sn t) (cn t)) • axisVector across := by
  obtain ⟨n, u, ε, hu, -, hε, hS, hC, m, hm⟩ := exists_near t
  have hπ := pi_lt_d4
  have hcos : cos (angle t) = cos (oneTurn (u * 1000)) ∧
      sin (angle t) = sin (oneTurn (u * 1000)) := by
    rw [hm, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    exact ⟨rfl, rfl⟩
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hS2 : sn t ^ 2 = sn u ^ 2 := by rw [hS, mul_pow, hε2, one_mul]
  have hu' : |2 * π * u| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos two_pi_pos]; nlinarith [pi_pos]
  rcases le_or_gt (10000 * sn t ^ 2) 4 with hbox | hbox
  · obtain ⟨-, e2, e3⟩ :=
      inside_box (across := across) (k := k) (u := 1) (sn_sq_add_cn_sq t) hbox
    rw [e2, e3, hcos.1, hcos.2]
    have hsmall : |u| ≤ |sn u| / 4 := by
      have h1 := mul_abs_le_abs_sin hu'
      rw [abs_mul, abs_of_pos two_pi_pos] at h1
      rw [sn]
      field_simp at h1 ⊢
      nlinarith [pi_pos]
    have hsn : |sn u| ≤ 1 / 50 := by
      rw [← sqrt_sq_eq_abs]
      exact (sqrt_le_left (by norm_num)).2 (by linarith)
    obtain ⟨u1, u2⟩ := abs_le.1 (hsmall.trans (by linarith : |sn u| / 4 ≤ 1 / 200))
    have hcu : 0 < cn u :=
      cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
    have hfs : farStep (sn t) = 0 := farStep_eq_zero hbox
    simp only [normalVector, hfs, sub_zero, one_mul, zero_smul, add_zero, smul_smul]
    cases across
    · have hβ : turnOf false (along false (sn t) (cn t)) = oneTurn (-(ε * u) * 1000) := by
        simp only [turnOf, along, Bool.false_eq_true, if_false, hS]
        rw [show -(3 * (ε * sn u)) / 3 = sin (-(ε * (2 * π * u))) by
          rcases hε with rfl | rfl <;> simp [sn]; ring,
          arcsin_sin (by rcases hε with rfl | rfl <;> nlinarith [pi_pos])
            (by rcases hε with rfl | rfl <;> nlinarith [pi_pos])]
        congr 1
        field_simp
      have hside : side false (sn t) (cn t) = -ε := by
        simp only [side, Bool.false_eq_true, if_false, hfs, add_zero, sqrt_sq_eq_abs, hC]
        rcases hε with rfl | rfl <;> simp [abs_of_pos hcu, hcu.ne']
      rw [hβ, hside]
      rcases hε with rfl | rfl
      · rw [one_mul, neg_mul, oneTurn_neg, cos_two_pi_sub, sin_two_pi_sub]
        exact ⟨rfl, by congr 1; ring⟩
      · simp only [neg_mul, one_mul, neg_neg]
        exact ⟨trivial, by congr 1; ring⟩
    · have hβ : turnOf true (along true (sn t) (cn t)) = oneTurn (u * 1000) := by
        simp only [turnOf, along, if_true, hS, hC]
        rw [show 2 * (ε * sn u) * (ε * cn u) = sin (4 * π * u) by
          rw [show 4 * π * u = 2 * (2 * π * u) by ring, sin_two_mul, sn, cn]
          linear_combination 2 * sin (2 * π * u) * cos (2 * π * u) * hε2,
          arcsin_sin (by nlinarith [pi_pos]) (by nlinarith [pi_pos])]
        congr 1
        field_simp
      simp only [side, if_true, mul_one, hβ]
      exact ⟨trivial, by congr 1; ring⟩
  · obtain ⟨-, -, -, e4, e5⟩ := outside_box (across := across) (k := k) (u := 1) (C := cn t) hbox.le
    have hbig : 1 / 2 ≤ |u * 1000| := by
      have h1 : |sn u| ≤ |2 * π * u| := abs_sin_le_abs
      have h2 : 1 / 50 ≤ |sn u| := by
        rw [← sqrt_sq_eq_abs]
        exact le_sqrt_of_sq_le (by linarith)
      rw [abs_mul, abs_of_pos two_pi_pos] at h1
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
      nlinarith [abs_nonneg u]
    have hw : oneTurn (u * 1000) = 0 ∨ oneTurn (u * 1000) = 2 * π := by
      rcases le_abs'.1 hbig with h | h
      · exact .inl (oneTurn_of_le h)
      · exact .inr (oneTurn_of_ge h)
    rw [e4, e5, hcos.1, hcos.2]
    rcases hw with h | h <;> simp [h]

lemma contDiff_normalVector : ContDiff ℝ ∞ (normalVector across k) := by
  have := contDiff_sn; have := contDiff_cn
  have hfar : ContDiff ℝ ∞ fun t => farStep (sn t) :=
    smoothTransition.contDiff.comp (((contDiff_sn.pow 2).sub contDiff_const).div_const _)
  have hside : ContDiff ℝ ∞ fun t => side across (sn t) (cn t) := by
    cases across <;> simp only [side, Bool.false_eq_true, if_false, if_true]
    · refine (contDiff_cn.neg).div (((contDiff_cn.pow 2).add hfar).sqrt fun t => ?_) fun t => ?_
      all_goals
        have hpos : 0 < cn t ^ 2 + farStep (sn t) := by
          rcases lt_or_ge (1 / 2500) (sn t ^ 2) with h | h
          · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (farStep_pos h)
          · exact add_pos_of_pos_of_nonneg (by nlinarith [sn_sq_add_cn_sq t]) (farStep_nonneg _)
      · exact hpos.ne'
      · exact (sqrt_pos.2 hpos).ne'
    · exact contDiff_const
  have h1 : ContDiff ℝ ∞ fun t => (1 - farStep (sn t)) * k * side across (sn t) (cn t) :=
    ((contDiff_const.sub hfar).mul contDiff_const).mul hside
  exact (h1.smul contDiff_const).add (hfar.smul (by fun_prop :
    ContDiff ℝ ∞ fun t => ((4 * π * (cn t ^ 2 - sn t ^ 2), -(6 * π * cn t)) : ℝ × ℝ)))

/-- The second field lies to the right of the figure eight. -/
lemma cross_normalVector_pos (hk : 0 < k) (t : ℝ) :
    0 < (normalVector across k t).1 * (4 * π * (cn t ^ 2 - sn t ^ 2)) -
      (normalVector across k t).2 * (6 * π * cn t) := by
  have hcs := sn_sq_add_cn_sq t
  set a := 4 * π * (cn t ^ 2 - sn t ^ 2) with ha
  set b := 6 * π * cn t with hb
  have hab : 0 < a ^ 2 + b ^ 2 := by
    rcases eq_or_ne (cn t) 0 with h | h
    · refine add_pos_of_pos_of_nonneg ?_ (sq_nonneg _)
      rw [ha, h, show sn t ^ 2 = 1 by rw [h] at hcs; linarith]
      positivity
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  set f := farStep (sn t) with hf
  have hf0 := farStep_nonneg (sn t)
  have hf1 : f ≤ 1 := smoothTransition.le_one _
  have key : (normalVector across k t).1 * a - (normalVector across k t).2 * b =
      (1 - f) * k * (side across (sn t) (cn t) * alongSpeed across t) + f * (a ^ 2 + b ^ 2) := by
    cases across <;>
      simp [normalVector, axisVector, alongSpeed, ← ha, ← hb, ← hf] <;> ring
  rw [key]
  rcases hf1.eq_or_lt with h | h
  · rw [h]; simpa using hab
  · refine add_pos_of_pos_of_nonneg (mul_pos (by nlinarith) ?_) (mul_nonneg hf0 hab.le)
    have hS : sn t ^ 2 < 1 / 4 := by
      by_contra hn
      rw [hf, farStep, smoothTransition.one_of_one_le
        (by rw [le_div_iff₀ (by norm_num)]; linarith)] at h
      exact lt_irrefl _ h
    cases across <;> simp only [side, alongSpeed, Bool.false_eq_true, if_false, if_true]
    · have hC : cn t ≠ 0 := fun h0 => by rw [h0] at hcs; linarith
      have := pi_pos
      rw [show -cn t / √(cn t ^ 2 + f) * -(6 * π * cn t) =
        6 * π * cn t ^ 2 / √(cn t ^ 2 + f) by ring]
      have : 0 < cn t ^ 2 := by positivity
      positivity
    · rw [one_mul]
      exact mul_pos (by positivity) (by linarith)

/-- The standard axes of space are a positive frame. -/
lemma isPositiveFrame_axes (hE : finrank ℝ ((ℝ × ℝ) × ℝ) = 3) :
    IsPositiveFrame spaceOrientation
      (Skein.triple hE ((1, 0), 0) ((0, 1), 0) ((0, 0), 1)) := by
  have e : finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hp := (isPositiveFrame_prodOrientation_iff Torus.planeOrientation realOrientation
    (fun i => ![((1, 0) : ℝ × ℝ), (0, 1)] (Fin.cast e i)) fun _ => (1 : ℝ)).2 (Or.inl
      ⟨Torus.Window.isPositiveFrame_plane _ _ (by norm_num) e, by
        rw [realOrientation, Basis.isPositiveFrame_orientation, Basis.det_reindex]
        simp [Basis.det_apply, Basis.toMatrix_apply]⟩)
  refine Eq.mp (congrArg (IsPositiveFrame _) ?_) hp
  funext i
  obtain ⟨s, rfl⟩ := (prodFrameEquiv (ℝ × ℝ) ℝ).surjective i
  rw [prodFrame, Function.comp_apply, Equiv.symm_apply_apply]
  rcases s with j | j
  · obtain ⟨l, rfl⟩ : ∃ l, Fin.cast e.symm l = j := ⟨Fin.cast e j, rfl⟩
    have hidx : (Fin.cast hE (prodFrameEquiv (ℝ × ℝ) ℝ (Sum.inl (Fin.cast e.symm l)))) =
        Fin.castSucc l := Fin.ext rfl
    rw [Skein.triple, hidx]
    fin_cases l <;> rfl
  · have hidx : (Fin.cast hE (prodFrameEquiv (ℝ × ℝ) ℝ (Sum.inr j))) = 2 := Fin.ext (by
      have hj : j.val = 0 := by have := j.isLt; simp at this; omega
      simp [prodFrameEquiv, hj])
    rw [Skein.triple, hidx]
    rfl

/-- Three vectors with positive triple product are a positive frame. -/
lemma isPositiveFrame_of_triple_pos (hE : finrank ℝ ((ℝ × ℝ) × ℝ) = 3) {a b c : (ℝ × ℝ) × ℝ}
    (h : 0 < TwicePuncturedDisc.triple a b c) :
    IsPositiveFrame spaceOrientation (Skein.triple hE a b c) := by
  let L : (ℝ × ℝ) × ℝ →ₗ[ℝ] (ℝ × ℝ) × ℝ :=
    ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)).smulRight a +
      ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)).smulRight b +
        (LinearMap.snd ℝ (ℝ × ℝ) ℝ).smulRight c
  have h0 : L ((1, 0), 0) = a := by simp [L]
  have h1 : L ((0, 1), 0) = b := by simp [L]
  have h2 : L ((0, 0), 1) = c := by simp [L]
  obtain ⟨hc, hiff⟩ := (preservesOrientation_self_iff_det_pos (o := spaceOrientation) L).2
    (by rw [det_eq_triple, h0, h1, h2]; exact h)
  refine Eq.mp (congrArg (IsPositiveFrame _) (funext fun i => ?_))
    ((hiff _).1 (isPositiveFrame_axes hE))
  obtain ⟨j, rfl⟩ : ∃ j : Fin 3, Fin.cast hE.symm j = i := ⟨Fin.cast hE i, by simp⟩
  fin_cases j <;> simp [frameMap, Skein.triple, h0, h1, h2]

/-- The raised crossing with vertical framing, in space coordinates. -/
lemma isDiscSpaceLink_raised (hk : k ∈ Icc (1 / 4 : ℝ) 1) :
    IsDiscSpaceLink (fun _ : Fin 1 => stagePoint across k 1) fun _ _ => ((0, 1) : (ℝ × ℝ) × ℝ) := by
  have h := isDiscSpaceLink_stage across hk 1
  refine ⟨h.smooth, fun _ => contDiff_const, h.mem, h.periodic, fun _ _ => rfl, h.injective,
    fun i t => independent_of_cross ?_ (.inr ⟨rfl, one_ne_zero⟩)⟩
  rw [deriv_raised hk t]
  exact deriv_eight_ne_zero t
where
  deriv_raised (hk : k ∈ Icc (1 / 4 : ℝ) 1) (t : ℝ) : (deriv (stagePoint across k 1) t).1 =
      (6 * π * cn t, 4 * π * (cn t ^ 2 - sn t ^ 2)) := by
    have hd := (((isDiscSpaceLink_stage across hk 1).smooth 0).differentiable
        (by simp) t).hasDerivAt
    have h1 : HasDerivAt (fun x => (stagePoint across k 1 x).1)
        (deriv (stagePoint across k 1) t).1 t :=
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt t hd
    rw [show (fun x => (stagePoint across k 1 x).1) = eightPoint from funext fun x => by
      simp [stagePoint, (stage_one across k _ _).1]] at h1
    exact h1.unique (hasDerivAt_eight t)

variable (across) in
/-- **A full turn at the crossing.** The turned crossing is `A⁶` times the raised one. -/
theorem mk_turnedLink (hk : k ∈ Icc (1 / 4 : ℝ) 1) {R : Type*} [CommRing R] (A : Rˣ) :
    SkeinModule.mk (thickeningOrientation orientation) R A (stageLink across hk 0) =
      (A : R) ^ 6 • SkeinModule.mk (thickeningOrientation orientation) R A
        (flatEight (abs_crossingSign across)) := by
  have hk0 : 0 < k := by linarith [hk.1]
  set hV := isDiscSpaceLink_raised (across := across) hk
  set L := hV.link with hL
  let i : Fin L.numComponents := (0 : Fin 1)
  let U : ℝ → TangentBundle discModel (twicePuncturedDisc × openUnitInterval) := fun t =>
    spaceFramed (stagePoint across k 1 t) (normalVector across k t, 0)
  have hmem := stagePoint_mem (across := across) hk 1
  have hid : ∀ (t : ℝ) (v : (ℝ × ℝ) × ℝ),
      (modelVec (I := discModel) (spaceFramed (stagePoint across k 1 t) v).2 : (ℝ × ℝ) × ℝ) = v :=
    fun t v => DFunLike.congr_fun (differential_spaceToDisc (hmem t)) v
  have hvel : ∀ t, (modelVec (I := discModel)
      (curveVelocity discModel (fun s => (L.band i s).proj) t) : (ℝ × ℝ) × ℝ) =
        deriv (stagePoint across k 1) t := fun t => by
    show mfderiv 𝓘(ℝ) discModel (spaceToDisc ∘ stagePoint across k 1) t (1 : ℝ) = _
    rw [mfderiv_comp t (mdifferentiableAt_spaceToDisc (hmem t))
      ((hV.smooth 0).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    refine (DFunLike.congr_fun (differential_spaceToDisc (hmem t)) _).trans ?_
    exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := stagePoint across k 1) (x := t)
  have htriple : ∀ t, 0 < TwicePuncturedDisc.triple (deriv (stagePoint across k 1) t) (0, 1)
      (normalVector across k t, 0) := fun t => by
    have e := isDiscSpaceLink_raised.deriv_raised (across := across) hk t
    have hp := cross_normalVector_pos (across := across) hk0 t
    simp only [TwicePuncturedDisc.triple, e, Prod.fst_zero, Prod.snd_zero]
    linarith
  have hu : IsNormalField L i U := by
    refine ⟨contMDiff_spaceFramed (hV.smooth 0) (contDiff_normalVector.prodMk contDiff_const) hmem,
      fun t => ?_, fun t => rfl, fun t => ?_⟩
    · show spaceFramed _ _ = spaceFramed _ _
      rw [hV.periodic 0 t]
      simp [normalVector, sn_add_one, cn_add_one]
    · show LinearIndependent ℝ (M := (ℝ × ℝ) × ℝ) ![modelVec (I := discModel)
          (curveVelocity discModel (fun s => (L.band i s).proj) t),
        modelVec (I := discModel) (spaceFramed (stagePoint across k 1 t) (0, 1)).2,
        modelVec (I := discModel)
          (spaceFramed (stagePoint across k 1 t) (normalVector across k t, 0)).2]
      rw [hvel t, hid t, hid t]
      have hp := isPositiveFrame_of_triple_pos (by simp) (htriple t)
      obtain ⟨f, -, -, hf⟩ := hp
      exact (linearIndependent_triple_iff _).1
        (Classical.byContradiction fun hdep => hf.ne' (f.map_linearDependent _ hdep))
  have h₀ : IsAngle (fun _ => (0 : ℝ)) 0 := ⟨contDiff_const, fun t => by simp⟩
  have h₁ : IsAngle (fun t => turnAngle 0 (1 / 1000) t) (0 + 1) := by
    simpa using isAngle_turnAngle (t₀ := 0) (δ := 1 / 1000) (by norm_num) (by norm_num)
  have h₂ : IsAngle angle (0 + 1 + 1) := by simpa using isAngle_angle
  have hpos : IsPositiveFrame ((thickeningOrientation orientation).orient (L.band i 0).proj)
      (Skein.triple (show finrank ℝ ((ℝ × ℝ) × ℝ) = 3 by simp)
        (curveVelocity discModel (fun s => (L.band i s).proj) 0 : (ℝ × ℝ) × ℝ)
        ((L.band i 0).2 : (ℝ × ℝ) × ℝ) ((U 0).2 : (ℝ × ℝ) × ℝ)) := by
    rw [discOrientation_orient]
    show IsPositiveFrame spaceOrientation (Skein.triple _
      (modelVec (I := discModel) (curveVelocity discModel (fun s => (L.band i s).proj) 0))
      (modelVec (I := discModel) (spaceFramed (stagePoint across k 1 0) (0, 1)).2)
      (modelVec (I := discModel) (spaceFramed (stagePoint across k 1 0)
        (normalVector across k 0, 0)).2))
    rw [hvel, hid, hid]
    exact isPositiveFrame_of_triple_pos _ (htriple 0)
  have step := fun {θ θ' : ℝ → ℝ} {n : ℤ} (hθ : IsAngle θ n) (hθ' : IsAngle θ' (n + 1)) =>
    mk_rotatedLink_add_one (thickeningOrientation orientation) R (A := A) (by simp) hu
      (BoundarylessManifold.isInteriorPoint' (I := discModel) _) hpos hθ hθ'
  have key := step h₁ h₂
  rw [step h₀ h₁, smul_smul, show -(A : R) ^ 3 * -(A : R) ^ 3 = (A : R) ^ 6 by ring] at key
  rw [SkeinModule.mk_eq_mk_of_isIsotopic (isIsotopic_stageLink hk)]
  have hrot : ∀ (θ : ℝ → ℝ) (t : ℝ), rotatedPoint (L.band i t) (U t) (θ t) =
      spaceFramed (stagePoint across k 1 t) (sin (θ t) • normalVector across k t, cos (θ t)) :=
    fun θ t => by
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      show cos (θ t) • differential spaceModel discModel spaceToDisc (stagePoint across k 1 t)
          (0, 1) + sin (θ t) • differential spaceModel discModel spaceToDisc
            (stagePoint across k 1 t) (normalVector across k t, 0) =
        differential spaceModel discModel spaceToDisc (stagePoint across k 1 t) _
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      simp
  have e₂ : SkeinModule.mk (thickeningOrientation orientation) R A (stageLink across hk 1) =
      SkeinModule.mk (thickeningOrientation orientation) R A (rotatedLink hu h₂) := by
    refine SkeinModule.mk_eq_mk_of_isIsotopic
      (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun j => funext fun t => ?_)
    obtain rfl : j = i := Subsingleton.elim (α := Fin 1) _ _
    show Function.update L.band i (fun t => rotatedPoint (L.band i t) (U t) (angle t)) i t =
      spaceFramed (stagePoint across k 1 t) (turnedFrame across k t)
    rw [Function.update_self, hrot]
    obtain ⟨h1, h2⟩ := angle_spec (across := across) (k := k) t
    rw [h1, h2]
    rfl
  have e₀ : SkeinModule.mk (thickeningOrientation orientation) R A (rotatedLink hu h₀) =
      SkeinModule.mk (thickeningOrientation orientation) R A
        (flatEight (abs_crossingSign across)) := by
    refine SkeinModule.mk_eq_mk_of_isIsotopic
      (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun j => funext fun t => ?_)
    obtain rfl : j = i := Subsingleton.elim (α := Fin 1) _ _
    show (flatEight _).band _ t =
      Function.update L.band i (fun t => rotatedPoint (L.band i t) (U t) 0) i t
    rw [Function.update_self, hrot (fun _ => 0), band_flatEight]
    congr 1
    · simp only [stagePoint, (stage_one across k _ _).1, (stage_one across k _ _).2, sub_self,
        zero_smul, add_zero, flatHeight]
      rw [mul_div_cancel_left₀ _ hk0.ne']
    · simp
  rw [e₂, key, e₀]

end Canon.Skein.TwicePuncturedDisc.CrossingTurn

end
