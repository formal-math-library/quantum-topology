/-
Tests for Rolfsen twists and for links that are twisted along a circle.
-/
import Canon.Knot.Torus
import Canon.Lemmas.Knot.TorusKnotSwap
import Canon.Lemmas.Links3.Knot.TwistAngle
import Canon.Published3.Knot.RolfsenTwist
import Canon.Published3.Knot.RolfsenTwist.Witnesses.Sphere
import Canon.Published3.Knot.RolfsenTwist.Witnesses.Wedge

namespace Published3.RolfsenTwist

open Complex Filter Topology TwistAngle
open scoped Real

variable {M : Type*} [TopologicalSpace M] {φ : ℂ × ℝ → M}

/-- On the upper half of the unit sphere the meridian angle is a right angle. -/
theorem meridianAngle_of_sphere {p : ℂ × ℝ} (h : ‖p.1‖ ^ 2 + p.2 ^ 2 = 1) (ht : 0 < p.2) :
    meridianAngle p = π / 2 :=
  arg_eq_pi_div_two_iff.2 ⟨sub_eq_zero.2 h, mul_pos two_pos ht⟩

/-- The order of a Rolfsen twist is determined by the twist. -/
theorem order_unique {n m : ℤ} {T : M ≃ M} (hn : IsRolfsenTwist φ n T)
    (hm : IsRolfsenTwist φ m T) : n = m := by
  obtain ⟨hφ, -, -, -, b, -, hb, -, h1⟩ := hn
  obtain ⟨-, -, -, -, c, -, hc, -, h2⟩ := hm
  have hmaps : ∀ s, loop s ∈ {q : ℝ × ℝ | 0 ≤ q.1 ∧ q ≠ (1, 0)} := fun s =>
    ⟨(loop_fst_pos s).le, loop_ne s⟩
  have hB : Continuous fun s => c (loop s) - b (loop s) + (n - m) * (π / 2) :=
    ((hc.comp_continuous continuous_loop hmaps).sub
      (hb.comp_continuous continuous_loop hmaps)).add continuous_const
  have h := eq_zero_of_exp_eq hB (by rw [loop_two_pi]) (k := n - m) fun s => by
    have hr := loop_fst_pos s
    have hp : (((loop s).1 : ℂ), (loop s).2) ∉ modelCircle := by
      rintro ⟨h3, h4⟩
      rw [norm_real, Real.norm_eq_abs, abs_of_pos hr] at h3
      exact loop_ne s (Prod.ext h3 h4)
    have h3 := hφ.injective ((h1 _ hp).symm.trans (h2 _ hp))
    have h4 := mul_right_cancel₀ (ofReal_ne_zero.2 hr.ne') (congrArg Prod.fst h3)
    have h5 : exp (meridianAngle (((loop s).1 : ℂ), (loop s).2) * I) =
        exp ((π / 2 - s : ℝ) * I) := by
      rw [← exp_arg_loop, meridianAngle]
      dsimp only
      rw [norm_real, Real.norm_eq_abs, sq_abs]
    dsimp only at h4
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hr, Prod.mk.eta] at h4
    set θ := meridianAngle (((loop s).1 : ℂ), (loop s).2)
    have h6 : ((c (loop s) - b (loop s) + (n - m) * (π / 2) : ℝ) : ℂ) * I =
        ((c (loop s) - m * θ : ℝ) : ℂ) * I - ((b (loop s) - n * θ : ℝ) : ℂ) * I +
          (((m - n : ℤ) : ℂ) * (θ * I) + ((n - m : ℤ) : ℂ) * ((π / 2 : ℝ) * I)) := by
      push_cast
      ring
    rw [h6, exp_add, exp_sub, h4, div_self (exp_ne_zero _), one_mul, exp_add, exp_int_mul, h5,
      ← exp_int_mul, ← exp_add]
    push_cast
    ring_nf
  omega

/-- Far away from the circle a Rolfsen twist of `ℂ × ℝ` is close to a rotation about the axis. -/
theorem exists_tendsto {n : ℤ} {T : ℂ × ℝ ≃ ℂ × ℝ} (h : IsRolfsenTwist id n T) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      Tendsto (fun p => ((T p).1 - u * p.1) / ‖p.1‖) (cocompact (ℂ × ℝ)) (𝓝 0) := by
  obtain ⟨-, -, -, -, b, β, -, hβ, h1⟩ := h
  have hq : Tendsto (fun p : ℂ × ℝ => (‖p.1‖, p.2)) (cocompact (ℂ × ℝ)) (cocompact (ℝ × ℝ)) := by
    rw [← Metric.cobounded_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_norm_cobounded_atTop.congr fun p => ?_
    rw [Prod.norm_def, Prod.norm_def, norm_norm]
  have ha : Tendsto meridianAngle (cocompact (ℂ × ℝ)) (𝓝 0) := by
    have h2 := tendsto_arg.comp hq
    exact h2.congr fun p => rfl
  have hc : IsCompact modelCircle :=
    ((isCompact_sphere (0 : ℂ) 1).prod isCompact_singleton).of_isClosed_subset
      ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const)) fun p hp =>
          ⟨mem_sphere_zero_iff_norm.2 hp.1, hp.2⟩
  have h2 : Tendsto (fun p : ℂ × ℝ => b (‖p.1‖, p.2) - n * meridianAngle p) (cocompact (ℂ × ℝ))
      (𝓝 β) := by
    simpa using (hβ.comp hq).sub (ha.const_mul (n : ℝ))
  have h3 : Tendsto (fun a : ℝ => exp (a * I) - exp (β * I)) (𝓝 β) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (sub_self _)
  refine ⟨exp (β * I), norm_exp_ofReal_mul_I β, squeeze_zero_norm' ?_
    (tendsto_zero_iff_norm_tendsto_zero.1 (h3.comp h2))⟩
  filter_upwards [hc.compl_mem_cocompact] with p hp
  rw [show T p = _ from h1 p hp, Function.comp_apply, id_eq]
  dsimp only
  rw [← sub_mul, norm_div, norm_mul, norm_real, norm_norm]
  exact div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) le_rfl

/-- Turning a point about the axis changes neither its distance from the axis nor its meridian
angle. -/
theorem turn_notMem {p : ℂ × ℝ} (hp : p ∉ modelCircle) (a : ℝ) :
    (exp (a * I) * p.1, p.2) ∉ modelCircle := by
  rintro ⟨h1, h2⟩
  rw [norm_mul, norm_exp_ofReal_mul_I, one_mul] at h1
  exact hp ⟨h1, h2⟩

/-- The inverse of a Rolfsen twist of order `n` is a Rolfsen twist of order `-n`. -/
theorem symm {n : ℤ} {T : M ≃ M} (h : IsRolfsenTwist φ n T) : IsRolfsenTwist φ (-n) T.symm := by
  obtain ⟨hφ, hfix, hc, hc', b, β, hb, hβ, h1⟩ := h
  refine ⟨hφ, fun y hy => ?_, hc', hc, fun q => -b q, -β, hb.neg, hβ.neg, fun p hp => ?_⟩
  · rw [Equiv.symm_apply_eq, hfix y hy]
  · rw [Equiv.symm_apply_eq, h1 _ (turn_notMem hp _)]
    have h2 : meridianAngle (exp ((-b (‖p.1‖, p.2) - (-n : ℤ) * meridianAngle p : ℝ) * I) * p.1,
        p.2) = meridianAngle p := by
      simp only [meridianAngle, norm_mul, norm_exp_ofReal_mul_I, one_mul]
    rw [h2]
    dsimp only
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, ← mul_assoc, ← exp_add]
    congr 1
    ext1
    · dsimp only
      rw [← add_mul]
      push_cast
      ring_nf
      simp
    · rfl

/-- A Rolfsen twist fixes the circle. -/
theorem apply_circle {n : ℤ} {T : M ≃ M} (h : IsRolfsenTwist φ n T) {y : M}
    (hy : y ∈ φ '' modelCircle) : T y = y := by
  refine h.2.1 y ?_
  obtain ⟨p, hp, rfl⟩ := hy
  rintro ⟨q, hq, hqp⟩
  exact hq (h.1.injective hqp ▸ hp)

/-- A Rolfsen twist carries the complement of the circle into itself. -/
theorem mapsTo_compl {n : ℤ} {T : M ≃ M} (h : IsRolfsenTwist φ n T) :
    Set.MapsTo T (φ '' modelCircle)ᶜ (φ '' modelCircle)ᶜ := by
  intro y hy hy'
  have h1 := T.injective (apply_circle h hy')
  exact hy (h1 ▸ hy')

/-- A Rolfsen twist of order `m` after one of order `n` is a Rolfsen twist of order `n + m`. -/
theorem trans {n m : ℤ} {T U : M ≃ M} (hT : IsRolfsenTwist φ n T) (hU : IsRolfsenTwist φ m U) :
    IsRolfsenTwist φ (n + m) (T.trans U) := by
  have hT' := mapsTo_compl hT
  have hU' := mapsTo_compl (symm hU)
  obtain ⟨hφ, hfix, hc, hc', b, β, hb, hβ, h1⟩ := hT
  obtain ⟨-, hfix₂, hc₂, hc₂', c, γ, hcc, hγ, h2⟩ := hU
  refine ⟨hφ, fun y hy => ?_, hc₂.comp hc hT', hc'.comp hc₂' hU', fun q => b q + c q, β + γ,
    hb.add hcc, hβ.add hγ, fun p hp => ?_⟩
  · rw [Equiv.trans_apply, hfix y hy, hfix₂ y hy]
  · rw [Equiv.trans_apply, h1 p hp, h2 _ (turn_notMem hp _)]
    have h3 : meridianAngle (exp ((b (‖p.1‖, p.2) - n * meridianAngle p : ℝ) * I) * p.1, p.2) =
        meridianAngle p := by
      simp only [meridianAngle, norm_mul, norm_exp_ofReal_mul_I, one_mul]
    rw [h3]
    dsimp only
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, ← mul_assoc, ← exp_add, ← add_mul]
    push_cast
    ring_nf

/-- **The twist of the source.**  Let `x ↦ φ (x, 0)`, for `x` in the unit disc, be a disc in a
Hausdorff space `M`, and `(x, s) ↦ φ (x, s (1 - ‖x‖²))`, for `0 ≤ s ≤ 1`, the wedge on its upper
side.  The map that turns the layer of the wedge at `s` by an angle which rises from `0` to `n` full
turns, and fixes all other points, is a Rolfsen twist of order `n`. -/
theorem exists_isRolfsenTwist [T2Space M] (hφ : IsOpenEmbedding φ) (n : ℤ) :
    ∃ T : M ≃ M, IsRolfsenTwist φ n T ∧
      (∀ x : ℂ, ‖x‖ < 1 → ∀ s : ℝ, T (φ (x, s * (1 - ‖x‖ ^ 2))) =
        φ (exp ((2 * π * n * Real.smoothTransition s : ℝ) * I) * x, s * (1 - ‖x‖ ^ 2))) ∧
      ∀ y, (∀ x : ℂ, ‖x‖ < 1 → ∀ s ∈ Set.Ioo (0 : ℝ) 1, φ (x, s * (1 - ‖x‖ ^ 2)) ≠ y) →
        T y = y := by
  have hK : IsCompact (Metric.closedBall (0 : ℂ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hid : ∀ (n : ℤ), ∀ p ∉ Metric.closedBall (0 : ℂ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      wedgePerm n p = p := by
    refine fun n p hp => wedgePerm_eq_self n fun ⟨h1, h2, h3⟩ => hp ⟨?_, h2.le, ?_⟩
    · simpa using h1.le
    · nlinarith [sq_nonneg ‖p.1‖]
  refine ⟨extend hφ (wedgePerm n), ⟨hφ, fun y hy => ?_,
    continuousOn_extend hφ hK (continuousOn_wedgePerm n) (hid n), ?_,
    fun q => n * wedgeLift q, n * (2 * π), continuousOn_const.mul continuousOn_wedgeLift,
    tendsto_wedgeLift.const_mul _, fun p _ => ?_⟩,
    fun x hx s => ?_, fun y hy => ?_⟩
  · by_cases h : y ∈ Set.range φ
    · obtain ⟨p, rfl⟩ := h
      have hp : p ∈ modelCircle := by_contra fun hp => hy ⟨p, hp, rfl⟩
      rw [extend_apply, wedgePerm_eq_self n fun h => absurd hp.1 h.1.ne]
    · exact extend_of_notMem hφ _ h
  · rw [extend_symm, wedgePerm_symm]
    exact continuousOn_extend hφ hK (continuousOn_wedgePerm (-n)) (hid (-n))
  · rw [extend_apply, wedgePerm_apply, exp_wedgeTurn]
  · have h1 : (1 : ℝ) - ‖x‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg x]
    rw [extend_apply, wedgePerm_apply]
    dsimp only
    rw [wedgeTurn, if_pos hx, mul_div_assoc, div_self h1, mul_one]
  · by_cases h : y ∈ Set.range φ
    · obtain ⟨p, rfl⟩ := h
      refine (extend_apply hφ _ _).trans (congrArg φ (wedgePerm_eq_self n fun ⟨h1, h2, h3⟩ => ?_))
      have h4 : 0 < 1 - ‖p.1‖ ^ 2 := h2.trans h3
      refine hy p.1 h1 (p.2 / (1 - ‖p.1‖ ^ 2)) ⟨div_pos h2 h4, (div_lt_one h4).2 h3⟩ ?_
      rw [div_mul_cancel₀ _ h4.ne']
    · exact extend_of_notMem hφ _ h

theorem mk_polar (r a : ℝ) : (⟨r * Real.cos a, r * Real.sin a⟩ : ℂ) = r * exp (a * I) := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  apply Complex.ext
  · rw [re_ofReal_mul, add_re, re_ofReal_mul, I_re, mul_zero, add_zero, ofReal_re]
  · rw [im_ofReal_mul, add_im, im_ofReal_mul, I_im, mul_one, ofReal_im, zero_add]

/-- The twist of order `n` along the unknot `z₂ = 0`, which links the torus knot `T(p, q)` exactly
`p` times, makes this knot the torus knot `T(p, q + n p)`.  For example the unknot `T(2, 1)` becomes
the right-handed trefoil `T(2, 3)`. -/
theorem isTwistedAlong_torusKnot (p q n : ℤ) (h : Int.gcd p q = 1)
    (h' : Int.gcd p (q + n * p) = 1) :
    IsTwistedAlong (fun x => Knot.stereoInv !₂[x.1.re, x.1.im, x.2]) n (Knot.torusKnot p q h)
      (Knot.torusKnot p (q + n * p) h') := by
  have h2 : (0 : ℝ) < 1 / √2 := by positivity
  have hs : ∀ t, sndCoord (Knot.torusKnot p q h 0 t) = (1 / √2 : ℝ) * exp ((p * t : ℝ) * I) :=
    fun t => by
      rw [Knot.coe_torusKnot]
      exact mk_polar _ _
  refine ⟨?_, sphereTwist n, isRolfsenTwist_sphereTwist n, fun i t => ?_⟩
  · rw [Set.disjoint_left]
    rintro y hy ⟨x, hx, rfl⟩
    obtain ⟨i, t, ht⟩ := Set.mem_iUnion.1 hy
    rw [Subsingleton.elim i 0] at ht
    have h3 : sndCoord (sphereChart x) = _ := ht ▸ hs t
    rw [sndCoord_of_mem hx] at h3
    exact mul_ne_zero (ofReal_ne_zero.2 h2.ne') (exp_ne_zero _) h3.symm
  · rw [Subsingleton.elim i 0]
    apply Subtype.ext
    change _ = mulFst (exp (arg (sndCoord (Knot.torusKnot p q h 0 t)) * I) ^ n)
      (Knot.torusKnot p q h 0 t)
    have h3 := norm_mul_exp_arg_mul_I (exp ((p * t : ℝ) * I))
    rw [norm_exp_ofReal_mul_I, ofReal_one, one_mul] at h3
    rw [hs, arg_real_mul _ h2, h3, Knot.coe_torusKnot, Knot.coe_torusKnot]
    have h4 : exp ((p * t : ℝ) * I) ^ n *
        ⟨1 / √2 * Real.cos (q * t), 1 / √2 * Real.sin (q * t)⟩ =
          ⟨1 / √2 * Real.cos ((q + n * p : ℤ) * t), 1 / √2 * Real.sin ((q + n * p : ℤ) * t)⟩ := by
      rw [mk_polar, mk_polar, mul_left_comm, ← exp_int_mul, ← exp_add]
      push_cast
      ring_nf
    change _ = !₂[(exp ((p * t : ℝ) * I) ^ n *
        ⟨1 / √2 * Real.cos (q * t), 1 / √2 * Real.sin (q * t)⟩).re, (exp ((p * t : ℝ) * I) ^ n *
        ⟨1 / √2 * Real.cos (q * t), 1 / √2 * Real.sin (q * t)⟩).im, _, _]
    rw [h4]
    rfl

end Published3.RolfsenTwist
