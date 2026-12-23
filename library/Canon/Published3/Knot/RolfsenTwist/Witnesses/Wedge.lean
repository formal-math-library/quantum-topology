/-
The wedge over the unit disc that a Rolfsen twist turns.
-/
import Canon.Lemmas.Links3.Knot.TwistAngle
import Canon.Published3.Knot.RolfsenTwist
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Turning the wedge over a disc

The upper side of the unit disc of the plane `ℂ × {0}` is thickened to the wedge of the points
`(x, t)` with `‖x‖ < 1` and `0 < t < 1 - ‖x‖²`.  Turning its layers about the axis `x = 0`, by an
angle that rises from `0` at the disc to `n` full turns at the upper side, gives a bijection of
`ℂ × ℝ` that is continuous off the unit circle.

## Main definitions

* `Published3.RolfsenTwist.wedgePerm n`: the bijection.
* `Published3.RolfsenTwist.extend hφ L`: the bijection that a chart `φ` makes of a bijection `L`.
-/

open Complex Filter Topology
open scoped Real

namespace Published3.RolfsenTwist

open TwistAngle

theorem pair_ne {p : ℂ × ℝ} (hp : p ∉ modelCircle) : (‖p.1‖, p.2) ≠ (1, 0) := fun h =>
  hp ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- Off the circle the direction of the meridian angle is continuous, and so is every turn that
enters the definition of a Rolfsen twist. -/
theorem continuousOn_turn {b : ℝ × ℝ → ℝ} (hb : ContinuousOn b {q | 0 ≤ q.1 ∧ q ≠ (1, 0)})
    (n : ℤ) : ContinuousOn (fun p : ℂ × ℝ =>
      (exp ((b (‖p.1‖, p.2) - n * meridianAngle p : ℝ) * I) * p.1, p.2)) modelCircleᶜ := by
  have hdir : ContinuousOn (fun p : ℂ × ℝ => exp (meridianAngle p * I)) modelCircleᶜ := by
    have h1 : ContinuousOn (fun p : ℂ × ℝ => (⟨‖p.1‖ ^ 2 + p.2 ^ 2 - 1, 2 * p.2⟩ : ℂ) /
        ‖(⟨‖p.1‖ ^ 2 + p.2 ^ 2 - 1, 2 * p.2⟩ : ℂ)‖) modelCircleᶜ := by
      have h2 : Continuous fun p : ℂ × ℝ => (⟨‖p.1‖ ^ 2 + p.2 ^ 2 - 1, 2 * p.2⟩ : ℂ) := by
        have h3 : (fun p : ℂ × ℝ => (⟨‖p.1‖ ^ 2 + p.2 ^ 2 - 1, 2 * p.2⟩ : ℂ)) = fun p =>
            ((‖p.1‖ ^ 2 + p.2 ^ 2 - 1 : ℝ) : ℂ) + ((2 * p.2 : ℝ) : ℂ) * I :=
          funext fun p => mk_eq_add_mul_I _ _
        rw [h3]
        fun_prop
      refine h2.continuousOn.div (continuous_ofReal.comp h2.norm).continuousOn fun p hp => ?_
      exact ofReal_ne_zero.2 (norm_ne_zero_iff.2 (mk_ne_zero (norm_nonneg _) (pair_ne hp)))
    refine h1.congr fun p hp => ?_
    have h2 := norm_mul_exp_arg_mul_I (⟨‖p.1‖ ^ 2 + p.2 ^ 2 - 1, 2 * p.2⟩ : ℂ)
    rw [eq_div_iff (ofReal_ne_zero.2 (norm_ne_zero_iff.2
      (mk_ne_zero (norm_nonneg _) (pair_ne hp)))), mul_comm]
    exact h2
  have hb' : ContinuousOn (fun p : ℂ × ℝ => b (‖p.1‖, p.2)) modelCircleᶜ :=
    hb.comp (Continuous.continuousOn (by fun_prop)) fun p hp => ⟨norm_nonneg _, pair_ne hp⟩
  have h1 : ContinuousOn (fun p : ℂ × ℝ => exp (b (‖p.1‖, p.2) * I) *
      exp (meridianAngle p * I) ^ (-n) * p.1) modelCircleᶜ := by
    refine ((continuous_exp.comp_continuousOn ((continuous_ofReal.comp_continuousOn hb').mul
      continuousOn_const)).mul (hdir.zpow₀ _ fun p _ => Or.inl (exp_ne_zero _))).mul
      continuous_fst.continuousOn
  refine (h1.congr fun p _ => ?_).prodMk continuous_snd.continuousOn
  rw [← exp_int_mul, ← exp_add]
  push_cast
  ring_nf

/-- The number of turns that the wedge along the unit disc makes at the height `t` and the distance
`r` from the axis: it rises from `0` at the disc to `1` at the upper side `t = 1 - r²`. -/
noncomputable def wedgeTurn (r t : ℝ) : ℝ :=
  if r < 1 then Real.smoothTransition (t / (1 - r ^ 2)) else 0

/-- A continuous function whose difference from the meridian angle is the angle of the wedge. -/
noncomputable def wedgeLift (q : ℝ × ℝ) : ℝ :=
  (if |q.1| < 1 ∧ 0 ≤ q.2 then 2 * π * Real.smoothTransition (q.2 / (1 - q.1 ^ 2)) else 2 * π) +
    arg ⟨q.1 ^ 2 + q.2 ^ 2 - 1, 2 * q.2⟩

theorem continuousOn_wedgeLift : ContinuousOn wedgeLift {q | 0 ≤ q.1 ∧ q ≠ (1, 0)} := by
  have hw : Continuous fun q : ℝ × ℝ => (⟨q.1 ^ 2 + q.2 ^ 2 - 1, 2 * q.2⟩ : ℂ) := by
    have h3 : (fun q : ℝ × ℝ => (⟨q.1 ^ 2 + q.2 ^ 2 - 1, 2 * q.2⟩ : ℂ)) = fun q =>
        ((q.1 ^ 2 + q.2 ^ 2 - 1 : ℝ) : ℂ) + ((2 * q.2 : ℝ) : ℂ) * I :=
      funext fun p => mk_eq_add_mul_I _ _
    rw [h3]
    fun_prop
  rintro ⟨r, t⟩ ⟨hr, hne⟩
  apply ContinuousAt.continuousWithinAt
  by_cases h : r < 1
  · -- near the disc the argument of the opposite number is continuous
    have hev : (fun q : ℝ × ℝ => 2 * π * Real.smoothTransition (q.2 / (1 - q.1 ^ 2)) + π +
        arg (-⟨q.1 ^ 2 + q.2 ^ 2 - 1, 2 * q.2⟩)) =ᶠ[𝓝 (r, t)] wedgeLift := by
      have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (r, t), q.1 < 1 :=
        continuous_fst.continuousAt.eventually_lt continuousAt_const h
      have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (r, t), -1 < q.1 :=
        continuousAt_const.eventually_lt continuous_fst.continuousAt (by dsimp only; linarith)
      filter_upwards [h1, h2] with ⟨x, s⟩ hx1 hx2
      dsimp only at hx1 hx2 ⊢
      have hx : 0 < 1 - x ^ 2 := by nlinarith
      unfold wedgeLift
      dsimp only
      rcases lt_trichotomy s 0 with hs | rfl | hs
      · rw [if_neg (fun h => absurd h.2 (not_le.2 hs)),
          Real.smoothTransition.zero_of_nonpos (div_neg_of_neg_of_pos hs hx).le,
          arg_neg_eq_arg_add_pi_of_im_neg (by dsimp only; linarith)]
        ring
      · rw [if_pos ⟨abs_lt.2 ⟨hx2, hx1⟩, le_rfl⟩]
        have h3 : arg ⟨x ^ 2 + 0 ^ 2 - 1, 2 * 0⟩ = π :=
          arg_eq_pi_iff.2 ⟨by dsimp only; linarith, by simp⟩
        have h4 : arg (-⟨x ^ 2 + 0 ^ 2 - 1, 2 * 0⟩) = 0 :=
          arg_eq_zero_iff.2 ⟨by rw [neg_re]; linarith, by simp⟩
        rw [h3, h4, add_zero]
      · rw [if_pos ⟨abs_lt.2 ⟨hx2, hx1⟩, hs.le⟩,
          arg_neg_eq_arg_sub_pi_of_im_pos (by dsimp only; linarith)]
        ring
    refine ContinuousAt.congr ?_ hev
    have hr2 : 0 < 1 - r ^ 2 := by nlinarith
    refine ((ContinuousAt.const_mul ?_ _).add continuousAt_const).add ?_
    · exact Real.smoothTransition.continuous.continuousAt.comp
        (continuousAt_snd.div (by fun_prop) hr2.ne')
    · refine ContinuousAt.comp (f := fun q : ℝ × ℝ => -(⟨q.1 ^ 2 + q.2 ^ 2 - 1, 2 * q.2⟩ : ℂ))
        (continuousAt_arg ?_) hw.neg.continuousAt
      rw [mem_slitPlane_iff, neg_re, neg_im]
      dsimp only
      rcases eq_or_ne t 0 with rfl | ht
      · left
        linarith
      · right
        simpa using ht
  · -- away from the disc the argument itself is continuous
    have hev : (fun q : ℝ × ℝ => 2 * π + arg ⟨q.1 ^ 2 + q.2 ^ 2 - 1, 2 * q.2⟩) =ᶠ[𝓝 (r, t)]
        wedgeLift := by
      have h0 : ∀ᶠ q : ℝ × ℝ in 𝓝 (r, t), 0 < q.1 :=
        continuousAt_const.eventually_lt continuous_fst.continuousAt (by dsimp only; linarith)
      have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (r, t), 1 < q.1 ∨ q.2 < 0 ∨ 1 - q.1 ^ 2 < q.2 := by
        rcases (not_lt.1 h).lt_or_eq with h1 | rfl
        · filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt h1]
            with q hq using Or.inl hq
        · have ht : t ≠ 0 := fun ht => hne (by rw [ht])
          rcases ht.lt_or_gt with ht | ht
          · filter_upwards [continuous_snd.continuousAt.eventually_lt continuousAt_const ht]
              with q hq using Or.inr (Or.inl hq)
          · have h2 : ContinuousAt (fun q : ℝ × ℝ => 1 - q.1 ^ 2) ((1 : ℝ), t) := by fun_prop
            filter_upwards [h2.eventually_lt continuous_snd.continuousAt (by simpa using ht)]
              with q hq using Or.inr (Or.inr hq)
      filter_upwards [h0, h1] with ⟨x, s⟩ hx0 hx1
      dsimp only at hx0 hx1 ⊢
      unfold wedgeLift
      dsimp only
      rw [abs_of_pos hx0]
      split_ifs with hx
      · have h2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1]
        have h3 : 1 - x ^ 2 < s :=
          (hx1.resolve_left (not_lt.2 hx.1.le)).resolve_left (not_lt.2 hx.2)
        rw [Real.smoothTransition.one_of_one_le ((one_le_div h2).2 h3.le), mul_one]
      · rfl
    refine ContinuousAt.congr ?_ hev
    refine continuousAt_const.add (ContinuousAt.comp
      (f := fun q : ℝ × ℝ => (⟨q.1 ^ 2 + q.2 ^ 2 - 1, 2 * q.2⟩ : ℂ)) (continuousAt_arg ?_)
      hw.continuousAt)
    rw [mem_slitPlane_iff]
    dsimp only
    rcases eq_or_ne t 0 with rfl | ht
    · left
      have h1 : 1 < r := lt_of_le_of_ne (not_lt.1 h) fun h1 => hne (by rw [← h1])
      nlinarith
    · right
      simpa using ht

theorem tendsto_wedgeLift : Tendsto wedgeLift (cocompact (ℝ × ℝ)) (𝓝 (2 * π)) := by
  have h := tendsto_arg.const_add (2 * π)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [(isCompact_Icc.prod isCompact_Icc :
    IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)).compl_mem_cocompact] with q hq
  unfold wedgeLift
  split_ifs with hq'
  · have h1 : 1 < q.2 := not_le.1 fun h1 => hq ⟨abs_le.1 hq'.1.le, hq'.2, h1⟩
    have h2 : 0 < 1 - q.1 ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hq'.1)
    rw [Real.smoothTransition.one_of_one_le ((one_le_div h2).2 (by nlinarith [sq_nonneg q.1])),
      mul_one]
  · rfl

/-- Turning every point about the axis, by an angle that depends only on its distance from the axis
and on its height, is a bijection. -/
noncomputable def turn (a : ℝ → ℝ → ℝ) : Equiv.Perm (ℂ × ℝ) where
  toFun p := (exp (a ‖p.1‖ p.2 * I) * p.1, p.2)
  invFun p := (exp (-a ‖p.1‖ p.2 * I) * p.1, p.2)
  left_inv p := by
    ext1
    · dsimp only
      rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, ← mul_assoc, ← exp_add, ← add_mul,
        neg_add_cancel, zero_mul, exp_zero, one_mul]
    · rfl
  right_inv p := by
    ext1
    · dsimp only
      rw [norm_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, one_mul, ← mul_assoc, ← exp_add,
        ← add_mul, ofReal_neg, add_neg_cancel, zero_mul, exp_zero, one_mul]
    · rfl

/-- The angle of the wedge is, up to full turns, `-n` times the meridian angle plus a continuous
function. -/
theorem exp_wedgeTurn (n : ℤ) {p : ℂ × ℝ} :
    exp ((2 * π * n * wedgeTurn ‖p.1‖ p.2 : ℝ) * I) =
      exp ((n * wedgeLift (‖p.1‖, p.2) - n * meridianAngle p : ℝ) * I) := by
  rw [exp_eq_exp_iff_exists_int]
  unfold wedgeTurn wedgeLift meridianAngle
  dsimp only
  rw [abs_norm]
  by_cases h : ‖p.1‖ < 1
  · rw [if_pos h]
    have hx : 0 < 1 - ‖p.1‖ ^ 2 := by nlinarith [norm_nonneg p.1]
    by_cases h' : 0 ≤ p.2
    · rw [if_pos ⟨h, h'⟩]
      refine ⟨0, ?_⟩
      push_cast
      ring
    · rw [if_neg fun h'' => h' h''.2, Real.smoothTransition.zero_of_nonpos
        (div_neg_of_neg_of_pos (not_le.1 h') hx).le]
      refine ⟨-n, ?_⟩
      push_cast
      ring
  · rw [if_neg h, if_neg fun h'' => h h''.1]
    refine ⟨-n, ?_⟩
    push_cast
    ring

variable {M : Type*} [TopologicalSpace M] {φ : ℂ × ℝ → M}

/-- The bijection of `M` that a bijection of `ℂ × ℝ` gives through a chart; it fixes the points off
the chart. -/
noncomputable def extend (hφ : IsOpenEmbedding φ) (L : Equiv.Perm (ℂ × ℝ)) : M ≃ M :=
  open Classical in L.extendDomain (Equiv.ofInjective φ hφ.injective)

theorem extend_apply (hφ : IsOpenEmbedding φ) (L : Equiv.Perm (ℂ × ℝ)) (p : ℂ × ℝ) :
    extend hφ L (φ p) = φ (L p) := by
  classical
  exact Equiv.Perm.extendDomain_apply_image L (Equiv.ofInjective φ hφ.injective) p

theorem extend_of_notMem (hφ : IsOpenEmbedding φ) (L : Equiv.Perm (ℂ × ℝ)) {y : M}
    (hy : y ∉ Set.range φ) : extend hφ L y = y := by
  classical
  exact Equiv.Perm.extendDomain_apply_not_subtype _ _ hy

theorem extend_symm (hφ : IsOpenEmbedding φ) (L : Equiv.Perm (ℂ × ℝ)) :
    (extend hφ L).symm = extend hφ L.symm := by
  classical
  exact Equiv.Perm.extendDomain_symm _ _

/-- A bijection of `ℂ × ℝ` that is continuous off the circle and moves only points of a compact set
gives, through a chart of a Hausdorff space, a bijection that is continuous off the circle. -/
theorem continuousOn_extend [T2Space M] (hφ : IsOpenEmbedding φ) {L : Equiv.Perm (ℂ × ℝ)}
    {K : Set (ℂ × ℝ)} (hK : IsCompact K) (hL : ContinuousOn L modelCircleᶜ)
    (hid : ∀ p ∉ K, L p = p) : ContinuousOn (extend hφ L) (φ '' modelCircle)ᶜ := by
  have hcl : IsClosed modelCircle :=
    (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)
  intro y hy
  apply ContinuousAt.continuousWithinAt
  by_cases h : y ∈ Set.range φ
  · obtain ⟨p, rfl⟩ := h
    have hp : p ∉ modelCircle := fun hp => hy ⟨p, hp, rfl⟩
    rw [← hφ.continuousAt_iff]
    have h1 : ContinuousAt (φ ∘ L) p :=
      hφ.continuous.continuousAt.comp (hL.continuousAt (hcl.isOpen_compl.mem_nhds hp))
    exact h1.congr (Filter.Eventually.of_forall fun q => (extend_apply hφ L q).symm)
  · have h1 : (φ '' K)ᶜ ∈ 𝓝 y := (hK.image hφ.continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨p, _, hp⟩ => h ⟨p, hp⟩
    refine continuousAt_id.congr ?_
    filter_upwards [h1] with z hz
    by_cases h2 : z ∈ Set.range φ
    · obtain ⟨p, rfl⟩ := h2
      rw [extend_apply, hid p fun hp => hz ⟨p, hp, rfl⟩]
      rfl
    · exact (extend_of_notMem hφ L h2).symm

/-- The wedge along the unit disc, turned by `n` full turns on the way up. -/
noncomputable def wedgePerm (n : ℤ) : Equiv.Perm (ℂ × ℝ) :=
  turn fun r t => 2 * π * n * wedgeTurn r t

theorem wedgePerm_apply (n : ℤ) (p : ℂ × ℝ) :
    wedgePerm n p = (exp ((2 * π * n * wedgeTurn ‖p.1‖ p.2 : ℝ) * I) * p.1, p.2) := rfl

theorem wedgePerm_symm (n : ℤ) : (wedgePerm n).symm = wedgePerm (-n) := by
  ext1 p
  change (exp (-((2 * π * n * wedgeTurn ‖p.1‖ p.2 : ℝ) : ℂ) * I) * p.1, p.2) = _
  rw [wedgePerm_apply]
  push_cast
  ring_nf

/-- Only the points of the wedge are moved. -/
theorem wedgePerm_eq_self (n : ℤ) {p : ℂ × ℝ}
    (hp : ¬ (‖p.1‖ < 1 ∧ 0 < p.2 ∧ p.2 < 1 - ‖p.1‖ ^ 2)) : wedgePerm n p = p := by
  have h1 : exp ((2 * π * n * wedgeTurn ‖p.1‖ p.2 : ℝ) * I) = 1 := by
    unfold wedgeTurn
    split_ifs with h
    · have hx : 0 < 1 - ‖p.1‖ ^ 2 := by nlinarith [norm_nonneg p.1]
      by_cases h' : 0 < p.2
      · have h2 : 1 - ‖p.1‖ ^ 2 ≤ p.2 := not_lt.1 fun h2 => hp ⟨h, h', h2⟩
        rw [Real.smoothTransition.one_of_one_le ((one_le_div hx).2 h2), exp_eq_one_iff]
        exact ⟨n, by push_cast; ring⟩
      · rw [Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h') hx.le)]
        simp
    · simp
  rw [wedgePerm_apply, h1, one_mul]

theorem continuousOn_wedgePerm (n : ℤ) : ContinuousOn (wedgePerm n) modelCircleᶜ := by
  refine (continuousOn_turn (b := fun q => n * wedgeLift q)
    (continuousOn_const.mul continuousOn_wedgeLift) n).congr fun p _ => ?_
  rw [wedgePerm_apply, exp_wedgeTurn]

end Published3.RolfsenTwist
