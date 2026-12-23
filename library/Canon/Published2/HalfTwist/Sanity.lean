/-
Tests for the half twists of the plane that exchange two discs.
-/
import Canon.Published2.HalfTwist
import Canon.Published2.PlaneTwist.Basic.Sanity

/-!
# Tests for the half twists that exchange two discs

Two disjoint discs that lie in the interior of a larger disc are exchanged by a half twist, which is
made of three turns: the large disc makes half a turn, and each of the small discs makes half a turn
back.  The identity is no half twist.
-/

namespace Published2.HalfTwist.Sanity

open Set PlaneTwist

attribute [local instance] Complex.finrank_real_complex_fact

/-- The angle function that falls from `π` to `0` between the radii `a` and `b`. -/
noncomputable def falling (a b : ℝ) : C(ℝ, ℝ) where
  toFun x := Real.pi * max 0 (min 1 ((b - x) / (b - a)))
  continuous_toFun := by fun_prop

theorem falling_of_le {a b x : ℝ} (h : a < b) (hx : x ≤ a) : falling a b x = Real.pi := by
  have h1 : 1 ≤ (b - x) / (b - a) := (one_le_div (by linarith)).2 (by linarith)
  change Real.pi * max 0 (min 1 ((b - x) / (b - a))) = _
  rw [min_eq_left h1, max_eq_right zero_le_one, mul_one]

theorem falling_of_ge {a b x : ℝ} (h : a < b) (hx : b ≤ x) : falling a b x = 0 := by
  have h1 : (b - x) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  change Real.pi * max 0 (min 1 ((b - x) / (b - a))) = _
  rw [max_eq_left ((min_le_right _ _).trans h1), mul_zero]

/-- The turn about `a` by the angle `e φ`, where `φ` is a function of the distance from `a`. -/
noncomputable def turn (a : ℂ) (φ : C(ℝ, ℝ)) (e : ℝ) : ℂ ≃ₜ ℂ :=
  twist Complex.orientation a (e • φ)

theorem turn_apply (a : ℂ) (φ : C(ℝ, ℝ)) (e : ℝ) (z : ℂ) :
    turn a φ e z = a + Circle.exp (e * φ ‖z - a‖) * (z - a) := by
  rw [turn, Tests.twist_complex, Circle.coe_exp]
  rfl

/-- Three turns: the small discs turn back, and the large disc turns with them. -/
noncomputable def threeTurns (c v : ℂ) (r r' R e : ℝ) : ℂ ≃ₜ ℂ :=
  ((turn (c - v) (falling r r') (-e)).trans (turn (c + v) (falling r r') (-e))).trans
    (turn c (falling (‖v‖ + r) R) e)

theorem threeTurns_apply (c v : ℂ) (r r' R e : ℝ) (z : ℂ) :
    threeTurns c v r r' R e z = turn c (falling (‖v‖ + r) R) e
      (turn (c + v) (falling r r') (-e) (turn (c - v) (falling r r') (-e) z)) :=
  rfl

theorem continuous_threeTurns (c v : ℂ) (r r' R : ℝ) :
    Continuous fun p : ℝ × ℂ => threeTurns c v r r' R p.1 p.2 := by
  simp_rw [threeTurns_apply, turn_apply]
  fun_prop

/-- Two disjoint discs in the interior of a larger disc are exchanged by a half twist. -/
theorem exists_isExchange (c : ℂ) {v : ℂ} {r R : ℝ} (h0 : 0 ≤ r) (hr : r < ‖v‖) (hR : ‖v‖ + r < R)
    (s : ℤˣ) : ∃ H, IsExchange c v r R s H := by
  obtain ⟨r', hr', h'⟩ := exists_between
    (lt_min (by linarith) (by linarith) : r < min (2 * ‖v‖ - r) (R - ‖v‖))
  obtain ⟨hr₁, hr₂⟩ := lt_min_iff.1 h'
  have hfar : ∀ {a z : ℂ} (e : ℝ), r' ≤ ‖z - a‖ → turn a (falling r r') e z = z := fun e h => by
    rw [turn_apply, falling_of_ge hr' h, mul_zero, Circle.exp_zero, Circle.coe_one, one_mul,
      add_sub_cancel]
  have hnear : ∀ {a z : ℂ} (e : ℝ), ‖z‖ ≤ r →
      turn a (falling r r') e (a + z) = a + Circle.exp (e * Real.pi) * z := fun e h => by
    rw [turn_apply, add_sub_cancel_left, falling_of_le hr' h]
  have hlarge : ∀ {z : ℂ} (e : ℝ), ‖z‖ ≤ ‖v‖ + r →
      turn c (falling (‖v‖ + r) R) e (c + z) = c + Circle.exp (e * Real.pi) * z := fun e h => by
    rw [turn_apply, add_sub_cancel_left, falling_of_le hR h]
  have hback : ∀ (e : ℝ) (w z : ℂ), Circle.exp (e * Real.pi) * (w + Circle.exp (-e * Real.pi) * z) =
      Circle.exp (e * Real.pi) * w + z := fun e w z => by
    rw [mul_add, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, neg_mul, add_neg_cancel,
      Circle.exp_zero, Circle.coe_one, one_mul]
  have hnorm : ∀ (e : ℝ) (z : ℂ), ‖Circle.exp e * z‖ = ‖z‖ := fun e z => by
    rw [norm_mul, Circle.norm_coe, one_mul]
  refine ⟨fun t => threeTurns c v r r' R (s * t), norm_pos_iff.1 (h0.trans_lt hr), h0, ?_,
    fun z => ?_, fun t z hz => ?_, fun t z hz => ?_, fun t z hz => ?_⟩
  · have h : Continuous fun p : unitInterval × ℂ => ((s * p.1 : ℝ), p.2) := by fun_prop
    have h' := (continuous_threeTurns c v r r' R).comp h
    exact h'
  · simp [threeTurns_apply, turn_apply]
  · rw [mem_closedBall_zero_iff] at hz
    rw [threeTurns_apply, hfar (a := c - v), hnear _ hz, add_assoc, hlarge, hback, mul_right_comm,
      add_assoc]
    · exact (norm_add_le _ _).trans (by rw [hnorm]; gcongr)
    · have h := norm_sub_le_norm_add (2 * v) z
      rw [norm_mul, Complex.norm_two] at h
      rw [show c + v + z - (c - v) = 2 * v + z by ring]
      linarith
  · rw [mem_closedBall_zero_iff] at hz
    rw [threeTurns_apply, hnear _ hz, hfar (a := c + v), sub_eq_add_neg, add_assoc, hlarge, hback,
      mul_right_comm, mul_neg, sub_eq_add_neg, add_assoc]
    · exact (norm_add_le _ _).trans (by rw [hnorm, norm_neg]; gcongr)
    · have h := norm_sub_norm_le (2 * v) (Circle.exp (-(s * t : ℝ) * Real.pi) * z)
      rw [norm_mul, Complex.norm_two, hnorm] at h
      rw [norm_sub_rev, show c + v - (c - v + Circle.exp (-(s * t : ℝ) * Real.pi) * z) =
        2 * v - Circle.exp (-(s * t : ℝ) * Real.pi) * z by ring]
      linarith
  · rw [Metric.mem_ball, not_lt, dist_eq_norm] at hz
    have h₁ := norm_sub_norm_le (z - c) v
    have h₂ := norm_sub_norm_le (z - c) (-v)
    rw [norm_neg] at h₂
    rw [threeTurns_apply, hfar (a := c - v), hfar (a := c + v), turn_apply, falling_of_ge hR hz]
    · simp
    · rw [← sub_sub]
      linarith
    · rw [show z - (c - v) = z - c - -v by ring]
      linarith

/-- A half twist exchanges the two discs. -/
theorem apply_of_isHalfTwist {c v : ℂ} {r R : ℝ} {s : ℤˣ} {F : ℂ ≃ₜ ℂ}
    (h : IsHalfTwist c v r R s F) {z : ℂ} (hz : ‖z‖ ≤ r) :
    F (c + v + z) = c - v + z ∧ F (c - v + z) = c + v + z := by
  obtain ⟨H, hH, rfl⟩ := h
  have h1 : (Circle.exp (s * Real.pi * (1 : unitInterval)) : ℂ) = -1 := by
    rw [Set.Icc.coe_one, mul_one, Circle.coe_exp]
    obtain rfl | rfl := Int.units_eq_one_or s <;> simp [Complex.exp_neg]
  have hz' : z ∈ Metric.closedBall 0 r := mem_closedBall_zero_iff.2 hz
  rw [hH.apply_add 1 z hz', hH.apply_sub 1 z hz', h1]
  constructor <;> ring

/-- The identity is no half twist. -/
theorem not_isHalfTwist_refl (c v : ℂ) (r R : ℝ) (s : ℤˣ) :
    ¬ IsHalfTwist c v r R s (Homeomorph.refl ℂ) := fun h => by
  obtain ⟨H, hH, -⟩ := id h
  have h1 := (apply_of_isHalfTwist h (norm_zero.trans_le hH.radius_nonneg)).1
  refine hH.ne_zero (self_eq_neg.1 ?_)
  simpa [sub_eq_add_neg] using h1

/-- The discs are exchanged with each other, not with themselves: their centres are two points. -/
theorem ne_of_isExchange {c v : ℂ} {r R : ℝ} {s : ℤˣ} {H : unitInterval → ℂ ≃ₜ ℂ}
    (h : IsExchange c v r R s H) : c + v ≠ c - v := fun h' =>
  h.ne_zero (self_eq_neg.1 (add_left_cancel (h'.trans (sub_eq_add_neg c v))))

/-- The discs are not empty: they contain their centres. -/
theorem mem_closedBall_of_isExchange {c v : ℂ} {r R : ℝ} {s : ℤˣ} {H : unitInterval → ℂ ≃ₜ ℂ}
    (h : IsExchange c v r R s H) : c + v ∈ Metric.closedBall (c + v) r :=
  Metric.mem_closedBall_self h.radius_nonneg

/-- The discs lie in the interior of the large disc. -/
theorem norm_lt_of_isExchange {c v : ℂ} {r R : ℝ} {s : ℤˣ} {H : unitInterval → ℂ ≃ₜ ℂ}
    (h : IsExchange c v r R s H) {z : ℂ} (hz : ‖z‖ ≤ r) : ‖v + z‖ < R := by
  by_contra hR
  have h1 := (apply_of_isHalfTwist ⟨H, h, rfl⟩ hz).1
  rw [h.apply_eq_self, sub_eq_add_neg] at h1
  · exact h.ne_zero (self_eq_neg.1 (add_left_cancel (add_right_cancel h1)))
  · rwa [add_assoc, mem_ball_iff_norm, add_sub_cancel_left]

/-- An isotopy exchanges the discs in one sense only. -/
theorem not_isExchange_neg {c v : ℂ} {r R : ℝ} {H : unitInterval → ℂ ≃ₜ ℂ}
    (h : IsExchange c v r R 1 H) : ¬ IsExchange c v r R (-1) H := fun h' => by
  have hz : (0 : ℂ) ∈ Metric.closedBall 0 r := Metric.mem_closedBall_self h.radius_nonneg
  have h1 := (h.apply_add ⟨1 / 2, by norm_num, by norm_num⟩ 0 hz).symm.trans (h'.apply_add _ 0 hz)
  have h2 := mul_right_cancel₀ h.ne_zero (add_left_cancel (add_right_cancel h1))
  have h3 := congrArg Complex.im h2
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, ← div_eq_mul_one_div, Units.val_neg,
    Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_div, Real.sin_neg,
    Real.sin_pi_div_two] at h3
  norm_num at h3

/-- The inverse homeomorphisms of an isotopy depend continuously on the time, too. -/
theorem continuous_symm {c v : ℂ} {r R : ℝ} {s : ℤˣ} {H : unitInterval → ℂ ≃ₜ ℂ}
    (h : IsExchange c v r R s H) : Continuous fun p : unitInterval × ℂ => (H p.1).symm p.2 := by
  let e : unitInterval × ℂ ≃ unitInterval × ℂ :=
    (Equiv.refl _).prodShear fun t => (H t).toEquiv
  have he : Continuous e := continuous_fst.prodMk h.continuous
  have hp : IsProperMap e := isProperMap_iff_isCompact_preimage.2 ⟨he, fun K hK =>
    (isCompact_univ.prod ((isCompact_closedBall c R).union (hK.image continuous_snd))).of_isClosed_subset
      (hK.isClosed.preimage he) fun p hp => ⟨mem_univ _, ?_⟩⟩
  · exact continuous_snd.comp (e.toHomeomorphOfContinuousClosed he hp.isClosedMap).symm.continuous
  · by_cases hb : p.2 ∈ Metric.ball c R
    · exact Or.inl (Metric.ball_subset_closedBall hb)
    · exact Or.inr ⟨e p, hp, h.apply_eq_self _ _ hb⟩

/-- Two isotopies that exchange the discs in the same sense differ by an isotopy that does not move
the discs.  So half twists are unique up to such isotopies. -/
theorem exists_isotopy_of_isExchange {c v : ℂ} {r R : ℝ} {s : ℤˣ} {H H' : unitInterval → ℂ ≃ₜ ℂ}
    (h : IsExchange c v r R s H) (h' : IsExchange c v r R s H') :
    ∃ K : unitInterval → ℂ ≃ₜ ℂ, (Continuous fun p : unitInterval × ℂ => K p.1 p.2) ∧
      (∀ t z, H t (K t z) = H' t z) ∧ (∀ z, K 0 z = z) ∧
      (∀ t, ∀ z ∈ Metric.closedBall 0 r, K t (c + v + z) = c + v + z ∧
        K t (c - v + z) = c - v + z) ∧
      ∀ t, ∀ z ∉ Metric.ball c R, K t z = z := by
  refine ⟨fun t => (H' t).trans (H t).symm, (continuous_symm h).comp
    (continuous_fst.prodMk h'.continuous), fun t z => (H t).apply_symm_apply _, fun z => ?_,
    fun t z hz => ⟨?_, ?_⟩, fun t z hz => ?_⟩ <;>
  refine (Equiv.symm_apply_eq _).2 ?_
  · exact (h'.apply_zero z).trans (h.apply_zero z).symm
  · exact (h'.apply_add t z hz).trans (h.apply_add t z hz).symm
  · exact (h'.apply_sub t z hz).trans (h.apply_sub t z hz).symm
  · exact (h'.apply_eq_self t z hz).trans (h.apply_eq_self t z hz).symm

end Published2.HalfTwist.Sanity
