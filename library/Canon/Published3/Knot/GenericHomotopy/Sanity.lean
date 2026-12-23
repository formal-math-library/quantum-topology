/-
Tests for the events of a family of plane curves and for general position.
-/
import Canon.Published3.Knot.GenericHomotopy
import Canon.Lemmas.Links3.Knot.Limacon
import Canon.Lemmas.Links3.Knot.MovingCircles
import Canon.Lemmas.Reidemeister.Smooth.GenericIsotopy
import Canon.Lemmas.Diagram.PlaneReidemeister
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Tests for events and general position

The standard families pass through the three events: the limaçons through a cusp, two circles that
approach each other through a tangency, three circles through a triple point.  The same curves at
rest, or passing with speed zero, give no event.  In a smooth family every event is isolated, the
diagrams on its two sides differ by the Reidemeister move that belongs to it, and every isotopy
of links can be brought into general position.
-/

namespace Published3.PlaneHomotopy

open scoped ContDiff Manifold Topology
open Published3.Limacon Published3.MovingCircles
open Diagram.PlaneCurve (circleAt)

variable {n : ℕ}

/-! ### The events are exceptional and exclude each other -/

/-- At the time of a cusp the curves are not in general position. -/
theorem IsCuspAt.not_isGeneric {c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {e : ℝ}
    (h : IsCuspAt c e) : ¬ Reidemeister.IsGeneric (2 * Real.pi) (c e) := by
  obtain ⟨-, i, t, h⟩ := h
  exact fun h' => h'.deriv_ne_zero i t h.deriv_eq_zero

/-- At the time of a tangency the curves are not in general position. -/
theorem IsTangencyAt.not_isGeneric {c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {e : ℝ}
    (h : IsTangencyAt c e) : ¬ Reidemeister.IsGeneric (2 * Real.pi) (c e) := by
  obtain ⟨-, i, j, s, t, h⟩ := h
  exact fun h' => h'.transversal i j s t ⟨h.eq, h.not_sameParam⟩ h.planeDet_eq_zero

/-- At the time of a triple point the curves are not in general position. -/
theorem IsTripleAt.not_isGeneric {c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {e : ℝ}
    (h : IsTripleAt c e) : ¬ Reidemeister.IsGeneric (2 * Real.pi) (c e) := by
  obtain ⟨-, i, j, k, s, t, r, h⟩ := h
  intro h'
  rcases h'.no_triple i j k s t r h.eq₁₂ h.eq₂₃ with h1 | h1 | h1
  exacts [h.not_sameParam₁₂ h1, h.not_sameParam₂₃ h1, h.not_sameParam₁₃ h1]

/-- A cusp is not a tangency. -/
theorem IsCuspAt.not_isTangencyAt {c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {e : ℝ}
    (h : IsCuspAt c e) : ¬ IsTangencyAt c e := by
  obtain ⟨-, i, t, h⟩ := h
  rintro ⟨-, _, _, _, _, h'⟩
  exact h'.deriv_ne_zero i t h.deriv_eq_zero

/-- A cusp is not a triple point. -/
theorem IsCuspAt.not_isTripleAt {c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {e : ℝ}
    (h : IsCuspAt c e) : ¬ IsTripleAt c e := by
  obtain ⟨-, i, t, h⟩ := h
  rintro ⟨-, _, _, _, _, _, _, h'⟩
  exact h'.deriv_ne_zero i t h.deriv_eq_zero

/-- A tangency is not a triple point. -/
theorem IsTangencyAt.not_isTripleAt {c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {e : ℝ}
    (h : IsTangencyAt c e) : ¬ IsTripleAt c e := by
  obtain ⟨-, i, j, s, t, h⟩ := h
  rintro ⟨-, _, _, _, _, _, _, h'⟩
  exact h'.transversal i j s t h.eq h.not_sameParam h.planeDet_eq_zero

/-! ### The birth of a loop -/

/-- Limaçons whose parameter depends smoothly on the time form a smooth family. -/
theorem isSmoothOn_limacon {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (U : Set ℝ) :
    IsSmoothOn (fun u (_ : Fin 1) => limacon (g u)) U := fun _ =>
  ⟨(contDiff_limacon.comp ((hg.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn,
    fun u _ => periodic_limacon (g u)⟩

/-- Limaçons pass through a cusp exactly when their parameter passes through `1`, the parameter of
the cardioid, with nonzero speed. -/
theorem isCuspAt_limacon_iff {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {e : ℝ} (he : 0 < g e) :
    IsCuspAt (fun u (_ : Fin 1) => limacon (g u)) e ↔ g e = 1 ∧ deriv g e ≠ 0 := by
  have hd : HasDerivAt g (deriv g e) e := (hg.differentiable (by simp) e).hasDerivAt
  constructor
  · rintro ⟨-, i, t, h⟩
    have h1 : g e = 1 := ((deriv_limacon_eq_zero_iff he).1 h.deriv_eq_zero).1
    refine ⟨h1, fun h2 => ?_⟩
    rw [h2] at hd
    exact not_isCuspTime_limacon hd h1 i t h
  · rintro ⟨h1, h2⟩
    exact ⟨⟨_, Filter.univ_mem, isSmoothOn_limacon hg _⟩, 0, Real.pi, isCuspTime_limacon hd h2 h1⟩

/-- The limaçons pass through a cusp at the cardioid. -/
theorem isCuspAt_limacon : IsCuspAt (fun b (_ : Fin 1) => limacon b) 1 :=
  (isCuspAt_limacon_iff (g := fun b => b) contDiff_id one_pos).2 ⟨rfl, by simp⟩

/-- The cardioid at rest is no event. -/
theorem not_isCuspAt_cardioid : ¬ IsCuspAt (fun _ (_ : Fin 1) => limacon 1) 0 := fun h =>
  ((isCuspAt_limacon_iff (g := fun _ => 1) contDiff_const one_pos).1 h).2 (by simp)

/-- The derivative of `u |u|` is `2 |u|`. -/
private theorem hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun u : ℝ => u * |u|) (2 * |x|) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · have h1 : HasDerivAt (fun u : ℝ => -(u ^ 2)) (2 * |x|) x :=
      (hasDerivAt_pow 2 x).fun_neg.congr_deriv (by simp [abs_of_neg h])
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with u hu
    rw [abs_of_neg hu]
    ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h1 : Filter.Tendsto (fun t : ℝ => |t|) (nhdsWithin 0 {0}ᶜ) (nhds (2 * |0|)) := by
      have := (continuous_abs.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using this
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have : t ≠ 0 := ht
    rw [zero_add, zero_mul, sub_zero, smul_eq_mul, inv_mul_cancel_left₀ this]
  · have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * |x|) x := by
      simpa [abs_of_pos h] using (hasDerivAt_pow 2 x)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with u hu
    rw [abs_of_pos hu]
    ring

/-- The function `u |u|` is differentiable, but not twice. -/
private theorem not_contDiffAt_mul_abs : ¬ ContDiffAt ℝ 2 (fun u : ℝ => u * |u|) 0 := by
  intro h
  have h1 : ContDiffAt ℝ 1 (deriv fun u : ℝ => u * |u|) 0 := h.derivWithin (by norm_num)
  rw [funext fun x => (hasDerivAt_mul_abs x).deriv] at h1
  refine not_differentiableAt_abs_zero ?_
  simpa using (h1.differentiableAt one_ne_zero).const_mul (1 / 2)

/-- The family has to be smooth near the time of the event. -/
theorem not_isCuspAt_limacon_abs :
    ¬ IsCuspAt (fun u (_ : Fin 1) => limacon (1 + u + u * |u|)) 0 := by
  rintro ⟨⟨U, hU, h⟩, -⟩
  have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => limacon (1 + p.1 + p.1 * |p.1|) p.2) (0, 0) :=
    (h 0).1.contDiffAt (prod_mem_nhds hU Filter.univ_mem)
  have h3 := contDiffAt_euclidean.1 (h2.comp (f := fun u : ℝ => (u, (0 : ℝ))) (0 : ℝ)
    (contDiffAt_id.prodMk contDiffAt_const)) 0
  have h4 : ContDiffAt ℝ ∞ (fun u : ℝ => (1 + u + u * |u| + Real.cos 0) * Real.cos 0) 0 := h3
  refine not_contDiffAt_mul_abs (((h4.sub (contDiffAt_id.add (contDiffAt_const (c := 2)))).of_le
    (WithTop.coe_le_coe.2 le_top)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_))
  simp
  ring

/-- A cusp through which a second branch passes is no event. -/
theorem not_isCuspAt_branch :
    ¬ IsCuspAt (fun u => ![limacon (1 + u), circleAt 0 1]) 0 := by
  rintro ⟨-, i, t, h⟩
  have h1 : deriv (limacon 1) Real.pi = 0 :=
    (deriv_limacon_eq_zero_iff one_pos).2 ⟨rfl, Real.cos_pi⟩
  refine h.transversal 0 1 Real.pi (-(Real.pi / 2)) ?_ (fun h2 => absurd h2.1 (by decide)) ?_
  · simp [limacon, circleAt]
  · simp [h1, Diagram.planeDet]

/-! ### Two circles that meet -/

/-- Two circles whose distance depends smoothly on the time form a smooth family. -/
theorem isSmoothOn_pair {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (U : Set ℝ) :
    IsSmoothOn (fun u => pair (g u)) U := by
  refine fun i => ⟨ContDiff.contDiffOn ?_, fun u _ => Diagram.PlaneCurve.periodic_circleAt _ _⟩
  rw [contDiff_euclidean]
  intro j
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => g p.1 := hg.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos p.2 := Real.contDiff_cos.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin p.2 := Real.contDiff_sin.comp contDiff_snd
  fin_cases i <;> fin_cases j
  exacts [contDiff_const.add h2, contDiff_const.add h3, h1.add h2, contDiff_const.add h3]

/-- Two unit circles pass through a tangency exactly when their distance passes through `2` with
nonzero speed. -/
theorem isTangencyAt_pair_iff {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {e : ℝ} (he : 0 < g e) :
    IsTangencyAt (fun u => pair (g u)) e ↔ g e = 2 ∧ deriv g e ≠ 0 := by
  have hd : HasDerivAt g (deriv g e) e := (hg.differentiable (by simp) e).hasDerivAt
  constructor
  · intro h
    have h1 : g e = 2 := by
      by_contra h1
      exact h.not_isGeneric (isGeneric_pair he h1)
    refine ⟨h1, fun h2 => ?_⟩
    rw [h2] at hd
    obtain ⟨-, i, j, s, t, h⟩ := h
    refine not_isTangencyTime_circlesAt (P := fun u => ![(0, 0), (g u, 0)]) (fun i => ?_) i j s t h
    fin_cases i
    exacts [hasDerivAt_const e _, hd.prodMk (hasDerivAt_const e 0)]
  · rintro ⟨h1, h2⟩
    exact ⟨⟨_, Filter.univ_mem, isSmoothOn_pair hg _⟩, 0, 1, 0, Real.pi,
      isTangencyTime_pair hd h2 h1⟩

/-- Two circles that approach each other pass through a tangency. -/
theorem isTangencyAt_pair : IsTangencyAt (fun u => pair (3 - u)) 1 :=
  (isTangencyAt_pair_iff (contDiff_const.sub contDiff_id) (by norm_num)).2
    ⟨by norm_num, by simp⟩

/-- Two touching circles at rest are no event. -/
theorem not_isTangencyAt_pair : ¬ IsTangencyAt (fun _ => pair 2) 0 := fun h =>
  ((isTangencyAt_pair_iff (g := fun _ => 2) contDiff_const two_pos).1 h).2 (by simp)

/-- Two tangencies at the same time, here of three circles in a row, are no event. -/
theorem not_isTangencyAt_row :
    ¬ IsTangencyAt (fun u => circlesAt ![(-(2 + u), 0), (0, 0), (2 + u, 0)]) 0 := by
  rintro ⟨-, i, j, s, t, h⟩
  have h1 := h.sameParam_of_planeDet_eq_zero 0 1 0 Real.pi
    (by simp [circlesAt, circleAt, add_comm]; norm_num) (fun h2 => absurd h2.1 (by decide))
    (by simp [deriv_circlesAt, Diagram.planeDet])
  have h2 := h.sameParam_of_planeDet_eq_zero 1 2 0 Real.pi
    (by simp [circlesAt, circleAt]; norm_num) (fun h2 => absurd h2.1 (by decide))
    (by simp [deriv_circlesAt, Diagram.planeDet])
  rcases h1 with ⟨⟨h3, -⟩, h4, -⟩ | ⟨⟨h3, -⟩, h4, -⟩ <;>
    rcases h2 with ⟨⟨h5, -⟩, h6, -⟩ | ⟨⟨h5, -⟩, h6, -⟩ <;> simp_all

/-! ### Three circles that meet -/

/-- The three circles form a smooth family when the parameter depends smoothly on the time. -/
theorem isSmoothOn_three {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (U : Set ℝ) :
    IsSmoothOn (fun u => three (g u)) U := by
  refine fun i => ⟨ContDiff.contDiffOn ?_, fun u _ => Diagram.PlaneCurve.periodic_circleAt _ _⟩
  rw [contDiff_euclidean]
  intro j
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => g p.1 := hg.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos p.2 := Real.contDiff_cos.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin p.2 := Real.contDiff_sin.comp contDiff_snd
  fin_cases i <;> fin_cases j
  exacts [contDiff_const.add h2, contDiff_const.add h3, contDiff_const.add h2,
    contDiff_const.add h3, (contDiff_const.mul h1).neg.add h2, (contDiff_const.mul h1).neg.add h3]

/-- The three circles pass through a triple point exactly when the third one moves across the
crossing of the two others with nonzero speed. -/
theorem isTripleAt_three_iff {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {e : ℝ} (he : 0 < g e)
    (he' : g e ≤ 11 / 10) : IsTripleAt (fun u => three (g u)) e ↔ g e = 1 ∧ deriv g e ≠ 0 := by
  have hd : HasDerivAt g (deriv g e) e := (hg.differentiable (by simp) e).hasDerivAt
  constructor
  · intro h
    have h1 : g e = 1 := by
      by_contra h1
      exact h.not_isGeneric (isGeneric_three he he' h1)
    refine ⟨h1, fun h2 => ?_⟩
    rw [h2] at hd
    obtain ⟨-, i, j, k, s, t, r, h⟩ := h
    refine not_isTripleTime_circlesAt
      (P := fun u => ![(1, 0), (0, 1), (-(3 / 5 * g u), -(4 / 5 * g u))]) (fun i => ?_)
      i j k s t r h
    fin_cases i
    · exact hasDerivAt_const e _
    · exact hasDerivAt_const e _
    · exact ((hd.const_mul (3 / 5)).fun_neg.prodMk (hd.const_mul (4 / 5)).fun_neg).congr_deriv
        (by simp)
  · rintro ⟨h1, h2⟩
    exact ⟨⟨_, Filter.univ_mem, isSmoothOn_three hg _⟩, 0, 1, 2, _, _, _,
      isTripleTime_three hd h2 h1⟩

/-- Three circles of which one moves across the crossing of the two others pass through a triple
point. -/
theorem isTripleAt_three : IsTripleAt three 1 :=
  (isTripleAt_three_iff (g := fun v => v) contDiff_id one_pos (by norm_num)).2 ⟨rfl, by simp⟩

/-- Three circles through one point at rest are no event. -/
theorem not_isTripleAt_three : ¬ IsTripleAt (fun _ => three 1) 0 := fun h =>
  ((isTripleAt_three_iff (g := fun _ => 1) contDiff_const one_pos (by norm_num)).1 h).2 (by simp)

/-! ### General position -/

/-- The family of limaçons in which the parameter grows from `1/2` to `3/2` is in general
position. -/
theorem isInGeneralPosition_limacon :
    IsInGeneralPosition fun u (_ : Fin 1) => limacon (1 / 2 + u) := by
  have hg : ContDiff ℝ ∞ fun u : ℝ => 1 / 2 + u := contDiff_const.add contDiff_id
  refine ⟨isSmoothOn_limacon hg _, fun e he => ?_⟩
  have h0 : 0 < 1 / 2 + e := by linarith [he.1]
  by_cases h1 : 1 / 2 + e = 1
  · exact Or.inr ⟨⟨by linarith, by linarith⟩,
      Or.inl ((isCuspAt_limacon_iff hg h0).2 ⟨h1, by simp⟩)⟩
  · exact Or.inl (isGeneric_limacon h0 h1)

/-- The family of two circles whose distance shrinks from `3` to `1` is in general position. -/
theorem isInGeneralPosition_pair : IsInGeneralPosition fun u => pair (3 - 2 * u) := by
  have hg : ContDiff ℝ ∞ fun u : ℝ => 3 - 2 * u :=
    contDiff_const.sub (contDiff_const.mul contDiff_id)
  refine ⟨isSmoothOn_pair hg _, fun e he => ?_⟩
  have h0 : 0 < 3 - 2 * e := by linarith [he.2]
  by_cases h1 : 3 - 2 * e = 2
  · refine Or.inr ⟨⟨by linarith, by linarith⟩,
      Or.inr (Or.inl ((isTangencyAt_pair_iff hg h0).2 ⟨h1, ?_⟩))⟩
    rw [(((hasDerivAt_id' e).const_mul 2).const_sub 3).deriv]
    norm_num
  · exact Or.inl (isGeneric_pair h0 h1)

/-- The family of three circles of which one moves across the crossing of the two others is in
general position. -/
theorem isInGeneralPosition_three : IsInGeneralPosition fun u => three (9 / 10 + u / 5) := by
  have hg : ContDiff ℝ ∞ fun u : ℝ => 9 / 10 + u / 5 := contDiff_const.add (contDiff_id.div_const 5)
  refine ⟨isSmoothOn_three hg _, fun e he => ?_⟩
  have h0 : 0 < 9 / 10 + e / 5 := by linarith [he.1]
  have h2 : 9 / 10 + e / 5 ≤ 11 / 10 := by linarith [he.2]
  by_cases h1 : 9 / 10 + e / 5 = 1
  · refine Or.inr ⟨⟨by linarith, by linarith⟩,
      Or.inr (Or.inr ((isTripleAt_three_iff hg h0 h2).2 ⟨h1, ?_⟩))⟩
    rw [(((hasDerivAt_id' e).div_const 5).const_add (9 / 10)).deriv]
    norm_num
  · exact Or.inl (isGeneric_three h0 h2 h1)

/-- A family with an event at the time `0` is not in general position. -/
theorem not_isInGeneralPosition_start :
    ¬ IsInGeneralPosition fun u (_ : Fin 1) => limacon (1 + u) := fun h => by
  rcases h.2 0 ⟨le_rfl, zero_le_one⟩ with h1 | h1
  · exact not_isGeneric_cardioid (by simpa using h1)
  · exact lt_irrefl _ h1.1.1

/-- A family with an event at the time `1` is not in general position. -/
theorem not_isInGeneralPosition_end :
    ¬ IsInGeneralPosition fun u (_ : Fin 1) => limacon (2 - u) := fun h => by
  rcases h.2 1 ⟨zero_le_one, le_rfl⟩ with h1 | h1
  · refine not_isGeneric_cardioid ?_
    simp only at h1
    rwa [show (2 : ℝ) - 1 = 1 by norm_num] at h1
  · exact lt_irrefl _ h1.1.2

/-- A family that only touches the cardioid and turns back is not in general position, although its
curves are in general position at all times but one. -/
theorem not_isInGeneralPosition_return :
    ¬ IsInGeneralPosition fun u (_ : Fin 1) => limacon (1 + (u - 1 / 2) ^ 2) := fun h => by
  have h0 : deriv (limacon (1 + (1 / 2 - 1 / 2) ^ 2)) Real.pi = 0 :=
    (deriv_limacon_eq_zero_iff (by norm_num)).2 ⟨by norm_num, Real.cos_pi⟩
  have hg : ContDiff ℝ ∞ fun u : ℝ => 1 + (u - 1 / 2) ^ 2 :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).pow 2)
  rcases h.2 (1 / 2) ⟨by norm_num, by norm_num⟩ with h1 | ⟨-, h1 | ⟨-, _, _, _, _, h1⟩ |
    ⟨-, _, _, _, _, _, _, h1⟩⟩
  · exact h1.deriv_ne_zero 0 _ h0
  · refine ((isCuspAt_limacon_iff hg (by norm_num)).1 h1).2 ?_
    rw [((((hasDerivAt_id' (1 / 2 : ℝ)).sub_const (1 / 2)).fun_pow 2).const_add 1).deriv]
    norm_num
  · exact h1.deriv_ne_zero 0 _ h0
  · exact h1.deriv_ne_zero 0 _ h0

/-- In a family in general position the curves at the two ends are in general position. -/
theorem IsInGeneralPosition.isGeneric_ends {c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : IsInGeneralPosition c) : Reidemeister.IsGeneric (2 * Real.pi) (c 0) ∧
      Reidemeister.IsGeneric (2 * Real.pi) (c 1) :=
  ⟨(h.2 0 ⟨le_rfl, zero_le_one⟩).resolve_right fun h1 => lt_irrefl _ h1.1.1,
    (h.2 1 ⟨zero_le_one, le_rfl⟩).resolve_right fun h1 => lt_irrefl _ h1.1.2⟩

/-- Curves in general position that do not move are in general position. -/
theorem isInGeneralPosition_const {c : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) : IsInGeneralPosition (fun _ => c) ↔
      Reidemeister.IsGeneric (2 * Real.pi) c :=
  ⟨fun h => h.isGeneric_ends.1, fun h => ⟨fun i =>
    ⟨((hc i).comp contDiff_snd).contDiffOn, fun _ _ => h.periodic i⟩, fun _ _ => Or.inl h⟩⟩

/-- Two touching circles at rest are not in general position. -/
theorem not_isInGeneralPosition_pair : ¬ IsInGeneralPosition fun _ => pair 2 := fun h =>
  ((isTangencyAt_pair_iff (g := fun u => u) contDiff_id (e := 2) two_pos).2
    ⟨rfl, by simp⟩).not_isGeneric h.isGeneric_ends.1

/-! ### The events are isolated and give the Reidemeister moves -/

/-- In a family that is smooth at all times the curves are in general position shortly before and
shortly after an event. -/
theorem eventually_isGeneric {c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hc : IsSmoothOn c Set.univ) {e : ℝ} (h : IsCuspAt c e ∨ IsTangencyAt c e ∨ IsTripleAt c e) :
    ∀ᶠ u in 𝓝[≠] e, Reidemeister.IsGeneric (2 * Real.pi) (c u) := by
  have h1 : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 i p.2 := fun i =>
    contDiffOn_univ.1 (by simpa using (hc i).1)
  have h2 : ∀ u i, Function.Periodic (c u i) (2 * Real.pi) := fun u i => (hc i).2 u trivial
  rcases h with ⟨-, _, _, h⟩ | ⟨-, _, _, _, _, h⟩ | ⟨-, _, _, _, _, _, _, h⟩
  exacts [h.eventually_isGeneric h1 h2, h.eventually_isGeneric h1 h2, h.eventually_isGeneric h1 h2]

/-- The diagrams of a moving link shortly before and shortly after a cusp differ by isotopies of the
plane and a first Reidemeister move. -/
theorem IsCuspAt.exists_forall_numberedEquivalentWithin
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {e : ℝ}
    (he : IsCuspAt (fun u i t => Diagram.vertProj (F u i t)) e) :
    ∃ δ > 0, ∀ s t, e - δ < s → s < e → e < t → t < e + δ → ∀ D D' : Diagram.PlaneDiagram n,
      D.IsProjectionOf (F s) → D'.IsProjectionOf (F t) →
        D.NumberedEquivalentWithin (Set.range Sum.inl) D' := by
  obtain ⟨-, i, t, h⟩ := he
  exact h.exists_forall_numberedEquivalentWithin F hF fun f => ⟨f, rfl⟩

/-- The diagrams of a moving link shortly before and shortly after a tangency differ by isotopies of
the plane and a second Reidemeister move. -/
theorem IsTangencyAt.exists_forall_numberedEquivalentWithin
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {e : ℝ}
    (he : IsTangencyAt (fun u i t => Diagram.vertProj (F u i t)) e) :
    ∃ δ > 0, ∀ s t, e - δ < s → s < e → e < t → t < e + δ → ∀ D D' : Diagram.PlaneDiagram n,
      D.IsProjectionOf (F s) → D'.IsProjectionOf (F t) →
        D.NumberedEquivalentWithin (Set.range (Sum.inr ∘ Sum.inl)) D' := by
  obtain ⟨-, i, j, s, t, h⟩ := he
  exact h.exists_forall_numberedEquivalentWithin F hF fun f => ⟨f, rfl⟩

/-- The diagrams of a moving link shortly before and shortly after a triple point differ by
isotopies of the plane and a third Reidemeister move. -/
theorem IsTripleAt.exists_forall_numberedEquivalentWithin
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {e : ℝ}
    (he : IsTripleAt (fun u i t => Diagram.vertProj (F u i t)) e) :
    ∃ δ > 0, ∀ s t, e - δ < s → s < e → e < t → t < e + δ → ∀ D D' : Diagram.PlaneDiagram n,
      D.IsProjectionOf (F s) → D'.IsProjectionOf (F t) →
        D.NumberedEquivalentWithin (Set.range (Sum.inr ∘ Sum.inr)) D' := by
  obtain ⟨-, i, j, k, s, t, r, h⟩ := he
  obtain ⟨i', j', k', s', t', r', h', h12, h23, -⟩ := h.exists_height_lt
  exact h'.exists_forall_numberedEquivalentWithin F hF h12 h23 ⟨_, rfl⟩

/-- **Every motion can be brought into general position.**  A smooth family of links whose ends
have diagrams can be changed as little as we please, with the ends fixed, into a family in general
position. -/
theorem exists_isInGeneralPosition
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (h0 : Reidemeister.IsGeneric (2 * Real.pi) fun i t => Diagram.vertProj (F 0 i t))
    (h1 : Reidemeister.IsGeneric (2 * Real.pi) fun i t => Diagram.vertProj (F 1 i t)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ G : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) ∧ G 0 = F 0 ∧ G 1 = F 1 ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, ‖G u i t - F u i t‖ ≤ ε) ∧
      IsInGeneralPosition fun u i t => Diagram.vertProj (G u i t) := by
  obtain ⟨G, hG, hG0, hG1, hclose, T, -, hT, hgen, hev⟩ :=
    Diagram.exists_generic_isotopy F hF h0 h1 hε
  have hs : ∀ U, IsSmoothOn (fun u i t => Diagram.vertProj (G u i t)) U := fun U i =>
    ⟨(Diagram.vertProjL.contDiff.comp (hG i)).contDiffOn, fun u _ t => by
      simp only
      rw [(G u).periodic i t]⟩
  refine ⟨G, hG, hG0, hG1, fun u hu i t => (hclose u hu i t).1, hs _, fun e he => ?_⟩
  by_cases h : e ∈ T
  · obtain ⟨x, hx⟩ := hev e h
    refine Or.inr ⟨hT h, ?_⟩
    rcases hx with ⟨i, t, h, -⟩ | ⟨i, j, s, t, h, -⟩ | ⟨i, j, k, s, t, r, h, -⟩
    · exact Or.inl ⟨⟨_, Filter.univ_mem, hs _⟩, i, t, h⟩
    · exact Or.inr (Or.inl ⟨⟨_, Filter.univ_mem, hs _⟩, i, j, s, t, h⟩)
    · exact Or.inr (Or.inr ⟨⟨_, Filter.univ_mem, hs _⟩, i, j, k, s, t, r, h⟩)
  · exact Or.inl (hgen e he h)

end Published3.PlaneHomotopy
