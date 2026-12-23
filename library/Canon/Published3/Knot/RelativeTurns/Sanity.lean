/-
Tests for the integer by which two framings of a closed curve differ.
-/
import Canon.Knot.SelfLinking
import Canon.Lemmas.Analysis.GaussLinking.ArcLinking
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Published3.Knot.RelativeTurns

/-!
# Tests for `Canon.Published3.Knot.RelativeTurns`

* seen along the first axis, the angle from the second to the third is a right angle; angles about
  an axis add up and are determined up to full turns;
* the number of turns of one framing around another is determined by the curve and the two fields,
  it is zero for a framing and itself, changes sign when the framings are exchanged, adds up, and
  does not depend on the direction of the curve;
* any two framings of a component of a link differ by exactly one integer, the difference of their
  self-linking numbers;
* around the unit circle, the field `sin (k t) r + cos (k t) e`, with `e` vertical and `r` the
  outward unit vector, winds `k` times around `e`, and the outward field winds zero times;
* nothing winds around a field that is tangent somewhere.
-/

noncomputable section

namespace Published3.RelativeTurnsSanity

open Knot
open scoped Manifold ContDiff InnerProductSpace Matrix

variable {γ u v w : ℝ → EuclideanSpace ℝ (Fin 3)} {k l : ℤ} {T x y z : EuclideanSpace ℝ (Fin 3)}
  {θ φ : ℝ}

/-! ### The angle between two vectors, seen along a third -/

/-- The angle in terms of the quarter turn of the lemma library. -/
theorem isAngleAbout_iff : IsAngleAbout T x y θ ↔ LinearIndependent ℝ ![T, x] ∧
    ∃ r c : ℝ, 0 < r ∧ y = r • normalRot T x θ + c • T := by
  unfold IsAngleAbout normalRot normalQuarter
  simp only [cross_eq_crossProduct]

/-- Value: seen along the first axis, the angle from the second axis to the third is a right
angle. -/
theorem quarter : IsAngleAbout !₂[1, 0, 0] !₂[0, 1, 0] !₂[0, 0, 1] (Real.pi / 2) := by
  refine ⟨LinearIndependent.pair_iff.2 fun a b h => ?_, 1, 0, one_pos, ?_⟩
  · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
    simp at h0 h1
    exact ⟨h0, h1⟩
  · ext j
    fin_cases j <;> simp [cross_apply, EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- Two quarter turns reverse a vector, up to a multiple of the axis. -/
theorem normalQuarter_twice (hT : T ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    normalQuarter T (normalQuarter T x) = -x + (⟪T, x⟫_ℝ / ⟪T, T⟫_ℝ) • T := by
  have hn : ‖T‖ ≠ 0 := norm_ne_zero_iff.2 hT
  have h1 : cross T (‖T‖⁻¹ • cross T x) = ‖T‖⁻¹ • cross T (cross T x) := by
    simpa using cross_add_smul T (cross T x) 0 ‖T‖⁻¹ 0
  rw [normalQuarter, normalQuarter, h1, cross_cross_self, real_inner_self_eq_norm_sq]
  simp only [smul_sub, smul_smul]
  rw [show ‖T‖⁻¹ * (‖T‖⁻¹ * ‖T‖ ^ 2) = 1 by field_simp,
    show ‖T‖⁻¹ * (‖T‖⁻¹ * ⟪T, x⟫_ℝ) = ⟪T, x⟫_ℝ / ‖T‖ ^ 2 by field_simp]
  module

/-- The quarter turn of a multiple of the axis vanishes. -/
theorem normalQuarter_smul_self (c : ℝ) : normalQuarter T (c • T) = 0 := by
  have h := cross_add_smul T T 0 c 0
  simp only [cross_self, smul_zero, zero_smul, add_zero] at h
  rw [normalQuarter, h, smul_zero]

/-- Turning a turned vector, up to multiples of the axis. -/
theorem normalRot_of_eq (hT : T ≠ 0) {r c : ℝ} (h : y = r • normalRot T x θ + c • T) (φ : ℝ) :
    ∃ c' : ℝ, normalRot T y φ = r • normalRot T x (θ + φ) + c' • T := by
  have hq : normalQuarter T y = r • (Real.cos θ • normalQuarter T x +
      Real.sin θ • normalQuarter T (normalQuarter T x)) := by
    have h1 := normalQuarter_add_smul T (normalRot T x θ) T r c
    have h2 := normalQuarter_smul_self (T := T) 1
    rw [one_smul] at h2
    rw [← h, h2, smul_zero, add_zero] at h1
    rw [h1, normalRot, normalQuarter_add_smul]
  refine ⟨Real.cos φ * c + Real.sin φ * r * Real.sin θ * (⟪T, x⟫_ℝ / ⟪T, T⟫_ℝ), ?_⟩
  rw [normalRot, hq, normalQuarter_twice hT, h, normalRot, normalRot, Real.cos_add, Real.sin_add]
  module

/-- Property: **angles about an axis add up.** -/
theorem angle_add (h : IsAngleAbout T x y θ) (h' : IsAngleAbout T y z φ) :
    IsAngleAbout T x z (θ + φ) := by
  rw [isAngleAbout_iff] at h h' ⊢
  obtain ⟨hi, r, c, hr, h1⟩ := h
  obtain ⟨-, r', c', hr', h2⟩ := h'
  have hT : T ≠ 0 := hi.ne_zero 0
  obtain ⟨c'', h3⟩ := normalRot_of_eq hT h1 φ
  refine ⟨hi, r' * r, r' * c'' + c', mul_pos hr' hr, ?_⟩
  rw [h2, h3]
  module

/-- A vector turned by some angle is no multiple of the axis either. -/
theorem linearIndependent_right (h : IsAngleAbout T x y θ) : LinearIndependent ℝ ![T, y] := by
  rw [isAngleAbout_iff] at h
  obtain ⟨hi, r, c, hr, h1⟩ := h
  have hT : T ≠ 0 := hi.ne_zero 0
  refine LinearIndependent.pair_iff.2 fun a b h0 => ?_
  have hb : b = 0 := by
    -- turn back
    obtain ⟨c', h2⟩ := normalRot_of_eq hT h1 (-θ)
    rw [add_neg_cancel, normalRot_zero] at h2
    have h3 : b • normalRot T y (-θ) = (-Real.cos (-θ) * a) • T := by
      have h4 := normalQuarter_add_smul T T y a b
      have h5 := normalQuarter_smul_self (T := T) 1
      rw [one_smul] at h5
      rw [h0, h5, smul_zero, zero_add] at h4
      have h6 : b • normalQuarter T y = 0 := by
        rw [← h4]
        simpa using normalQuarter_smul_self (T := T) 0
      have h7 : b • y = -(a • T) := by
        rw [eq_neg_iff_add_eq_zero, add_comm]
        exact h0
      rw [normalRot, smul_add, smul_comm b, smul_comm b, h6, h7]
      module
    rw [h2] at h3
    have h8 := LinearIndependent.pair_iff.1 hi (b * c' + Real.cos (-θ) * a) (b * r) (by
      rw [← sub_eq_zero] at h3
      rw [← h3]
      module)
    exact (mul_eq_zero.1 h8.2).resolve_right hr.ne'
  refine ⟨?_, hb⟩
  rw [hb, zero_smul, add_zero] at h0
  exact (smul_eq_zero.1 h0).resolve_right hT

/-- Property: exchanging the two vectors changes the sign of the angle. -/
theorem angle_neg (h : IsAngleAbout T x y θ) : IsAngleAbout T y x (-θ) := by
  have hi' := linearIndependent_right h
  rw [isAngleAbout_iff] at h ⊢
  obtain ⟨hi, r, c, hr, h1⟩ := h
  have hT : T ≠ 0 := hi.ne_zero 0
  obtain ⟨c', h2⟩ := normalRot_of_eq hT h1 (-θ)
  rw [add_neg_cancel, normalRot_zero] at h2
  refine ⟨hi', r⁻¹, -(r⁻¹ * c'), inv_pos.2 hr, ?_⟩
  rw [h2, smul_add, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  module

/-- The quarter turn of a vector that is no multiple of the axis does not vanish. -/
theorem normalQuarter_ne_zero (h : LinearIndependent ℝ ![T, x]) : normalQuarter T x ≠ 0 := by
  have hT : T ≠ 0 := h.ne_zero 0
  intro h0
  have h1 := normalQuarter_twice hT x
  have h2 : normalQuarter T (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
    simpa using normalQuarter_smul_self (T := T) 0
  rw [h0, h2] at h1
  have := LinearIndependent.pair_iff.1 h (⟪T, x⟫_ℝ / ⟪T, T⟫_ℝ) (-1) (by rw [h1]; module)
  norm_num at this

/-- Property: the angle from a vector to itself is a number of full turns. -/
theorem cos_eq_one_of_self (h : IsAngleAbout T x x θ) : Real.cos θ = 1 := by
  rw [isAngleAbout_iff] at h
  obtain ⟨hi, r, c, hr, h1⟩ := h
  have hq := normalQuarter_ne_zero hi
  have hs : Real.sin θ = 0 := by
    have h2 := congrArg (fun z => ⟪z, normalQuarter T x⟫_ℝ) h1
    have e1 : ⟪x, normalQuarter T x⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact inner_normalQuarter_right T x
    have e2 : ⟪T, normalQuarter T x⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact inner_normalQuarter_left T x
    simp only [normalRot, inner_add_left, inner_smul_left, e1, e2, mul_zero, zero_add, add_zero,
      RCLike.conj_to_real] at h2
    have h3 := (mul_eq_zero.1 h2.symm).resolve_left hr.ne'
    exact (mul_eq_zero.1 h3).resolve_right (real_inner_self_pos.2 hq).ne'
  have hc : r * Real.cos θ = 1 := by
    rw [normalRot, hs, zero_smul, add_zero] at h1
    have := LinearIndependent.pair_iff.1 hi c (r * Real.cos θ - 1) (by
      have h2 := sub_eq_zero.2 h1
      rw [← neg_eq_zero, ← h2]
      module)
    linarith [this.2]
  have h2 := Real.sin_sq_add_cos_sq θ
  rw [hs] at h2
  have h3 : 0 < Real.cos θ := by
    by_contra hn
    nlinarith [mul_nonneg hr.le (neg_nonneg.2 (not_lt.1 hn))]
  nlinarith

/-- Property: the angle between two vectors is determined up to full turns. -/
theorem angle_unique (h : IsAngleAbout T x y θ) (h' : IsAngleAbout T x y φ) :
    ∃ m : ℤ, θ - φ = 2 * Real.pi * m := by
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 (cos_eq_one_of_self (angle_add (angle_neg h') h))
  exact ⟨m, by linarith⟩

/-! ### The turns of one framing around another -/

/-- Property: **the number of turns is determined** by the curve and the two fields. -/
theorem unique (hk : IsTurnedBy γ v w k) (hl : IsTurnedBy γ v w l) : k = l := by
  obtain ⟨θ, hθ, hθk, hw⟩ := hk
  obtain ⟨φ, hφ, hφl, hw'⟩ := hl
  have h : θ (0 + 2 * Real.pi) - φ (0 + 2 * Real.pi) = θ 0 - φ 0 :=
    GaussLinking.eq_of_continuous_of_forall_exists_int (hθ.sub hφ) Real.two_pi_pos
      (fun t => angle_unique (hw t) (hw' t)) _ _
  rw [hθk, hφl] at h
  have h' : ((k : ℝ) - l) * (2 * Real.pi) = 0 := by linear_combination h
  exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right Real.two_pi_pos.ne')

/-- Property: a framing winds zero times around itself. -/
theorem refl (h : ∀ t, LinearIndependent ℝ ![deriv γ t, v t]) : IsTurnedBy γ v v 0 :=
  ⟨fun _ => 0, continuous_const, fun t => by simp, fun t => ⟨h t, 1, 0, one_pos, by simp⟩⟩

/-- Property: exchanging the framings changes the sign of the number of turns. -/
theorem symm (h : IsTurnedBy γ v w k) : IsTurnedBy γ w v (-k) := by
  obtain ⟨θ, hθ, hk, hw⟩ := h
  refine ⟨fun t => -θ t, hθ.neg, fun t => ?_, fun t => angle_neg (hw t)⟩
  push_cast
  linear_combination -hk t

/-- Property: **the numbers of turns add up.** -/
theorem trans (h : IsTurnedBy γ u v k) (h' : IsTurnedBy γ v w l) : IsTurnedBy γ u w (k + l) := by
  obtain ⟨θ, hθ, hk, hv⟩ := h
  obtain ⟨φ, hφ, hl, hw⟩ := h'
  refine ⟨fun t => θ t + φ t, hθ.add hφ, fun t => ?_, fun t => angle_add (hv t) (hw t)⟩
  push_cast
  linear_combination hk t + hl t

/-- Property: the number of turns is the same when the curve is run through backwards. -/
theorem comp_neg (h : IsTurnedBy γ v w k) :
    IsTurnedBy (fun t => γ (-t)) (fun t => v (-t)) (fun t => w (-t)) k := by
  obtain ⟨θ, hθ, hk, hw⟩ := h
  refine ⟨fun t => -θ (-t), by fun_prop, fun t => ?_, fun t => ?_⟩
  · have := hk (-(t + 2 * Real.pi))
    rw [show -(t + 2 * Real.pi) + 2 * Real.pi = -t by ring] at this
    linear_combination this
  · obtain ⟨hi, r, c, hr, e⟩ := hw (-t)
    rw [deriv_comp_neg γ t]
    refine ⟨LinearIndependent.pair_iff.2 fun a b h => ?_, r, -c, hr, ?_⟩
    · have := LinearIndependent.pair_iff.1 hi (-a) b (by rw [neg_smul, ← smul_neg]; exact h)
      exact ⟨neg_eq_zero.1 this.1, this.2⟩
    · simp only [e, Real.cos_neg, Real.sin_neg, WithLp.ofLp_neg, map_neg, LinearMap.neg_apply,
        WithLp.toLp_neg, neg_smul, smul_neg, neg_neg, norm_neg]

/-- Non-example: a field that is somewhere tangent to the curve is no framing, and nothing winds
around it. -/
theorem not_of_tangent {t c : ℝ} (h : v t = c • deriv γ t) : ¬ IsTurnedBy γ v w k := by
  rintro ⟨θ, -, -, hw⟩
  have := LinearIndependent.pair_iff.1 (hw t).1 c (-1) (by rw [h]; module)
  norm_num at this

/-! ### Framed links -/

/-- The field of a framed link and the velocity are linearly independent. -/
theorem linearIndependent_framing {n : ℕ} (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (t : ℝ) : LinearIndependent ℝ ![deriv (K.toFun i) t, K.framing i t] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  have hb : b = 0 := by
    by_contra hb
    refine K.not_tangent i t (-(b⁻¹ * a)) ?_
    have h1 : b • K.framing i t = -(a • deriv (K.toFun i) t) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact h
    have h2 := congrArg (fun x => b⁻¹ • x) h1
    simp only [smul_smul, inv_mul_cancel₀ hb, one_smul, smul_neg] at h2
    rw [h2, neg_smul]
  refine ⟨?_, hb⟩
  rw [hb, zero_smul, add_zero] at h
  exact (smul_eq_zero.1 h).resolve_right (K.deriv_toFun_ne_zero i t)

/-- A vector in the frame `T`, `x`, `T × x`. -/
theorem frame_expansion (T x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross T x, cross T x⟫_ℝ • y = ⟪y, cross (cross T x) T⟫_ℝ • x +
      ⟪y, cross T x⟫_ℝ • cross T x + ⟪y, cross x (cross T x)⟫_ℝ • T := by
  simp only [inner_eq_three]
  ext i
  fin_cases i <;> simp [cross] <;> ring

/-- Two framings of a component of a link: the angle from the first to the second is a smooth
function that increases by a whole number of turns. -/
theorem exists_smooth_angle {n : ℕ} (K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n)
    (h : K'.toLink = K.toLink) (i : Fin n) :
    ∃ (θ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ θ ∧ (∀ t, θ (t + 2 * Real.pi) = θ t + k * (2 * Real.pi)) ∧
      ∀ t, IsAngleAbout (deriv (K.toFun i) t) (K.framing i t) (K'.framing i t) (θ t) := by
  have hfun : K'.toFun i = K.toFun i := by rw [show K'.toFun = K.toFun by rw [h]]
  have hT := K.contDiff_deriv_toFun i
  have hT0 := K.deriv_toFun_ne_zero i
  have hn := hT.norm ℝ hT0
  have hv := K.contDiff_framing i
  have hw := K'.contDiff_framing i
  have hTp := K.periodic_deriv_toFun i
  have hvp := K.periodic_framing i
  have hwp := K'.periodic_framing i
  have hu := contDiff_cross hT hv
  have hD : ∀ t, 0 < ⟪cross (deriv (K.toFun i) t) (K.framing i t),
      cross (deriv (K.toFun i) t) (K.framing i t)⟫_ℝ := fun t => by
    refine real_inner_self_pos.2 fun h0 =>
      normalQuarter_ne_zero (linearIndependent_framing K i t) ?_
    rw [normalQuarter, h0, smul_zero]
  obtain ⟨a, ha⟩ : ∃ a : ℝ → ℝ, a = fun t => ⟪K'.framing i t,
      cross (cross (deriv (K.toFun i) t) (K.framing i t)) (deriv (K.toFun i) t)⟫_ℝ /
        ⟪cross (deriv (K.toFun i) t) (K.framing i t),
          cross (deriv (K.toFun i) t) (K.framing i t)⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ, b = fun t => ⟪K'.framing i t,
      cross (deriv (K.toFun i) t) (K.framing i t)⟫_ℝ /
        ⟪cross (deriv (K.toFun i) t) (K.framing i t),
          cross (deriv (K.toFun i) t) (K.framing i t)⟫_ℝ * ‖deriv (K.toFun i) t‖ := ⟨_, rfl⟩
  have hexp : ∀ t, ∃ c : ℝ, K'.framing i t = a t • K.framing i t +
      b t • normalQuarter (deriv (K.toFun i) t) (K.framing i t) + c • deriv (K.toFun i) t := by
    intro t
    have h1 := frame_expansion (deriv (K.toFun i) t) (K.framing i t) (K'.framing i t)
    have h2 := congrArg (fun z => (⟪cross (deriv (K.toFun i) t) (K.framing i t),
      cross (deriv (K.toFun i) t) (K.framing i t)⟫_ℝ)⁻¹ • z) h1
    simp only [smul_add, smul_smul, inv_mul_cancel₀ (hD t).ne', one_smul] at h2
    simp only [ha, hb, normalQuarter, smul_smul, div_eq_inv_mul, mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 (hT0 t)), mul_one]
    exact ⟨_, h2⟩
  have hN : ∀ t, 0 < a t ^ 2 + b t ^ 2 := by
    intro t
    by_contra hcon
    have h1 : a t = 0 := by nlinarith [sq_nonneg (a t), sq_nonneg (b t)]
    have h2 : b t = 0 := by nlinarith [sq_nonneg (a t), sq_nonneg (b t)]
    obtain ⟨c, h3⟩ := hexp t
    rw [h1, h2, zero_smul, zero_smul, zero_add, zero_add, ← hfun] at h3
    exact K'.not_tangent i t c h3
  obtain ⟨θ, k, hθ, hk, hpolar⟩ := Link.AngularForm.exists_polar_angle (x := a) (y := b)
    (by rw [ha]; exact (hw.inner ℝ (contDiff_cross hu hT)).div (hu.inner ℝ hu)
          fun t => (hD t).ne')
    (by rw [hb]; exact ((hw.inner ℝ hu).div (hu.inner ℝ hu) fun t => (hD t).ne').mul hn)
    (fun t => by simp only [ha, hTp t, hvp t, hwp t])
    (fun t => by simp only [hb, hTp t, hvp t, hwp t]) hN
  refine ⟨θ, k, hθ, hk, fun t => isAngleAbout_iff.2 ⟨linearIndependent_framing K i t, ?_⟩⟩
  obtain ⟨c, hc⟩ := hexp t
  refine ⟨√(a t ^ 2 + b t ^ 2), c, Real.sqrt_pos.2 (hN t), ?_⟩
  rw [normalRot, smul_add, smul_smul, smul_smul, ← (hpolar t).1, ← (hpolar t).2]
  exact hc

/-- Property: **any two framings of a component of a link differ by exactly one integer.** -/
theorem existsUnique_of_toLink_eq {n : ℕ} (K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n)
    (h : K'.toLink = K.toLink) (i : Fin n) :
    ∃! k : ℤ, IsTurnedBy (K.toFun i) (K.framing i) (K'.framing i) k := by
  obtain ⟨θ, k, hθ, hk, hw⟩ := exists_smooth_angle K K' h i
  exact ⟨k, ⟨θ, hθ.continuous, hk, hw⟩, fun l hl => unique hl ⟨θ, hθ.continuous, hk, hw⟩⟩

/-- Property: **the number of turns is the difference of the self-linking numbers.**  If the field
of the framed knot `K'` winds `k` times around that of the framed knot `K` on the same knot, and
`K` has self-linking number `z`, then `K'` has self-linking number `z + k`. -/
theorem isSelfLinkingNumber_add (K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (h : K'.toLink = K.toLink) (hk : IsTurnedBy (K.toFun 0) (K.framing 0) (K'.framing 0) k) {m : ℤ}
    (hm : K.IsSelfLinkingNumber m) : K'.IsSelfLinkingNumber (m + k) := by
  choose θ l hθ hl hw using exists_smooth_angle K K' h
  have hlk : l 0 = k := unique ⟨θ 0, (hθ 0).continuous, hl 0, hw 0⟩ hk
  have h1 : K'.IsotopicB (K.turn θ hθ fun i => ⟨l i, hl i⟩) :=
    K.isotopic_turn_of_inner_pos K' (fun i t => by rw [show K'.toFun = K.toFun by rw [h]]) hθ _
      fun i t => by
        obtain ⟨-, r, c, hr, e⟩ := isAngleAbout_iff.1 (hw i t)
        have h0 : ⟪deriv (K.toFun i) t, K.turnedField θ i t⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact K.inner_turnedField_deriv θ i t
        obtain ⟨c', hc'⟩ : ∃ c' : ℝ, normalRot (deriv (K.toFun i) t) (K.framing i t) (θ i t) =
            K.turnedField θ i t + c' • deriv (K.toFun i) t := by
          refine ⟨Real.cos (θ i t) * (⟪K.framing i t, deriv (K.toFun i) t⟫_ℝ /
            ⟪deriv (K.toFun i) t, deriv (K.toFun i) t⟫_ℝ), ?_⟩
          rw [FramedLink.turnedField, normalRot, normalRot, normalQuarter, normalQuarter,
            cross_normalPart, normalPart]
          module
        rw [e, hc', smul_add, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
          inner_smul_left, inner_smul_left, h0]
        simp only [mul_zero, add_zero, RCLike.conj_to_real]
        exact mul_pos hr (K.inner_turnedField_self_pos θ i t)
  have h2 : K'.IsotopicB (K.twist l) :=
    h1.trans (K.isotopic_turn_turn hθ _ _ _ l hl fun i t => by ring)
  obtain ⟨ε₁, hε₁, e1⟩ := h2.exists_pos_forall_linkingIntegral_pushoff_eq
  obtain ⟨ε₂, hε₂, e2⟩ := K.exists_pos_forall_linkingIntegral_pushoff_twist l
  obtain ⟨ε₃, hε₃, e3⟩ := hm
  refine K'.exists_pos_forall_link_pushoff 0 (z := m + k)
    (lt_min hε₁ (lt_min hε₂ hε₃)) fun ε h0 hle => ?_
  have l1 := hle.trans (min_le_left _ _)
  have l2 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have l3 := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨P, hP0, hP1, hP⟩ := e3 ε h0 l3
  have h5 : linkingIntegral (K.toFun 0) (K.pushoff 0 ε) = 4 * Real.pi * m := by
    have := P.linkingIntegral_eq_four_pi_mul_linkingNumber (i := 0) (j := 1) (by decide)
    rwa [hP0, hP1, hP] at this
  rw [e1 ε h0 l1 0]
  show linkingIntegral (K.toFun 0) ((K.twist l).pushoff 0 ε) = _
  rw [e2 ε h0 l2 0, hlk, h5]
  push_cast
  ring

/-! ### The unit circle -/

/-- The velocity of the unit circle of the horizontal plane, run through counterclockwise. -/
theorem deriv_circle (t : ℝ) :
    deriv (fun t : ℝ => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))) t =
      !₂[-Real.sin t, Real.cos t, 0] :=
  Diagram.deriv_unknot 0 t

/-- The velocity of the unit circle has length one. -/
theorem norm_velocity (t : ℝ) :
    ‖(!₂[-Real.sin t, Real.cos t, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- The vertical field along the unit circle is nowhere tangent. -/
theorem linearIndependent_circle (t : ℝ) :
    LinearIndependent ℝ ![(!₂[-Real.sin t, Real.cos t, 0] : EuclideanSpace ℝ (Fin 3)),
      !₂[0, 0, 1]] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  simp at h0 h1 h2
  refine ⟨?_, h2⟩
  rcases h0 with h0 | h0
  · exact h0
  · rcases h1 with h1 | h1
    · exact h1
    · have := Real.sin_sq_add_cos_sq t
      rw [h0, h1] at this
      norm_num at this

/-- Value: around the unit circle the field `sin (k t) r + cos (k t) e`, where `r` is the outward
and `e` the vertical unit vector, winds `k` times around the vertical field. -/
theorem circle_turned (k : ℤ) : IsTurnedBy (fun t => !₂[Real.cos t, Real.sin t, 0])
    (fun _ => !₂[0, 0, 1])
    (fun t => !₂[Real.sin (k * t) * Real.cos t, Real.sin (k * t) * Real.sin t, Real.cos (k * t)])
    k := by
  refine ⟨fun t => k * t, by fun_prop, fun t => by ring, fun t => ?_⟩
  rw [deriv_circle]
  refine ⟨linearIndependent_circle t, 1, 0, one_pos, ?_⟩
  rw [norm_velocity]
  ext j
  fin_cases j <;> simp [cross_apply]

/-- Value: around the unit circle the outward field winds zero times around the vertical field,
and no other number of times. -/
theorem circle_outward (k : ℤ) : IsTurnedBy (fun t => !₂[Real.cos t, Real.sin t, 0])
    (fun _ => !₂[0, 0, 1]) (fun t => !₂[Real.cos t, Real.sin t, 0]) k ↔ k = 0 := by
  have h0 : IsTurnedBy (fun t => !₂[Real.cos t, Real.sin t, 0]) (fun _ => !₂[0, 0, 1])
      (fun t => !₂[Real.cos t, Real.sin t, 0]) 0 := by
    refine ⟨fun _ => Real.pi / 2, continuous_const, fun t => by simp, fun t => ?_⟩
    rw [deriv_circle]
    refine ⟨linearIndependent_circle t, 1, 0, one_pos, ?_⟩
    rw [norm_velocity]
    ext j
    fin_cases j <;> simp [cross_apply]
  exact ⟨fun h => unique h h0, fun h => h ▸ h0⟩

end Published3.RelativeTurnsSanity

end
