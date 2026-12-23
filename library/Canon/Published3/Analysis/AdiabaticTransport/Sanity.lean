/-
Tests for the adiabatic transport.
-/
import Canon.Lemmas.Links3.Analysis.LinearEquation
import Canon.Lemmas.Links3.Analysis.TriangularPath
import Canon.Published3.Analysis.AdiabaticTransport
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for the adiabatic transport
-/

namespace Published3

namespace AdiabaticTransportSanity

open Set

section General

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {P U V : ℝ → A} {τ : ℝ}

/-- The derivative `Q` of a path of projections satisfies `Q P + P Q = Q`. -/
theorem derivWithin_mul_add (hP : ∀ t ∈ uIcc 0 τ, IsIdempotentElem (P t))
    (hd : ContDiffOn ℝ 1 P (uIcc 0 τ)) {t : ℝ} (ht : t ∈ uIcc 0 τ) :
    derivWithin P (uIcc 0 τ) t * P t + P t * derivWithin P (uIcc 0 τ) t =
      derivWithin P (uIcc 0 τ) t := by
  have h := ((hd.differentiableOn one_ne_zero) t ht).hasDerivWithinAt
  by_cases hu : UniqueDiffWithinAt ℝ (uIcc 0 τ) t
  · exact hu.eq_deriv _ ((h.mul h).congr (fun s hs => (hP s hs).symm) (hP t ht).symm) h
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hu]

/-- The coefficient of Kato's equation is continuous. -/
theorem continuousOn_coefficient (hd : ContDiffOn ℝ 1 P (uIcc 0 τ)) :
    ContinuousOn (fun t => derivWithin P (uIcc 0 τ) t * P t - P t * derivWithin P (uIcc 0 τ) t)
      (uIcc 0 τ) := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · rw [uIcc_self]
    exact continuousOn_singleton _ _
  · have h := hd.continuousOn_derivWithin (uniqueDiffOn_Icc (by simpa using hτ)) le_rfl
    exact (h.mul hd.continuousOn).sub (hd.continuousOn.mul h)

/-- There is only one transport along a path. -/
theorem eqOn (hU : IsAdiabaticTransport P U τ) (hV : IsAdiabaticTransport P V τ) :
    EqOn U V (uIcc 0 τ) :=
  LinearEquation.eqOn
    ((ContinuousLinearMap.mul ℝ A).continuous.comp_continuousOn
      (continuousOn_coefficient hU.contDiffOn))
    hU.hasDerivWithinAt hV.hasDerivWithinAt (hU.map_zero.trans hV.map_zero.symm)

/-- In a complete algebra there is a transport along each continuously differentiable path of
projections. -/
theorem exists_isAdiabaticTransport [CompleteSpace A]
    (hP : ∀ t ∈ uIcc 0 τ, IsIdempotentElem (P t)) (hd : ContDiffOn ℝ 1 P (uIcc 0 τ)) :
    ∃ U, IsAdiabaticTransport P U τ :=
  have ⟨U, h0, hU⟩ := LinearEquation.exists_solution (continuousOn_coefficient hd)
  ⟨U, hP, hd, h0, hU⟩

/-- The transport carries the first projection to the others: `U(t) P(0) = P(t) U(t)`. -/
theorem mul_eq_mul (h : IsAdiabaticTransport P U τ) {t : ℝ} (ht : t ∈ uIcc 0 τ) :
    U t * P 0 = P t * U t := by
  refine LinearEquation.eqOn (f := fun t => U t * P 0) (g := fun t => P t * U t)
    ((ContinuousLinearMap.mul ℝ A).continuous.comp_continuousOn
      (continuousOn_coefficient h.contDiffOn)) (fun s hs => ?_) (fun s hs => ?_) ?_ ht
  · exact ((h.hasDerivWithinAt s hs).mul_const (P 0)).congr_deriv (mul_assoc _ _ _)
  · have hd := ((h.contDiffOn.differentiableOn one_ne_zero) s hs).hasDerivWithinAt
    have e := derivWithin_mul_add h.isIdempotentElem h.contDiffOn hs
    have hp : P s * P s = P s := h.isIdempotentElem s hs
    refine (hd.mul (h.hasDerivWithinAt s hs)).congr_deriv ?_
    rw [Function.comp_apply, ContinuousLinearMap.mul_apply']
    generalize derivWithin P (uIcc 0 τ) s = Q at *
    linear_combination (norm := noncomm_ring)
      2 * (P s * e - hp * Q) * U s - e * U s - hp * Q * U s - Q * hp * U s
  · simp [h.map_zero]

/-- The geometric description.  The transport is the family `U` that begins with the identity,
carries the first projection to the others, and is parallel for the ranges of the projections and
for those of the complementary projections: the velocity of `U(t) x` has no component in the range
of `P(t)` if `x` lies in that of `P(0)`, and likewise for `1 - P`. -/
theorem isAdiabaticTransport_iff (hP : ∀ t ∈ uIcc 0 τ, IsIdempotentElem (P t))
    (hd : ContDiffOn ℝ 1 P (uIcc 0 τ)) :
    IsAdiabaticTransport P U τ ↔ U 0 = 1 ∧ ∀ t ∈ uIcc 0 τ, U t * P 0 = P t * U t ∧
      ∃ D, HasDerivWithinAt U D (uIcc 0 τ) t ∧ P t * D * P 0 = 0 ∧
        (1 - P t) * D * (1 - P 0) = 0 := by
  constructor
  · refine fun h => ⟨h.map_zero, fun t ht => ⟨mul_eq_mul h ht, _, h.hasDerivWithinAt t ht, ?_⟩⟩
    have e := derivWithin_mul_add hP hd ht
    have hp : P t * P t = P t := hP t ht
    have hm := mul_eq_mul h ht
    generalize derivWithin P (uIcc 0 τ) t = Q at *
    constructor
    · linear_combination (norm := noncomm_ring) P t * (Q * P t - P t * Q) * hm +
        P t * Q * hp * U t - hp * Q * P t * U t
    · linear_combination (norm := noncomm_ring) hp * Q * (1 - P t) * U t -
        (1 - P t) * (Q * P t - P t * Q) * hm - (1 - P t) * Q * hp * U t
  · rintro ⟨h0, h⟩
    refine ⟨hP, hd, h0, fun t ht => ?_⟩
    obtain ⟨-, D, hD, h₁, h₂⟩ := h t ht
    by_cases hu : UniqueDiffWithinAt ℝ (uIcc 0 τ) t
    · have hQ := ((hd.differentiableOn one_ne_zero) t ht).hasDerivWithinAt
      have e := derivWithin_mul_add hP hd ht
      have hp : P t * P t = P t := hP t ht
      have hm := hu.eq_deriv _ (hD.mul_const (P 0))
        ((hQ.mul hD).congr (fun s hs => (h s hs).1) (h t ht).1)
      refine hD.congr_deriv ?_
      generalize derivWithin P (uIcc 0 τ) t = Q at *
      linear_combination (norm := noncomm_ring)
        h₂ + hm - e * U t - 2 * P t * hm - 2 * hp * D + h₁
    · exact hasDerivWithinAt_iff_hasFDerivWithinAt.2
        (.of_not_accPt (mt AccPt.uniqueDiffWithinAt hu))

/-- Along a path of orthogonal projections the transport is unitary. -/
theorem mem_unitary [StarRing A] [ContinuousStar A] [StarModule ℝ A]
    (h : IsAdiabaticTransport P U τ) (hs : ∀ t ∈ uIcc 0 τ, IsSelfAdjoint (P t)) {t : ℝ}
    (ht : t ∈ uIcc 0 τ) : U t ∈ unitary A := by
  have hK : ∀ s ∈ uIcc 0 τ,
      star (derivWithin P (uIcc 0 τ) s * P s - P s * derivWithin P (uIcc 0 τ) s) =
        -(derivWithin P (uIcc 0 τ) s * P s - P s * derivWithin P (uIcc 0 τ) s) := by
    intro s hs'
    have hQ : star (derivWithin P (uIcc 0 τ) s) = derivWithin P (uIcc 0 τ) s := by
      rw [← derivWithin.star]
      exact derivWithin_congr hs (hs s hs')
    rw [star_sub, star_mul, star_mul, hQ, (hs s hs').star_eq, neg_sub]
  exact LinearEquation.mem_unitary (continuousOn_coefficient h.contDiffOn) hK h.map_zero
    h.hasDerivWithinAt ht

/-- Along a path on the whole line the equation can be checked with ordinary derivatives. -/
theorem transport_of_hasDerivAt {Q : ℝ → A} (hP : ∀ t, IsIdempotentElem (P t))
    (hc : Continuous Q) (hQ : ∀ t, HasDerivAt P (Q t) t) (h0 : U 0 = 1)
    (hU : ∀ t, HasDerivAt U ((Q t * P t - P t * Q t) * U t) t) (τ : ℝ) :
    IsAdiabaticTransport P U τ where
  isIdempotentElem t _ := hP t
  contDiffOn := (contDiff_one_iff_deriv.2 ⟨fun t => (hQ t).differentiableAt, by
    rwa [show deriv P = Q from funext fun t => (hQ t).deriv]⟩).contDiffOn
  map_zero := h0
  hasDerivWithinAt t _ := by
    by_cases hu : UniqueDiffWithinAt ℝ (uIcc 0 τ) t
    · rw [(hQ t).hasDerivWithinAt.derivWithin hu]
      exact (hU t).hasDerivWithinAt
    · exact hasDerivWithinAt_iff_hasFDerivWithinAt.2
        (.of_not_accPt (mt AccPt.uniqueDiffWithinAt hu))

/-- Only the values at the times between `0` and `τ` matter. -/
theorem transport_congr {P' U' : ℝ → A} (h : IsAdiabaticTransport P U τ)
    (hP : EqOn P' P (uIcc 0 τ)) (hU : EqOn U' U (uIcc 0 τ)) : IsAdiabaticTransport P' U' τ where
  isIdempotentElem t ht := hP ht ▸ h.isIdempotentElem t ht
  contDiffOn := h.contDiffOn.congr hP
  map_zero := (hU left_mem_uIcc).trans h.map_zero
  hasDerivWithinAt t ht := by
    rw [derivWithin_congr hP (hP ht), hP ht, hU ht]
    exact (h.hasDerivWithinAt t ht).congr hU (hU ht)

/-- Along a constant path the transport is the identity, and the path must be a projection. -/
theorem isAdiabaticTransport_const_iff {p : A} :
    IsAdiabaticTransport (fun _ => p) U τ ↔ IsIdempotentElem p ∧ ∀ t ∈ uIcc 0 τ, U t = 1 := by
  have key (hp : IsIdempotentElem p) : IsAdiabaticTransport (fun _ => p) (fun _ => 1) τ :=
    transport_of_hasDerivAt (Q := fun _ => 0) (fun _ => hp) continuous_const
      (fun t => hasDerivAt_const t p) rfl (fun t => by simpa using hasDerivAt_const t (1 : A)) τ
  refine ⟨fun h => ?_, fun h => transport_congr (key h.1) (fun _ _ => rfl) h.2⟩
  have hp := h.isIdempotentElem 0 left_mem_uIcc
  exact ⟨hp, eqOn h (key hp)⟩

/-- Example: the rotation of a spin.  If `a` and `b` are two of the Pauli matrices, the projections
`(1 + cos t a + sin t b) / 2` turn once while `t` goes from `0` to `2π`.  The transport turns by
half the angle, so its value at `2π` is `-1`. -/
theorem isAdiabaticTransport_spin {a b : A} (ha : a * a = 1) (hb : b * b = 1)
    (hab : a * b = -(b * a)) (τ : ℝ) :
    IsAdiabaticTransport (fun t => (2⁻¹ : ℝ) • (1 + Real.cos t • a + Real.sin t • b))
      (fun t => Real.cos (t / 2) • 1 + Real.sin (t / 2) • (b * a)) τ := by
  have hba : b * a * (b * a) = -1 := by
    rw [← mul_assoc, mul_assoc b a b, hab, mul_neg, ← mul_assoc, hb, one_mul, neg_mul, ha]
  refine transport_of_hasDerivAt (Q := fun t => (2⁻¹ : ℝ) • (-Real.sin t • a + Real.cos t • b))
    (fun t => ?_) (by fun_prop) (fun t => ?_) (by simp) (fun t => ?_) τ
  · have h := Real.sin_sq_add_cos_sq t
    simp only [IsIdempotentElem, smul_mul_smul_comm, add_mul, mul_add, mul_one, one_mul, ha, hb,
      hab]
    match_scalars <;> first | ring1 | linear_combination 4⁻¹ * h
  · exact (((((Real.hasDerivAt_cos t).smul_const a).const_add 1).fun_add
      ((Real.hasDerivAt_sin t).smul_const b))).fun_const_smul _
  · have hK : (2⁻¹ : ℝ) • (-Real.sin t • a + Real.cos t • b) *
          ((2⁻¹ : ℝ) • (1 + Real.cos t • a + Real.sin t • b)) -
        (2⁻¹ : ℝ) • (1 + Real.cos t • a + Real.sin t • b) *
          ((2⁻¹ : ℝ) • (-Real.sin t • a + Real.cos t • b)) = (2⁻¹ : ℝ) • (b * a) := by
      have h := Real.sin_sq_add_cos_sq t
      simp only [smul_mul_smul_comm, add_mul, mul_add, mul_one, one_mul, ha, hb, hab]
      match_scalars <;> first | ring1 | linear_combination 2⁻¹ * h
    rw [hK]
    have h₁ := (Real.hasDerivAt_cos (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
    have h₂ := (Real.hasDerivAt_sin (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
    refine ((h₁.smul_const (1 : A)).fun_add (h₂.smul_const (b * a))).congr_deriv ?_
    simp only [mul_add, smul_mul_smul_comm, mul_one, hba]
    match_scalars <;> ring1

/-- Example: the order of the factors in Kato's equation matters. -/
theorem isAdiabaticTransport_cubic {p a b : A} (hp : p * p = p) (hpa : p * a = 0) (hap : a * p = a)
    (hpb : p * b = b) (hbp : b * p = 0) (hba : b * a = 0) (τ : ℝ) :
    IsAdiabaticTransport (fun t => p + t • a + t ^ 2 • b + t ^ 3 • (a * b))
      (fun t => 1 + t • a - t ^ 2 • b - (2 / 3 * t ^ 3) • (a * b)) τ := by
  have haa : a * a = 0 := by rw [← hap, mul_assoc, ← mul_assoc p, hpa, zero_mul, mul_zero]
  have hbb : b * b = 0 := by rw [← hpb, mul_assoc, ← mul_assoc b, hbp, zero_mul, mul_zero]
  have h₁ : p * (a * b) = 0 := by rw [← mul_assoc, hpa, zero_mul]
  have h₂ : a * (a * b) = 0 := by rw [← mul_assoc, haa, zero_mul]
  have h₃ : b * (a * b) = 0 := by rw [← mul_assoc, hba, zero_mul]
  refine transport_of_hasDerivAt (fun t => ?_) (by fun_prop)
    (TriangularPath.hasDerivAt_projection p a b) (by simp)
    (fun t => (TriangularPath.hasDerivAt_transport a b t).congr_deriv ?_) τ
  · simp only [IsIdempotentElem, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, hp,
      hpa, hap, hpb, hbp, hba, haa, hbb, h₁, h₂, h₃, mul_zero, smul_zero]
    module
  · simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, hpa,
      hap, hpb, hbp, hba, haa, hbb, h₁, h₂, h₃, zero_mul, mul_zero, smul_zero, mul_one]
    match_scalars <;> ring1

end General

open scoped Matrix.Norms.L2Operator in
/-- Example: a particle of spin one half, with states in `ℂ²`.  The direction in which its spin
points up turns once in a plane while `t` goes from `0` to `2π`, and the projections onto the state
return to the first.  The transport is the rotation by half the angle: it takes each state to its
negative. -/
theorem isAdiabaticTransport_pauli (τ : ℝ) :
    IsAdiabaticTransport (A := Matrix (Fin 2) (Fin 2) ℂ)
      (fun t => !![(1 + Real.cos t : ℂ) / 2, Real.sin t / 2; Real.sin t / 2, (1 - Real.cos t) / 2])
      (fun t => !![Real.cos (t / 2), -Real.sin (t / 2); Real.sin (t / 2), Real.cos (t / 2)]) τ := by
  have h := isAdiabaticTransport_spin (a := !![(1 : ℂ), 0; 0, -1]) (b := !![0, 1; 1, 0])
    (by simp [Matrix.one_fin_two]) (by simp [Matrix.one_fin_two]) (by simp) τ
  convert h using 3 with t t
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.ofReal_ofNat] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp

end AdiabaticTransportSanity

end Published3
