import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.Basic
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.MatrixExpectation
import Canon.Other.Proofs.Lemmas.Subfactor.FiniteSystem.Limits

/-!
# Local quantisation along an amenable tunnel

Averages of the conjugates of an element of `S i` by unitaries of `S n` approach its expectation
onto the relative commutant `S n′ ∩ S i` in the norm of the trace, so the expectation onto the
commutant of a large matrix algebra inside `S n` does too. The rank one projections of such an
algebra along all sign vectors then compress, on the average, to that expectation.

## Main results

* `Canon.Subfactor.PopaClassification.exists_mem_convexHull_near_condExp`
* `Canon.Subfactor.PopaClassification.IsAmenableTunnel.exists_quantization`
-/

noncomputable section

open Filter Topology
open scoped InnerProductSpace ComplexOrder

universe u

namespace Canon.Subfactor.PopaClassification

open Matrix FiniteVonNeumannAlgebra

section Signs

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The sign of a Boolean. -/
def sign (b : Bool) : ℂ := if b then 1 else -1

theorem sign_mul_self (b : Bool) : sign b * sign b = 1 := by
  cases b <;> simp [sign]

theorem star_sign (b : Bool) : star (sign b) = sign b := by
  cases b <;> simp [sign]

theorem sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> simp [sign]

/-- A product of signs that changes when one coordinate is flipped sums to zero. -/
theorem sum_eq_zero_of_flip (f : (ι → Bool) → ℂ) (x : ι)
    (h : ∀ ε, f (Function.update ε x (!ε x)) = -f ε) : ∑ ε, f ε = 0 := by
  refine Finset.sum_involution (fun ε _ => Function.update ε x (!ε x))
    (fun ε _ => by rw [h, add_neg_cancel]) (fun ε _ _ => ?_) (fun ε _ => Finset.mem_univ _)
    fun ε _ => by simp
  intro he
  simpa using congrFun he x

theorem sum_sign_mul (a b : ι) : ∑ ε : ι → Bool, sign (ε a) * sign (ε b) =
    if a = b then (2 : ℂ) ^ Fintype.card ι else 0 := by
  split_ifs with h
  · subst h; simp [sign_mul_self]
  · refine sum_eq_zero_of_flip _ a fun ε => ?_
    simp [sign_not, Ne.symm h]

/-- Products of two different off diagonal pairs of signs are orthogonal. -/
theorem sum_sign_four {a b c d : ι} (hab : a ≠ b) (hcd : c ≠ d) :
    ∑ ε : ι → Bool, sign (ε a) * sign (ε b) * (sign (ε c) * sign (ε d)) =
      (if a = c ∧ b = d then (2 : ℂ) ^ Fintype.card ι else 0) +
        if a = d ∧ b = c then (2 : ℂ) ^ Fintype.card ι else 0 := by
  by_cases hac : a = c <;> by_cases had : a = d
  · exact absurd (hac.symm.trans had) hcd
  · subst hac
    by_cases hbd : b = d
    · subst hbd
      have h : ∀ ε : ι → Bool, sign (ε a) * sign (ε b) * (sign (ε a) * sign
          (ε b)) = 1 := fun ε => by
        rw [mul_mul_mul_comm, sign_mul_self, sign_mul_self, one_mul]
      simp [h, hab]
    · rw [if_neg (fun h => hbd h.2), if_neg (fun h => had h.1), add_zero]
      refine sum_eq_zero_of_flip _ b fun ε => ?_
      simp [sign_not, hab, Ne.symm hbd]
  · subst had
    by_cases hbc : b = c
    · subst hbc
      have h : ∀ ε : ι → Bool, sign (ε a) * sign (ε b) * (sign (ε b) * sign
          (ε a)) = 1 := fun ε => by
        rw [mul_comm (sign (ε b)), mul_mul_mul_comm, sign_mul_self, sign_mul_self, one_mul]
      simp [h, hab]
    · rw [if_neg (fun h => hac h.1), if_neg (fun h => hbc h.2), add_zero]
      refine sum_eq_zero_of_flip _ b fun ε => ?_
      simp [sign_not, hab, Ne.symm hbc]
  · rw [if_neg (fun h => hac h.1), if_neg (fun h => had h.1), add_zero]
    refine sum_eq_zero_of_flip _ a fun ε => ?_
    simp [sign_not, Ne.symm hab, Ne.symm hac, Ne.symm had]

/-- On the average over all signs a signed sum of an off diagonal family has at most twice its
squared norm. -/
theorem sum_norm_sq_offDiag_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : ι → ι → H) :
    ∑ ε : ι → Bool, ‖∑ a, ∑ b, if a = b then 0 else (sign (ε a) * sign (ε b)) • v a b‖ ^ 2 ≤
      2 * 2 ^ Fintype.card ι * ∑ a, ∑ b, ‖v a b‖ ^ 2 := by
  set T : ℂ := (2 : ℂ) ^ Fintype.card ι with hT
  obtain ⟨v', hv'⟩ : ∃ v' : ι → ι → H, ∀ a b, v' a b = if a = b then 0 else v a b :=
    ⟨_, fun _ _ => rfl⟩
  have hsum : ∀ ε : ι → Bool,
      (∑ a, ∑ b, if a = b then 0 else (sign (ε a) * sign (ε b)) • v a b) =
        ∑ a, ∑ b, (sign (ε a) * sign (ε b)) • v' a b := fun ε => by
    simp only [hv', smul_ite, smul_zero]
  have key : ∑ ε : ι → Bool, ⟪∑ a, ∑ b, (sign (ε a) * sign (ε b)) • v' a b,
      ∑ c, ∑ d, (sign (ε c) * sign (ε d)) • v' c d⟫_ℂ =
        T * ∑ a, ∑ b, (⟪v' a b, v' a b⟫_ℂ + ⟪v' b a, v' a b⟫_ℂ) := by
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, map_mul,
      starRingEnd_apply, star_sign, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    simp only [← mul_assoc _ _ ⟪_, _⟫_ℂ, Finset.sum_comm (s := (Finset.univ : Finset (ι → Bool)))]
    simp only [← Finset.sum_mul]
    by_cases hab : a = b
    · simp [hv', hab]
    have h : ∀ c d, (∑ ε : ι → Bool, sign (ε a) * sign (ε b) * (sign (ε c) * sign (ε d))) *
        ⟪v' c d, v' a b⟫_ℂ = (if a = c ∧ b = d then T * ⟪v' c d, v' a b⟫_ℂ else 0) +
          if a = d ∧ b = c then T * ⟪v' c d, v' a b⟫_ℂ else 0 := fun c d => by
      by_cases hcd : c = d
      · simp [hv', hcd]
      · rw [sum_sign_four hab hcd, add_mul, ite_mul, zero_mul, ite_mul, zero_mul]
    simp only [h, Finset.sum_add_distrib, ite_and]
    simp [mul_add]
  have hre : ∑ ε : ι → Bool, ‖∑ a, ∑ b, if a = b then 0 else (sign (ε a) * sign (ε b)) • v a b‖ ^ 2
      = 2 ^ Fintype.card ι * ∑ a, ∑ b, (‖v' a b‖ ^ 2 + (⟪v' b a, v' a b⟫_ℂ).re) := by
    have h := congrArg Complex.re key
    rw [Complex.re_sum] at h
    simp only [hsum, @norm_sq_eq_re_inner ℂ, RCLike.re_to_complex]
    rw [h, hT, show ((2 : ℂ) ^ Fintype.card ι) = (((2 : ℝ) ^ Fintype.card ι : ℝ) : ℂ) by norm_cast,
      Complex.re_ofReal_mul]
    simp [Complex.re_sum]
  rw [hre, mul_comm (2 : ℝ), mul_assoc]
  gcongr
  calc ∑ a, ∑ b, (‖v' a b‖ ^ 2 + (⟪v' b a, v' a b⟫_ℂ).re)
      ≤ ∑ a, ∑ b, (‖v' a b‖ ^ 2 + (‖v' a b‖ ^ 2 + ‖v' b a‖ ^ 2) / 2) := by
        gcongr with a _ b _
        refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
        nlinarith [sq_nonneg (‖v' a b‖ - ‖v' b a‖)]
    _ = 2 * ∑ a, ∑ b, ‖v' a b‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, add_div, ← Finset.sum_div]
        rw [Finset.sum_comm (f := fun a b => ‖v' b a‖ ^ 2)]
        ring
    _ ≤ 2 * ∑ a, ∑ b, ‖v a b‖ ^ 2 := by
        gcongr with a _ b _
        simp only [hv']
        split_ifs <;> simp

end Signs

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M]

section Quantise

variable {ι : Type} [Fintype ι] [DecidableEq ι] (φ : Matrix ι ι ℂ →⋆ₐ[ℂ] M)

/-- The rank one projection of a matrix algebra along a vector of signs. -/
def signProjection (ε : ι → Bool) : Matrix ι ι ℂ :=
  (Fintype.card ι : ℂ)⁻¹ • vecMulVec (fun a => sign (ε a)) fun a => sign (ε a)

theorem isStarProjection_signProjection [Nonempty ι] (ε : ι → Bool) :
    IsStarProjection (signProjection ε) := by
  constructor
  · rw [IsIdempotentElem, signProjection, smul_mul_smul_comm, vecMulVec_mul_vecMulVec]
    have hdot : (fun a => sign (ε a)) ⬝ᵥ (fun a => sign (ε a)) = (Fintype.card ι : ℂ) := by
      simp [dotProduct, sign_mul_self]
    ext a b
    simp only [hdot, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    have : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    field_simp
  · rw [isSelfAdjoint_iff, signProjection, star_smul, star_eq_conjTranspose,
      conjTranspose_vecMulVec, star_inv₀, star_natCast]
    simp [star_sign, Pi.star_def]

omit [DecidableEq ι] in
theorem trace_signProjection [Nonempty ι] (ε : ι → Bool) : (signProjection ε).trace = 1 := by
  simp [signProjection, Matrix.trace, sign_mul_self, vecMulVec_apply]

theorem sum_signProjection :
    ∑ ε : ι → Bool, signProjection ε =
      ((Fintype.card ι : ℂ)⁻¹ * 2 ^ Fintype.card ι) • (1 : Matrix ι ι ℂ) := by
  ext a b
  simp only [signProjection, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
    ← Finset.mul_sum, sum_sign_mul, Matrix.one_apply]
  split_ifs <;> simp

theorem signProjection_mul_single_mul (ε : ι → Bool) (a b : ι) :
    signProjection ε * single a b (1 : ℂ) * signProjection ε =
      ((Fintype.card ι : ℂ)⁻¹ * (sign (ε a) * sign (ε b))) • signProjection ε := by
  ext i j
  simp only [signProjection, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Matrix.mul_apply,
    single_apply, ite_and]
  simp
  ring

/-- Averaged over the signs, the sign projections compress an element nearly to its expectation
onto the commutant of the matrix algebra. -/
theorem sum_norm_toL2_signProjection_sq_le [Nonempty ι] (y : M) :
    ∑ ε : ι → Bool, ‖toL2 (φ (signProjection ε) * y * φ (signProjection ε) -
        commutantAverage φ y * φ (signProjection ε))‖ ^ 2 ≤
      (Fintype.card ι : ℝ)⁻¹ * 2 ^ Fintype.card ι *
        (2 / Fintype.card ι * ‖toL2 y‖ ^ 2) := by
  set N : ℂ := (Fintype.card ι : ℂ) with hN
  set z : (ι → Bool) → M := fun ε =>
    ∑ a, ∑ b, if a = b then 0 else (sign (ε a) * sign (ε b)) • commutantCoeff φ a b y with hz
  have hzc : ∀ ε X, Commute (φ X) (z ε) := fun ε X =>
    Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ => by
      split_ifs
      · exact Commute.zero_right _
      · exact (commute_commutantCoeff φ a b y X).smul_right _
  have hid : ∀ ε, φ (signProjection ε) * y * φ (signProjection ε) -
      commutantAverage φ y * φ (signProjection ε) = N⁻¹ • (φ (signProjection ε) * z ε) := by
    intro ε
    set q := φ (signProjection ε) with hq
    have hterm : ∀ a b, q * (φ (single a b 1) * commutantCoeff φ a b y) * q =
        (N⁻¹ * (sign (ε a) * sign (ε b))) • (q * commutantCoeff φ a b y) := fun a b => by
      rw [mul_assoc q, mul_assoc (φ _), ← (commute_commutantCoeff φ a b y _).eq, ← mul_assoc,
        ← mul_assoc, hq, ← map_mul, ← map_mul, signProjection_mul_single_mul, map_smul,
        smul_mul_assoc]
    conv_lhs => arg 1; rw [← sum_map_single_mul_commutantCoeff φ y, Finset.mul_sum, Finset.sum_mul]
    rw [← (commute_commutantAverage φ y _).eq, commutantAverage_eq_sum_coeff, mul_smul_comm,
      Finset.mul_sum]
    simp only [hz, Finset.mul_sum, Finset.sum_mul, hterm, Finset.smul_sum, mul_ite, mul_zero,
      smul_ite, smul_zero, mul_smul_comm, smul_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a), ← Finset.sum_erase_add _ (fun b =>
      if a = b then 0 else _) (Finset.mem_univ a), sign_mul_self, mul_one, if_pos rfl,
      add_zero, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun b hb => by rw [if_neg (Finset.ne_of_mem_erase hb).symm]
  have hnorm : ∀ ε, ‖toL2 (φ (signProjection ε) * z ε)‖ ^ 2 =
      (Fintype.card ι : ℝ)⁻¹ * ‖toL2 (z ε)‖ ^ 2 := fun ε => by
    have hp := (isStarProjection_signProjection ε).map φ
    rw [norm_toL2_sq, norm_toL2_sq, star_mul, hp.isSelfAdjoint.star_eq,
      show star (z ε) * φ (signProjection ε) * (φ (signProjection ε) * z ε) =
        star (z ε) * (φ (signProjection ε) * φ (signProjection ε) * z ε) by simp only [mul_assoc],
      hp.isIdempotentElem.eq, (hzc ε _).eq, ← mul_assoc, tr_mul_comm,
      tr_map_mul_of_commute φ (fun X => ?_), trace_signProjection, mul_one]
    · rw [show (Fintype.card ι : ℂ)⁻¹ = (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) by simp,
        Complex.re_ofReal_mul]
    · have h := (hzc ε (star X)).star_star
      rw [← map_star, star_star] at h
      exact h.mul_right (hzc ε X)
  have hsum := sum_norm_sq_offDiag_le fun a b => toL2 (commutantCoeff φ a b y)
  rw [sum_norm_toL2_commutantCoeff_sq φ y] at hsum
  have hzL : ∀ ε, toL2 (z ε) = ∑ a, ∑ b, if a = b then 0 else
      (sign (ε a) * sign (ε b)) • toL2 (commutantCoeff φ a b y) := fun ε => by
    simp only [hz, map_sum, apply_ite toL2, map_zero, map_smul]
  simp only [hid, map_smul, norm_smul, mul_pow, hnorm, ← Finset.mul_sum, hzL]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity))
    (by positivity)).trans_eq ?_
  have : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp [hN]
  field_simp

end Quantise

variable [IIOneFactor M]

/-- Averages of the conjugates of an element of `S i` by unitaries of `S n` come near its
expectation onto the relative commutant. -/
theorem exists_mem_convexHull_near_condExp {S : ℕ → Subfactor M} {i n : ℕ}
    (hni : (S n : Set M) ⊆ S i) {y a : M} (hy : y ∈ S i)
    (ha : IsTraceExpectation tr (relComm S i n) y a) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ convexHull ℝ ((fun u => u * y * star u) '' {u | u ∈ unitary M ∧ u ∈ S n}),
      ‖toL2 (z - a)‖ < ε := by
  let _ : InnerProductSpace ℝ (L2 M) := InnerProductSpace.rclikeToReal ℂ (L2 M)
  set U : Set M := {u | u ∈ unitary M ∧ u ∈ S n} with hU
  set C := convexHull ℝ ((fun u => u * y * star u) '' U) with hC
  set K : Set (L2 M) := closure (toL2 '' C) with hK
  have hy0 : y ∈ C := subset_convexHull ℝ _ ⟨1, ⟨one_mem _, one_mem _⟩, by simp⟩
  have hmem : ∀ z ∈ C, (z ∈ S i ∧ ‖z‖ ≤ ‖y‖) ∧ ∀ r ∈ relComm S i n, tr (r * z) = tr (r * y) := by
    intro z hz
    refine convexHull_min (t := {z | (z ∈ S i ∧ ‖z‖ ≤ ‖y‖) ∧ ∀ r ∈ relComm S i n,
      tr (r * z) = tr (r * y)}) ?_ ?_ hz
    · rintro _ ⟨u, ⟨hu, huS⟩, rfl⟩
      refine ⟨⟨mul_mem (mul_mem (hni huS) hy) (star_mem (hni huS)), le_of_eq ?_⟩, fun r hr => ?_⟩
      · rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu),
          CStarRing.norm_mem_unitary_mul _ hu]
      · show tr (r * (u * y * star u)) = _
        rw [show r * (u * y * star u) = r * u * (y * star u) by simp only [mul_assoc],
          ← (mem_relComm_iff.1 hr).2 u huS, mul_assoc u, tr_mul_comm, mul_assoc r, mul_assoc y,
          Unitary.star_mul_self_of_mem hu, mul_one]
    · intro z hz w hw s t hs ht hst
      refine ⟨⟨?_, ?_⟩, fun r hr => ?_⟩
      · rw [← Complex.coe_smul s, ← Complex.coe_smul t]
        exact add_mem (SMulMemClass.smul_mem _ hz.1.1) (SMulMemClass.smul_mem _ hw.1.1)
      · exact mem_closedBall_zero_iff.1 (convex_closedBall (0 : M) ‖y‖
          (mem_closedBall_zero_iff.2 hz.1.2) (mem_closedBall_zero_iff.2 hw.1.2) hs ht hst)
      · rw [mul_add, mul_smul_comm, mul_smul_comm, map_add, LinearMap.map_smul_of_tower,
          LinearMap.map_smul_of_tower, hz.2 r hr, hw.2 r hr, ← add_smul, hst, one_smul]
  obtain ⟨ξ, hξK, hξ⟩ := exists_norm_eq_iInf_of_complete_convex
    (K := K) ⟨_, subset_closure ⟨y, hy0, rfl⟩⟩ isClosed_closure.isComplete
    ((convex_convexHull ℝ _).linear_image
      ((toL2 : M →ₗ[ℂ] L2 M).restrictScalars ℝ)).closure (0 : L2 M)
  simp only [zero_sub, norm_neg] at hξ
  have hmin : ∀ η ∈ K, ‖ξ‖ ≤ ‖η‖ := fun η hη => by
    rw [hξ]
    exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨η, hη⟩ : K)
  have hfix : ∀ u ∈ U, leftMul u (rightMul (star u) ξ) = ξ := by
    intro u hu
    set η := leftMul u (rightMul (star u) ξ) with hη
    have hηK : η ∈ K := by
      refine map_mem_closure (f := fun ζ : L2 M => leftMul u (rightMul (star u) ζ)) (by fun_prop)
        hξK ?_
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨u * z * star u, ?_, ?_⟩
      · have h : ((LinearMap.mulRight ℂ (star u)).comp (LinearMap.mulLeft ℂ u)).restrictScalars ℝ ''
            C ⊆ C := by
          rw [hC, LinearMap.image_convexHull]
          refine convexHull_mono ?_
          rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
          exact ⟨u * v, ⟨mul_mem hu.1 hv.1, mul_mem hu.2 hv.2⟩, by simp [mul_assoc]⟩
        exact h ⟨z, hz, rfl⟩
      · show _ = leftMul u (rightMul (star u) (toL2 z))
        rw [rightMul_toL2, leftMul_toL2, ← mul_assoc]
    have heq : ‖η‖ = ‖ξ‖ := by
      rw [hη, norm_leftMul_apply_of_unitary hu.1,
        norm_rightMul_apply_of_unitary (Unitary.star_mem hu.1)]
    by_contra hne
    have hmid := hmin _ (((convex_convexHull ℝ _).linear_image
      ((toL2 : M →ₗ[ℂ] L2 M).restrictScalars ℝ)).closure hηK hξK (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    rw [← smul_add, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hmid
    have hpar := parallelogram_law_with_norm ℂ η ξ
    rw [heq] at hpar
    have hpos : 0 < ‖η - ξ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    nlinarith [norm_nonneg (η + ξ), norm_nonneg ξ]
  obtain ⟨_, hzK, hlim⟩ := mem_closure_iff_seq_limit.1 hξK
  choose z hz hzx using hzK
  replace hlim := hlim.congr fun m => (hzx m).symm
  obtain ⟨b, -, hb⟩ := exists_tendsto_toL2_of_le (fun m => (hmem _ (hz m)).1.2) hlim.cauchySeq
  obtain rfl : toL2 b = ξ := tendsto_nhds_unique hb hlim
  have hbS : b ∈ S i := by
    have hbm : toL2 b ∈ (S i).l2Subspace := by
      rw [← SetLike.mem_coe, l2Subspace_eq_closure]
      exact mem_closure_of_tendsto hb (Eventually.of_forall fun m =>
        ⟨⟨z m, (hmem _ (hz m)).1.1⟩, rfl⟩)
    have h := (S i).toL2_condExp b
    rw [Submodule.starProjection_eq_self_iff.2 hbm] at h
    rw [← toL2_injective h]
    exact ((S i).condExp b).2
  have hcomm : ∀ w ∈ S n, w * b = b * w := by
    intro w hw
    obtain ⟨v, c, hvc, -⟩ := CStarAlgebra.exists_sum_four_unitary (⟨w, hw⟩ : S n)
    have hw' : w = ∑ j, c j • ((v j : S n) : M) := by
      simpa using congrArg Subtype.val hvc
    rw [hw', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, mul_smul_comm]
    congr 1
    have hvu : ((v j : S n) : M) ∈ unitary M := Unitary.mem_iff.2
      ⟨congrArg Subtype.val (Unitary.star_mul_self_of_mem (v j).2),
        congrArg Subtype.val (Unitary.mul_star_self_of_mem (v j).2)⟩
    have h := hfix _ ⟨hvu, (v j : S n).2⟩
    rw [rightMul_toL2, leftMul_toL2] at h
    have h2 := congrArg (· * ((v j : S n) : M)) (toL2_injective h)
    simpa [mul_assoc, Unitary.star_mul_self_of_mem hvu] using h2
  have hbr : b ∈ relComm S i n := mem_relComm_iff.2 ⟨hbS, hcomm⟩
  have hbtr : ∀ r ∈ relComm S i n, tr (r * b) = tr (r * y) := fun r hr => by
    have h1 := ((innerSL ℂ (toL2 (star r))).continuous.tendsto _).comp hb
    simp only [Function.comp_def, innerSL_apply_apply, inner_toL2, star_star] at h1
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun m => ((hmem _ (hz m)).2 r hr).symm)
  have hba : b = a := by
    refine sub_eq_zero.1 (eq_zero_of_trace_star_mul_self_re_le_zero (le_of_eq ?_))
    rw [mul_sub, map_sub, hbtr _ (star_mem (sub_mem hbr ha.1)),
      ha.2 _ (star_mem (sub_mem hbr ha.1)), sub_self, Complex.zero_re]
  obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.1 hb ε hε).exists
  exact ⟨z m, hz m, by rw [← hba, map_sub, ← dist_eq_norm]; exact hm⟩

/-- The matrix algebras near a suitable finite subset of `S n` average `y` nearly to its
expectation onto the relative commutant. -/
theorem exists_finset_commutantAverage_near {S : ℕ → Subfactor M} {i n : ℕ}
    (hni : (S n : Set M) ⊆ S i) {y a : M} (hy : y ∈ S i)
    (ha : IsTraceExpectation tr (relComm S i n) y a) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : Finset M) (θ : ℝ), 0 < θ ∧ (∀ g ∈ G, g ∈ S n) ∧
      ∀ (N : ℕ) (φ : Matrix (Fin N) (Fin N) ℂ →⋆ₐ[ℂ] M), N ≠ 0 → (∀ X, φ X ∈ S n) →
        (∀ g ∈ G, ∃ X, twoNorm (g - φ X) < θ) →
          ‖toL2 (commutantAverage φ y - a)‖ ≤ ε := by
  classical
  obtain ⟨z, hz, hza⟩ := exists_mem_convexHull_near_condExp hni hy ha (half_pos hε)
  set η := ε / 2 with hη
  have key : ∃ (G : Finset M) (θ : ℝ), 0 < θ ∧ (∀ g ∈ G, g ∈ S n) ∧
      ∀ (N : ℕ) (φ : Matrix (Fin N) (Fin N) ℂ →⋆ₐ[ℂ] M), N ≠ 0 →
        (∀ g ∈ G, ∃ X, twoNorm (g - φ X) < θ) →
          ‖toL2 (commutantAverage φ z - commutantAverage φ y)‖ ≤ η := by
    refine convexHull_min (t := {z | ∃ (G : Finset M) (θ : ℝ), 0 < θ ∧ (∀ g ∈ G, g ∈ S n) ∧
      ∀ (N : ℕ) (φ : Matrix (Fin N) (Fin N) ℂ →⋆ₐ[ℂ] M), N ≠ 0 →
        (∀ g ∈ G, ∃ X, twoNorm (g - φ X) < θ) →
          ‖toL2 (commutantAverage φ z - commutantAverage φ y)‖ ≤ η}) ?_ ?_ hz
    · rintro _ ⟨u, ⟨hu, huS⟩, rfl⟩
      refine ⟨{u}, η / (2 * ‖y‖ + 1), by positivity, by simpa using huS, fun N φ hN happ => ?_⟩
      obtain ⟨X, hX⟩ := happ u (Finset.mem_singleton_self u)
      have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hN)
      refine (norm_toL2_commutantAverage_conj_sub_le φ hu y X).trans ?_
      rw [norm_toL2]
      refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) hX.le (Real.sqrt_nonneg _)
        (by positivity)).trans_eq ?_
      field_simp
    · rintro v ⟨G, θ, hθ, hG, hv⟩ w ⟨G', θ', hθ', hG', hw⟩ s t hs ht hst
      refine ⟨G ∪ G', min θ θ', lt_min hθ hθ',
          fun g hg => (Finset.mem_union.1 hg).elim (hG g) (hG' g),
        fun N φ hN happ => ?_⟩
      have h1 := hv N φ hN fun g hg => (happ g (Finset.mem_union_left _ hg)).imp fun X hX =>
        hX.trans_le (min_le_left _ _)
      have h2 := hw N φ hN fun g hg => (happ g (Finset.mem_union_right _ hg)).imp fun X hX =>
        hX.trans_le (min_le_right _ _)
      have hsplit : commutantAverage φ (s • v + t • w) - commutantAverage φ y =
          (s : ℂ) • (commutantAverage φ v - commutantAverage φ y) +
            (t : ℂ) • (commutantAverage φ w - commutantAverage φ y) := by
        rw [map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, ← Complex.coe_smul,
          ← Complex.coe_smul t, smul_sub, smul_sub, sub_add_sub_comm, ← add_smul,
          ← Complex.ofReal_add, hst, Complex.ofReal_one, one_smul]
      rw [hsplit, map_add, map_smul, map_smul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs,
        Real.norm_of_nonneg ht]
      calc _ ≤ s * η + t * η := add_le_add (mul_le_mul_of_nonneg_left h1 hs)
            (mul_le_mul_of_nonneg_left h2 ht)
        _ = η := by rw [← add_mul, hst, one_mul]
  obtain ⟨G, θ, hθ, hG, hφ⟩ := key
  refine ⟨G, θ, hθ, hG, fun N φ hN hmem happ => ?_⟩
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hN)
  have haE : commutantAverage φ a = a :=
    commutantAverage_of_commute φ fun X => (mem_relComm_iff.1 ha.1).2 _ (hmem X)
  have hsplit : commutantAverage φ y - a =
      -(commutantAverage φ z - commutantAverage φ y) + commutantAverage φ (z - a) := by
    rw [map_sub, haE]; abel
  rw [hsplit, map_add, map_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, show ε = η + η by ring]
  exact add_le_add (hφ N φ hN happ) ((norm_toL2_commutantAverage_le φ _).trans hza.le)

/-- Local quantisation: projections of small equal trace averaging to a scalar, which on the
average compress given elements to their expectations on the relative commutant. -/
theorem IsAmenableTunnel.exists_quantization {S : ℕ → Subfactor M} {e : ℕ → M} {lam : ℝ}
    (h : IsAmenableTunnel S e lam) {i n : ℕ} (hin : i ≤ n) {r : ℕ} (y a : Fin r → M)
    (hy : ∀ k, y k ∈ S i) (ha : ∀ k, IsTraceExpectation tr (relComm S i n) (y k) (a k))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c : ℕ) (t : ℝ) (q : Fin c → M), c ≠ 0 ∧ 0 < t ∧ t ≤ δ ∧
      (∀ j, q j ∈ S n ∧ IsStarProjection (q j) ∧ (tr (q j)).re = t) ∧
      ∑ j, q j = ((c * t : ℝ) : ℂ) • 1 ∧
      ∑ j, ∑ k, twoNorm (q j * y k * q j - a k * q j) ^ 2 ≤ δ * (c * t) := by
  classical
  have hni : (S n : Set M) ⊆ S i := antitone_nat_of_succ_le (f := fun j => (S j : Set M))
    h.antitone hin
  choose G θ hθ hG hnear using fun k => exists_finset_commutantAverage_near hni (hy k) (ha k)
    (show 0 < Real.sqrt (δ / (4 * (r + 1))) from Real.sqrt_pos.2 (by positivity))
  obtain ⟨θ₀, hθ₀, hθ₀'⟩ : ∃ θ₀ > (0 : ℝ), ∀ k, θ₀ ≤ θ k := by
    rcases isEmpty_or_nonempty (Fin r) with hr | hr
    · exact ⟨1, one_pos, fun k => hr.elim k⟩
    · obtain ⟨k₀, hk₀⟩ := Finite.exists_min θ
      exact ⟨θ k₀, hθ k₀, hk₀⟩
  obtain ⟨K, hK⟩ := h.approx n (Finset.univ.biUnion G)
    (fun x hx => by obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hx; exact hG k x hk) θ₀ hθ₀
  set Y := ∑ k, ‖toL2 (y k)‖ ^ 2 with hY
  obtain ⟨L, hL⟩ := exists_nat_gt ((8 * Y + 1) / δ)
  set N := max K L + 1 with hN
  have hNY : (8 * Y + 1) / δ ≤ (N : ℝ) := hL.le.trans (by
    rw [hN]; push_cast; exact le_add_of_le_of_nonneg (le_max_right _ _) zero_le_one)
  obtain ⟨φ, hφ, happ⟩ := hK N ((le_max_left K L).trans (Nat.le_succ _)) (Nat.succ_ne_zero _)
  have hE : ∀ k, ‖toL2 (commutantAverage φ (y k) - a k)‖ ^ 2 ≤ δ / (4 * (r + 1)) := fun k => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hnear k N φ (Nat.succ_ne_zero _) hφ fun g hg =>
      (happ g (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hg⟩)).imp fun X hX =>
        hX.trans_le (hθ₀' k)) 2).trans_eq (Real.sq_sqrt (by positivity))
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.succ_pos _)
  let idx := (Fintype.equivFin (Fin N → Bool)).symm
  refine ⟨Fintype.card (Fin N → Bool), (N : ℝ)⁻¹, fun j => φ (signProjection (idx j)),
    Fintype.card_ne_zero, inv_pos.2 hNpos, ?_, fun j => ⟨hφ _,
      (isStarProjection_signProjection _).map φ, ?_⟩, ?_, ?_⟩
  · have h8 : 1 / δ ≤ (N : ℝ) := le_trans (by gcongr; linarith [show 0 ≤ Y by positivity]) hNY
    rw [inv_le_iff_one_le_mul₀ hNpos]
    rw [div_le_iff₀ hδ] at h8
    linarith
  · rw [tr_map_matrix, trace_signProjection]; simp
  · rw [Equiv.sum_comp idx (fun ε => φ (signProjection ε)), ← map_sum, sum_signProjection,
      map_smul, map_one]
    simp [mul_comm]
  · rw [Equiv.sum_comp idx (fun ε => ∑ k, twoNorm (φ (signProjection ε) * y k *
      φ (signProjection ε) - a k * φ (signProjection ε)) ^ 2), Finset.sum_comm]
    have hk : ∀ k, ∑ ε : Fin N → Bool, twoNorm (φ (signProjection ε) * y k *
        φ (signProjection ε) - a k * φ (signProjection ε)) ^ 2 ≤
          (N : ℝ)⁻¹ * 2 ^ N * (4 / N * ‖toL2 (y k)‖ ^ 2 + 2 * (δ / (4 * (r + 1)))) := by
      intro k
      set D := commutantAverage φ (y k) - a k with hD
      have hDc : ∀ X, Commute (φ X) D := fun X =>
        (commute_commutantAverage φ _ X).sub_right ((mem_relComm_iff.1 (ha k).1).2 _ (hφ X))
      have hDn : ∀ ε : Fin N → Bool, ‖toL2 (D * φ (signProjection ε))‖ ^ 2 =
          (N : ℝ)⁻¹ * ‖toL2 D‖ ^ 2 := fun ε => by
        have hp := (isStarProjection_signProjection ε).map φ
        rw [norm_toL2_sq, norm_toL2_sq, star_mul, hp.isSelfAdjoint.star_eq, tr_mul_comm,
          show D * φ (signProjection ε) * (φ (signProjection ε) * star D) =
            D * (φ (signProjection ε) * φ (signProjection ε)) * star D by simp only [mul_assoc],
          hp.isIdempotentElem.eq, ← (hDc _).eq, mul_assoc, tr_map_mul_of_commute φ fun X => ?_,
          trace_signProjection, mul_one, tr_mul_comm D, Fintype.card_fin,
          show (N : ℂ)⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]
        have h := (hDc (star X)).star_star
        rw [← map_star, star_star] at h
        exact (hDc X).mul_right h
      have hstep : ∀ ε : Fin N → Bool, twoNorm (φ (signProjection ε) * y k *
          φ (signProjection ε) - a k * φ (signProjection ε)) ^ 2 ≤
            2 * ‖toL2 (φ (signProjection ε) * y k * φ (signProjection ε) -
              commutantAverage φ (y k) * φ (signProjection ε))‖ ^ 2 +
            2 * ((N : ℝ)⁻¹ * ‖toL2 D‖ ^ 2) := fun ε => by
        rw [← norm_toL2, ← hDn ε, show φ (signProjection ε) * y k * φ (signProjection ε) -
          a k * φ (signProjection ε) = (φ (signProjection ε) * y k * φ (signProjection ε) -
            commutantAverage φ (y k) * φ (signProjection ε)) + D * φ (signProjection ε) by
          rw [hD, sub_mul (commutantAverage φ (y k))]; abel, map_add]
        nlinarith [norm_add_le (toL2 (φ (signProjection ε) * y k * φ (signProjection ε) -
          commutantAverage φ (y k) * φ (signProjection ε))) (toL2 (D * φ (signProjection ε))),
          norm_nonneg (toL2 (φ (signProjection ε) * y k * φ (signProjection ε) -
          commutantAverage φ (y k) * φ (signProjection ε)) + toL2 (D * φ (signProjection ε))),
          sq_nonneg (‖toL2 (φ (signProjection ε) * y k * φ (signProjection ε) -
          commutantAverage φ (y k) * φ (signProjection ε))‖ - ‖toL2 (D * φ (signProjection ε))‖)]
      refine (Finset.sum_le_sum fun ε _ => hstep ε).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hq := sum_norm_toL2_signProjection_sq_le φ (y k)
      simp only [Fintype.card_fin, Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at hq ⊢
      push_cast
      have hDk : ‖toL2 D‖ ^ 2 ≤ δ / (4 * (r + 1)) := hE k
      rw [show (4 : ℝ) / N = 2 * (2 / N) by ring]
      nlinarith [mul_le_mul_of_nonneg_left hDk (show (0 : ℝ) ≤ 2 * 2 ^ N * (N : ℝ)⁻¹ by
        positivity)]
    refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← hY, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    push_cast
    rw [mul_comm δ, mul_comm ((2 : ℝ) ^ N)]
    gcongr
    have h1 : 4 / (N : ℝ) * Y ≤ δ / 2 := by
      rw [div_le_iff₀ hδ] at hNY
      rw [div_mul_eq_mul_div, div_le_iff₀ hNpos]
      nlinarith
    have h2 : (r : ℝ) * (2 * (δ / (4 * (r + 1)))) ≤ δ / 2 := by
      rw [show (r : ℝ) * (2 * (δ / (4 * (r + 1)))) = δ / 2 * (r / (r + 1)) by field_simp; ring]
      exact mul_le_of_le_one_right (by positivity) (by
        rw [div_le_one (by positivity)]; linarith)
    linarith

end Canon.Subfactor.PopaClassification
