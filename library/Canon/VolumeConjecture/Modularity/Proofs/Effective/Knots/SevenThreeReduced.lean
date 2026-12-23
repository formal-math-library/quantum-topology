/-
The sums and twists of the knot 7₃ in four indices and in three.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.QIdentities
import Canon.VolumeConjecture.Modularity.Proofs.HighLevels
import Canon.VolumeConjecture.Modularity.Proofs.Reduced.SevenThreeData
import Canon.VolumeConjecture.Modularity.Proofs.Twist.CyclicBinomial

/-!
# The reduction of the sum of `7₃` to three indices

In the indices `(a, b, m = c + d)` the sum over `d` is a q-binomial one.  At a primitive root of
unity the finite q-binomial theorem makes the two sums equal.  At a cusp the cyclic q-binomial sum
makes the twist a constant that is not zero times the twist of the data in three indices.

## Main results

* `VolumeConjecture.ModularityAux.SevenThree.sumAt_eq_reduced`: the sums agree.
* `VolumeConjecture.ModularityAux.SevenThree.reducedSaddle_point`: so do the saddles.
* `VolumeConjecture.ModularityAux.SevenThree.exists_cuspTwist_eq_reduced`: the twists.
* `VolumeConjecture.ModularityAux.SevenThree.nonvanishingFrom_of_reduced`: the transfer.
-/

noncomputable section

open Complex Finset VolumeConjecture.Expansion
open scoped Real

open Canon (qPochhammer)

namespace VolumeConjecture.ModularityAux.SevenThree

open Expansion.SevenThree (sumData saddleData saddleData_check)
open TwistCheck (halfProd two_mul_halfProd)

/-! ### The exponents -/

/-- The exponents of a term in four indices. -/
theorem exponents_int (a b e d : ℤ) :
    powerExponent sumData ![a, b, e, d] =
        halfProd a - a * b - b * b - b + 2 * b * e + b * d - halfProd e + e - e * d + d ∧
      signExponent sumData ![a, b, e, d] = a + 2 * b - 3 * e - 2 * d := by
  have ha := congrArg (Int.cast : ℤ → ℚ) (two_mul_halfProd a)
  have he := congrArg (Int.cast : ℤ → ℚ) (two_mul_halfProd e)
  push_cast at ha he
  constructor <;> apply Int.cast_injective (α := ℚ)
  · rw [(isSplittable.rootPhase _).1]
    simp [sumData, Fin.sum_univ_four]
    linear_combination (-1 / 2 : ℚ) * ha + (1 / 2 : ℚ) * he
  · rw [(isSplittable.rootPhase _).2]
    simp [sumData, Fin.sum_univ_four]
    ring

/-- The exponents of a term in three indices. -/
theorem reducedExponents (a b m : ℤ) :
    powerExponent reducedData ![a, b, m] = halfProd a - a * b - b * b - b + b * m + m ∧
      signExponent reducedData ![a, b, m] = a + 2 * b - 2 * m := by
  have ha := congrArg (Int.cast : ℤ → ℚ) (two_mul_halfProd a)
  push_cast at ha
  constructor
  · rw [powerExponent, show ∑ i, ∑ j, reducedData.quad i j * ![a, b, m] i * ![a, b, m] j +
        ∑ i, reducedData.lin i * ![a, b, m] i =
          ((halfProd a - a * b - b * b - b + b * m + m : ℤ) : ℚ) by
      simp [reducedData, Fin.sum_univ_three]
      linear_combination (-1 / 2 : ℚ) * ha, Int.floor_intCast]
  · rw [signExponent, show 2 * ∑ i, reducedData.linN i * ![a, b, m] i =
        ((a + 2 * b - 2 * m : ℤ) : ℚ) by
      simp [reducedData, Fin.sum_univ_three]
      ring, Int.floor_intCast]

/-- The exponents of the deformation in three indices. -/
theorem reducedSlopeExponent_eq (a b m : ℤ) :
    slopeExponent reducedData ![a, b, m] 0 = a - b ∧
      slopeExponent reducedData ![a, b, m] 1 = m - a - 2 * b ∧
      slopeExponent reducedData ![a, b, m] 2 = b := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [slopeExponent, Int.floor_eq_iff] <;>
    constructor <;> simp [reducedData, Fin.sum_univ_three] <;> linarith

/-! ### The sum at a root of unity -/

/-- The sum over the range in three indices is an iterated sum. -/
theorem sum_reducedIndices {M : Type*} [AddCommMonoid M] (N : ℕ) (f : (Fin 3 → ℤ) → M) :
    ∑ k ∈ reducedData.indices N, f k =
      ∑ b ∈ range N, ∑ a ∈ range (b + 1), ∑ m ∈ range (b + 1), f ![(a : ℤ), b, m] := by
  have hmem : ∀ k : Fin 3 → ℤ, k ∈ reducedData.indices N ↔
      0 ≤ k 0 ∧ k 0 ≤ k 1 ∧ 0 ≤ k 2 ∧ k 2 ≤ k 1 ∧ k 1 < N := fun k => by
    simp only [DilogData.indices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ico,
      Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, reducedData, DilogTerm.index,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
      Matrix.cons_val_fin_one, Fin.succ_zero_eq_one]
    simp
    omega
  simp only [sum_sigma']
  symm
  refine sum_nbij' (fun i => ![(i.2.1 : ℤ), i.1, i.2.2])
    (fun k => ⟨(k 1).toNat, (k 0).toNat, (k 2).toNat⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨b, a, m⟩ h
    simp [hmem] at h ⊢
    omega
  · intro k h
    simp [hmem] at h ⊢
    omega
  · rintro ⟨b, a, m⟩ -
    simp
  · intro k h
    simp [hmem] at h
    funext i
    fin_cases i <;> simp <;> omega
  · intros
    rfl

/-- A product of the binomial sum at a power of the root. -/
theorem prod_one_sub_mul_qPochhammer {K : Type*} [Field K] {q : K} (hq : q ≠ 0) {m b : ℕ}
    (h : m ≤ b) :
    (∏ r ∈ range m, (1 - (q ^ b)⁻¹ * q ^ r)) * qPochhammer q (b - m) =
      (-1) ^ m * q ^ ((tri m : ℤ) - b * m) * qPochhammer q b := by
  induction m with
  | zero => simp [tri]
  | succ i ih =>
    have ih := ih (by omega)
    rw [show b - i = b - (i + 1) + 1 by omega, Canon.Kashaev.qPochhammer_succ] at ih
    have e : (q ^ b)⁻¹ * q ^ i = q ^ ((i : ℤ) - b) := by
      rw [zpow_sub₀ hq, zpow_natCast, zpow_natCast, div_eq_mul_inv, mul_comm]
    have e' : q ^ ((i : ℤ) - b) * q ^ (b - (i + 1) + 1) = 1 := by
      rw [← zpow_natCast q (b - (i + 1) + 1), ← zpow_add₀ hq,
        show (i : ℤ) - b + ((b - (i + 1) + 1 : ℕ) : ℤ) = 0 by omega, zpow_zero]
    have ht : (tri (i + 1) : ℤ) - b * ((i + 1 : ℕ) : ℤ) =
        ((tri i : ℤ) - b * i) + ((i : ℤ) - b) := by
      have := two_mul_tri i
      have := two_mul_tri (i + 1)
      push_cast at *
      linarith
    rw [prod_range_succ, e, pow_succ, ht, zpow_add₀ hq]
    linear_combination (-(q ^ ((i : ℤ) - b))) * ih -
      ((∏ r ∈ range i, (1 - (q ^ b)⁻¹ * q ^ r)) * qPochhammer q (b - (i + 1))) * e'

/-- **The sums agree** at every primitive root. -/
theorem sumAt_eq_reduced {N : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z N) :
    sumAt sumData N z = sumAt reducedData N z := by
  rw [sumAt, sumAt, sum_indices, sum_reducedIndices]
  refine sum_congr rfl fun b hb => sum_congr rfl fun a _ => ?_
  rw [mem_range] at hb
  have hz0 : z ≠ 0 := hz.ne_zero (by omega)
  rw [sum_congr rfl fun c hc => by rw [show b - c + 1 = b + 1 - c by
      have := mem_range.1 hc; omega],
    ← sum_range_diag_flip (b + 1) (fun c d => summandAt sumData N ![(a : ℤ), b, c, d] z)]
  refine sum_congr rfl fun m hm => ?_
  rw [mem_range] at hm
  set P : ℤ := halfProd a - a * b - b * b - b + 2 * b * m + m - halfProd m
  have key : ∀ d ∈ range (m + 1),
      summandAt sumData N ![(a : ℤ), b, ((m + 1 - 1 - d : ℕ) : ℤ),
          ((m - (m + 1 - 1 - d) : ℕ) : ℤ)] z =
        qPochhammer z b ^ 2 / qPochhammer z a * ((-1) ^ a * (-1) ^ m * z ^ P) *
          ((-1) ^ d * z ^ d.choose 2 * ((z ^ b)⁻¹) ^ d /
            (qPochhammer z d * qPochhammer z (m - d))) := fun d hd => by
    rw [mem_range] at hd
    rw [show m + 1 - 1 - d = m - d by omega, show m - (m - d) = d by omega, summandAt,
      (exponents_int _ _ _ _).1, (exponents_int _ _ _ _).2]
    have hp : halfProd (a : ℤ) - (a : ℤ) * b - (b : ℤ) * b - b + 2 * b * ((m - d : ℕ) : ℤ) +
        b * d - halfProd ((m - d : ℕ) : ℤ) + ((m - d : ℕ) : ℤ) - ((m - d : ℕ) : ℤ) * d + d =
        P + halfProd d + -((b : ℤ) * d) := by
      simp only [P, Nat.cast_sub (show d ≤ m by omega)]
      linarith [two_mul_halfProd ((m : ℤ) - d), two_mul_halfProd (m : ℤ),
        two_mul_halfProd (d : ℤ)]
    have hs : (-1 : ℂ) ^ ((a : ℤ) + 2 * b - 3 * ((m - d : ℕ) : ℤ) - 2 * d) =
        (-1) ^ a * (-1) ^ m * (-1) ^ d := by
      rw [show (a : ℤ) + 2 * b - 3 * ((m - d : ℕ) : ℤ) - 2 * d =
        ((a + m + d : ℕ) : ℤ) + 2 * ((b : ℤ) - 2 * m) by omega, zpow_add₀ (by simp), zpow_mul,
        zpow_natCast, pow_add, pow_add]
      simp
    rw [hp, hs, zpow_add₀ hz0, zpow_add₀ hz0, zpow_neg,
      TwistCheck.TwistPoint.halfProd_natCast d, zpow_natCast,
      show Nat.div (Nat.mul d (Nat.sub d 1)) 2 = d.choose 2 from (Nat.choose_two_right d).symm,
      show (b : ℤ) * d = ((b * d : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, inv_pow, ← pow_mul]
    generalize z ^ P = Z
    show (∏ j : Fin 6, _) * _ = _
    simp [sumData, DilogTerm.index, Fin.prod_univ_six, Fin.sum_univ_four]
    ring
  rw [← sum_range_reflect, sum_congr rfl key, ← mul_sum,
    sum_div_qPochhammer_eq_prod hz (show m < N by omega), summandAt, (reducedExponents _ _ _).1,
    (reducedExponents _ _ _).2]
  have hne : qPochhammer z (b - m) ≠ 0 := Canon.Kashaev.qPochhammer_ne_zero hz (by omega)
  have hs : (-1 : ℂ) ^ ((a : ℤ) + 2 * b - 2 * m) = (-1) ^ a := by
    rw [show (a : ℤ) + 2 * b - 2 * m = (a : ℤ) + 2 * ((b : ℤ) - m) by ring, zpow_add₀ (by simp),
      zpow_mul]
    simp
  have hp : halfProd (a : ℤ) - a * b - b * b - b + b * m + m =
      P + ((tri m : ℤ) - b * m) := by
    have : (tri m : ℤ) = halfProd m := (TwistCheck.TwistPoint.halfProd_natCast m).symm
    rw [this]
    ring
  rw [hs, hp, zpow_add₀ hz0, eq_div_of_mul_eq hne (prod_one_sub_mul_qPochhammer hz0
    (show m ≤ b by omega))]
  have h1 : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hidx : ((b : ℤ) - m).toNat = b - m := by omega
  generalize z ^ P = Z, z ^ ((tri m : ℤ) - b * m) = Y
  show _ = (∏ j : Fin 5, _) * _
  simp [reducedData, DilogTerm.index, Fin.prod_univ_five, Fin.sum_univ_three, ← sub_eq_add_neg,
    hidx]
  linear_combination (qPochhammer z b ^ 3 * (qPochhammer z a)⁻¹ * (qPochhammer z m)⁻¹ *
    (qPochhammer z (b - m))⁻¹ * (-1) ^ a * Z * Y) * h1

/-! ### The saddle -/

/-- The saddle in three indices is that in four. -/
theorem reducedSaddle_point {u : ℂ} (hu : saddleData.root.IsRoot u) :
    reducedSaddle.point u = ![saddleData.point u 0, saddleData.point u 1,
      saddleData.point u 2 + saddleData.point u 3] := by
  have h := saddleData_check
  simp only [SaddleData.check, Bool.and_eq_true, decide_eq_true_eq] at h
  have hne : ∀ k, coeffValue u (saddleData.expFrac k).1 ≠ 0 ∧
      coeffValue u (saddleData.expFrac k).2 ≠ 0 := fun k =>
    ⟨(hu.contains_eltBall _).ne_zero (h.1.1.2 k).1, (hu.contains_eltBall _).ne_zero (h.1.1.2 k).2⟩
  have hf : fracValue u (reducedSaddle.expFrac 2) =
      fracValue u (saddleData.expFrac 2) * fracValue u (saddleData.expFrac 3) := by
    rw [fracValue, fracValue, fracValue, div_mul_div_comm,
      div_eq_div_iff (show coeffValue u (reducedSaddle.expFrac 2).2 ≠ 0 from (hne 2).2)
        (mul_ne_zero (hne 2).2 (hne 3).2)]
    simp [reducedSaddle, saddleData]
    ring
  funext k
  fin_cases k
  · rfl
  · rfl
  show reducedSaddle.point u 2 = saddleData.point u 2 + saddleData.point u 3
  have harg : (fracValue u (saddleData.expFrac 2)).arg +
      (fracValue u (saddleData.expFrac 3)).arg ∈ Set.Ioc (-π) π := by
    obtain ⟨a₁, b₁⟩ := hu.inAngle_fracBall (h.1.1.2 2).2
    obtain ⟨a₂, b₂⟩ := hu.inAngle_fracBall (h.1.1.2 3).2
    have hI : -2 ^ argPrecision < (saddleData.root.fracBall (saddleData.expFrac 2)).argInterval.1 +
          (saddleData.root.fracBall (saddleData.expFrac 3)).argInterval.1 ∧
        (saddleData.root.fracBall (saddleData.expFrac 2)).argInterval.2 +
          (saddleData.root.fracBall (saddleData.expFrac 3)).argInterval.2 ≤ 2 ^ argPrecision := by
      decide +kernel
    have hlo := mul_lt_mul_of_pos_right (Int.cast_lt (R := ℝ).2 hI.1) Real.pi_pos
    have hhi := mul_le_mul_of_nonneg_right (Int.cast_le (R := ℝ).2 hI.2) Real.pi_pos.le
    push_cast at hlo hhi
    have hP : (0 : ℝ) < 2 ^ argPrecision := by positivity
    constructor <;> nlinarith
  have hne' : ∀ k, fracValue u (saddleData.expFrac k) ≠ 0 := fun k =>
    div_ne_zero (hne k).1 (hne k).2
  rw [SaddleData.point, SaddleData.point, SaddleData.point, hf, log_mul (hne' 2) (hne' 3) harg]
  simp [reducedSaddle, saddleData, add_div]

/-! ### The twist at a cusp -/

section Twist

variable {F : Type*} [Field F] {c : ℕ} {ζ : F} {θ : Fin 4 → F}

/-- A summand of the twist in four indices. -/
theorem twistSummand_sumData (ζ : F) (θ : Fin 4 → F) (a b e d : ℤ) :
    twistSummand sumData ζ θ ![a, b, e, d] = (-1) ^ (a + 2 * b - 3 * e - 2 * d) *
      ζ ^ (halfProd a - a * b - b * b - b + 2 * b * e + b * d - halfProd e + e - e * d + d) *
      (θ 0 ^ (a - b) * θ 1 ^ (2 * e + d - a - 2 * b) * θ 2 ^ (2 * b - e - d) * θ 3 ^ (b - e)) *
      (twistProduct ζ (θ 1) 0 b ^ 2 / (twistProduct ζ (θ 0) 0 a *
        (twistProduct ζ (θ 2) 0 e * twistProduct ζ (θ 3) 0 d))) := by
  obtain ⟨s0, s1, s2, s3⟩ := slopeExponent_eq a b e d
  rw [twistSummand, (exponents_int a b e d).1, (exponents_int a b e d).2]
  congr 1
  · simp [Fin.prod_univ_four, s0, s1, s2, s3]
  · show ∏ j : Fin 6, _ = _
    simp [sumData, Fin.prod_univ_six, Fin.prod_univ_four, Fin.sum_univ_four, div_eq_mul_inv]
    ring

/-- A summand of the twist in three indices. -/
theorem twistSummand_reducedData (ζ : F) (θ : Fin 3 → F) (a b m : ℤ) :
    twistSummand reducedData ζ θ ![a, b, m] = (-1) ^ (a + 2 * b - 2 * m) *
      ζ ^ (halfProd a - a * b - b * b - b + b * m + m) *
      (θ 0 ^ (a - b) * θ 1 ^ (m - a - 2 * b) * θ 2 ^ b) *
      (twistProduct ζ (θ 1) 0 b ^ 3 / (twistProduct ζ (θ 0) 0 a * (twistProduct ζ (θ 2) 0 m *
        twistProduct ζ (θ 1 * (θ 2)⁻¹) 0 (b - m)))) := by
  obtain ⟨s0, s1, s2⟩ := reducedSlopeExponent_eq a b m
  rw [twistSummand, (reducedExponents a b m).1, (reducedExponents a b m).2]
  congr 1
  · simp [Fin.prod_univ_three, s0, s1, s2]
  · show ∏ j : Fin 5, _ = _
    simp [reducedData, Fin.prod_univ_five, Fin.prod_univ_three, Fin.sum_univ_three,
      div_eq_mul_inv, sub_eq_add_neg]
    ring

/-- The saddle equations make the sum over `c + d = m` a cyclic q-binomial one. -/
theorem isCyclicBinomial (hζ : IsPrimitiveRoot ζ c) (hc : 0 < c)
    (hθ : IsCriticalPower sumData fun i => θ i ^ c) :
    IsCyclicBinomial c ζ (θ 2) (θ 3) (θ 3 * (θ 1)⁻¹) := by
  have h0 := hθ.ne_zero
  have h1 := hθ.monomial_ne_one (0 : Fin 6)
  have h2 := hθ.monomial_ne_one (2 : Fin 6)
  have h3 := hθ.monomial_ne_one (3 : Fin 6)
  have h5 := hθ.monomial_ne_one (5 : Fin 6)
  simp [sumData, Fin.prod_univ_four] at h1 h2 h3 h5
  have n2 : 1 - θ 2 ^ c ≠ 0 := sub_ne_zero.2 (Ne.symm h2)
  have n3 : 1 - θ 3 ^ c ≠ 0 := sub_ne_zero.2 (Ne.symm h3)
  have single : (Pi.single (2 : Fin 4) (1 : ℤ) : Fin 4 → ℤ) = ![0, 0, 1, 0] ∧
      (Pi.single (3 : Fin 4) (1 : ℤ) : Fin 4 → ℤ) = ![0, 0, 0, 1] := by
    constructor <;> funext i <;> fin_cases i <;> simp
  obtain ⟨p0, p1, p2, p3⟩ := slopeExponent_eq 0 0 1 0
  obtain ⟨q0, q1, q2, q3⟩ := slopeExponent_eq 0 0 0 1
  have e2 := hθ.equation 2
  have e3 := hθ.equation 3
  rw [single.1, (exponents_int _ _ _ _).2] at e2
  rw [single.2, (exponents_int _ _ _ _).2] at e3
  simp only [Fin.prod_univ_four, p0, p1, p2, p3] at e2
  simp only [Fin.prod_univ_four, q0, q1, q2, q3] at e3
  replace e2 : (∏ j : Fin 6, _) * _ = _ := e2
  replace e3 : (∏ j : Fin 6, _) * _ = _ := e3
  simp [sumData, Fin.prod_univ_six] at e2 e3
  field_simp at e2 e3
  rw [div_eq_iff (mul_ne_zero (h0 2) (h0 3))] at e2
  rw [div_eq_iff (h0 2)] at e3
  refine ⟨hζ, hc, fun h => h0 2 (by simp [h, hc.ne']), h2, h3, fun hp => ?_, fun hp => h5 ?_, ?_⟩
  · rw [mul_pow] at hp
    have hB : θ 1 ^ c = θ 2 ^ c - 1 := by linear_combination e3 - hp
    have hB2 : θ 1 ^ c * θ 1 ^ c = θ 1 ^ c * 1 := by
      linear_combination e2 - hB - (1 - θ 2 ^ c) * hp
    exact h1 (mul_left_cancel₀ (h0 1) hB2)
  · rw [mul_pow, mul_pow, inv_pow] at hp
    field_simp [h0 1, h0 2, h0 3] at hp ⊢
    linear_combination -hp
  · rw [mul_pow, inv_pow]
    field_simp [h0 1]
    refine mul_left_cancel₀ (h0 1) (mul_left_cancel₀ (h0 2) ?_)
    linear_combination θ 1 ^ c * e2 - θ 1 ^ c * θ 1 ^ c * e3

/-- The factor of a summand that the sum over `c + d = m` leaves does not depend on `b`. -/
theorem binomialSum_constant (hζ : IsPrimitiveRoot ζ c) (hc : 0 < c)
    (hθ : IsCriticalPower sumData fun i => θ i ^ c) (b : ℕ) :
    θ 2 ^ b * twistProduct ζ (θ 1 * (θ 2)⁻¹ * (θ 3)⁻¹) 0 b *
        binomialSum c ζ (θ 2) (θ 3) (θ 3 * (θ 1)⁻¹ * ζ ^ (-(b : ℤ))) 0 =
      binomialSum c ζ (θ 2) (θ 3) (θ 3 * (θ 1)⁻¹) 0 * twistProduct ζ (θ 1) 0 b := by
  have hS := isCyclicBinomial hζ hc hθ
  set x := θ 1 * (θ 2)⁻¹ * (θ 3)⁻¹ with hxdef
  set z := θ 3 * (θ 1)⁻¹ with hzdef
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hc.ne'
  have h0 := hθ.theta_ne_zero hc
  have hx0 : x⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (mul_ne_zero (h0 1) (inv_ne_zero (h0 2)))
    (inv_ne_zero (h0 3)))
  have hzx : z * θ 2 = x⁻¹ := by
    simp only [hxdef, hzdef]
    field_simp
  have hx : x ^ c ≠ 1 := fun h => hS.shifted_ne_one (by rw [hzx, inv_pow, h, inv_one])
  have h1 : θ 1 ^ c ≠ 1 := by
    simpa [sumData, Fin.prod_univ_four] using hθ.monomial_ne_one (0 : Fin 6)
  have hzb : ∀ b : ℤ, IsCyclicBinomial c ζ (θ 2) (θ 3) (z * ζ ^ (-b)) :=
    fun b => hS.mul_root_zpow _
  induction b with
  | zero => simp [twistProduct_zero]
  | succ b ih =>
    have hdiv := (hzb b).binomialSum_div 0
    rw [show z * ζ ^ (-(b : ℤ)) * ζ⁻¹ = z * ζ ^ (-(((b + 1 : ℕ) : ℤ))) by
        rw [mul_assoc, ← zpow_sub_one₀ hζ0]; push_cast; ring_nf,
      show z * ζ ^ (-(b : ℤ)) * θ 2 * ζ ^ ((0 : ℤ) - 1) = x⁻¹ * ζ ^ (-(((b + 1 : ℕ) : ℤ))) by
        rw [← hzx, zero_sub, mul_right_comm z _ (θ 2), mul_assoc, ← zpow_add₀ hζ0]
        push_cast; ring_nf] at hdiv
    rw [pow_succ, Nat.cast_succ, twistProduct_add_one hζ hx, twistProduct_add_one hζ h1,
      zero_add]
    push_cast at hdiv
    have hy : ζ ^ ((b : ℤ) + 1) ≠ 0 := zpow_ne_zero _ hζ0
    have eA : θ 2 * (1 - x * ζ ^ ((b : ℤ) + 1)) =
        -(θ 2 * x * ζ ^ ((b : ℤ) + 1)) * (1 - x⁻¹ * ζ ^ (-((b : ℤ) + 1))) := by
      rw [zpow_neg]
      have := inv_ne_zero hx0
      rw [inv_inv] at this
      field_simp
      ring
    have eB : 1 - θ 1 * ζ ^ ((b : ℤ) + 1) =
        -(θ 2 * x * ζ ^ ((b : ℤ) + 1)) * (θ 3 - z * ζ ^ (-((b : ℤ) + 1))) := by
      rw [zpow_neg, hxdef, hzdef]
      have := h0 1
      have := h0 2
      have := h0 3
      field_simp
      ring
    linear_combination (θ 2 ^ b * twistProduct ζ x 0 b *
        binomialSum c ζ (θ 2) (θ 3) (z * ζ ^ (-((b : ℤ) + 1))) 0) * eA +
      (-(θ 2 * x * ζ ^ ((b : ℤ) + 1)) * θ 2 ^ b * twistProduct ζ x 0 b) * hdiv -
      (θ 2 ^ b * twistProduct ζ x 0 b *
        binomialSum c ζ (θ 2) (θ 3) (z * ζ ^ (-(b : ℤ))) 0) * eB +
      (1 - θ 1 * ζ ^ ((b : ℤ) + 1)) * ih

variable [CharZero F]

/-- **The twist is a constant times that in three indices**, and the constant is not zero. -/
theorem exists_cuspTwist_eq_reduced (hζ : IsPrimitiveRoot ζ c) (hc : 0 < c)
    (hθ : IsCriticalPower sumData fun i => θ i ^ c) :
    ∃ G : F, G ≠ 0 ∧ cuspTwist sumData c ζ θ =
      G * cuspTwist reducedData c ζ ![θ 0, θ 1, θ 2 * θ 3] := by
  have hS := isCyclicBinomial hζ hc hθ
  refine ⟨_, hS.binomialSum_ne_zero, ?_⟩
  set x := θ 1 * (θ 2)⁻¹ * (θ 3)⁻¹ with hxdef
  set z := θ 3 * (θ 1)⁻¹ with hzdef
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hc.ne'
  have h0 := hθ.theta_ne_zero hc
  have hx0 : x⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (mul_ne_zero (h0 1) (inv_ne_zero (h0 2)))
    (inv_ne_zero (h0 3)))
  have hzx : z * θ 2 = x⁻¹ := by
    simp only [hxdef, hzdef]
    field_simp
  have hx : x ^ c ≠ 1 := fun h => hS.shifted_ne_one (by rw [hzx, inv_pow, h, inv_one])
  have hx' : x⁻¹ ^ c ≠ 1 := by rwa [inv_pow, ne_eq, inv_eq_one]
  have hzb : ∀ b : ℤ, IsCyclicBinomial c ζ (θ 2) (θ 3) (z * ζ ^ (-b)) :=
    fun b => hS.mul_root_zpow _
  have hH := binomialSum_constant hζ hc hθ
  simp only [cuspTwist, TwistCheck.sum_piFinset_range_succ, TwistCheck.sum_piFinset_range_zero,
    mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have hcast4 : ∀ p q r s : ℕ,
      (fun i => ((Fin.cons p (Fin.cons q (Fin.cons r (Fin.cons s ![]))) : Fin 4 → ℕ) i : ℤ)) =
        ![(p : ℤ), q, r, s] := fun p q r s => funext fun i => by fin_cases i <;> rfl
  have hcast3 : ∀ p q r : ℕ,
      (fun i => ((Fin.cons p (Fin.cons q (Fin.cons r ![])) : Fin 3 → ℕ) i : ℤ)) =
        ![(p : ℤ), q, r] := fun p q r => funext fun i => by fin_cases i <;> rfl
  simp only [hcast4, hcast3]
  -- the third index is the sum of the last two
  have hper : ∀ d : ℤ, Function.Periodic
      (fun e : ℤ => twistSummand sumData ζ θ ![(a : ℤ), b, e, d]) (c : ℤ) := fun d e =>
    twistSummand_congr isSplittable.rootPhase isSplittable.lin_eq hζ hc hθ fun i => by
      fin_cases i <;> simp [Int.ModEq]
  rw [sum_comm]
  rw [sum_congr rfl fun (d : ℕ) _ =>
    (EichlerIntegral.sum_range_add_of_periodic (hper d) (-(d : ℤ))).symm, sum_comm]
  refine sum_congr rfl fun m _ => ?_
  have hd : ∀ d : ℕ, twistSummand sumData ζ θ ![(a : ℤ), b, (m : ℤ) + -(d : ℤ), d] =
      (-1) ^ ((a : ℤ) + m) *
        ζ ^ (halfProd a - (a : ℤ) * b - (b : ℤ) * b - b + 2 * b * m + m - halfProd m) *
        (θ 0 ^ ((a : ℤ) - b) * θ 1 ^ (2 * (m : ℤ) - a - 2 * b) * θ 2 ^ (2 * (b : ℤ) - m) *
          θ 3 ^ ((b : ℤ) - m)) * (twistProduct ζ (θ 1) 0 b ^ 2 / twistProduct ζ (θ 0) 0 a) *
        binomialTerm ζ (θ 2) (θ 3) (z * ζ ^ (-(b : ℤ))) m d := fun d => by
    rw [twistSummand_sumData, binomialTerm, ← sub_eq_add_neg,
      show (a : ℤ) + 2 * b - 3 * ((m : ℤ) - d) - 2 * d =
        (a + m + d) + 2 * ((b : ℤ) - 2 * m) by ring,
      show halfProd (a : ℤ) - (a : ℤ) * b - (b : ℤ) * b - b + 2 * b * ((m : ℤ) - d) + b * d -
          halfProd ((m : ℤ) - d) + ((m : ℤ) - d) - ((m : ℤ) - d) * d + d =
          halfProd a - (a : ℤ) * b - (b : ℤ) * b - b + 2 * b * m + m - halfProd m + halfProd d +
            -(b : ℤ) * d by
        linarith [two_mul_halfProd ((m : ℤ) - d), two_mul_halfProd (m : ℤ),
          two_mul_halfProd (d : ℤ)],
      show 2 * ((m : ℤ) - d) + d - a - 2 * b = (2 * (m : ℤ) - a - 2 * b) + -(d : ℤ) by ring,
      show 2 * (b : ℤ) - ((m : ℤ) - d) - d = 2 * (b : ℤ) - m by ring,
      show (b : ℤ) - ((m : ℤ) - d) = ((b : ℤ) - m) + d by ring,
      zpow_add₀ (h0 1), zpow_add₀ (h0 3), zpow_add₀ hζ0, zpow_add₀ hζ0, zpow_mul ζ (-(b : ℤ)),
      zpow_add₀ (by simp : (-1 : F) ≠ 0), zpow_add₀ (by simp : (-1 : F) ≠ 0) _ (d : ℤ),
      zpow_mul (-1 : F) 2, show (-1 : F) ^ (2 : ℤ) = 1 by norm_num, one_zpow, mul_one, hzdef,
      neg_eq_neg_one_mul (θ 3 * (θ 1)⁻¹ * ζ ^ (-(b : ℤ))), mul_zpow, mul_zpow, mul_zpow, inv_zpow',
      div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
    ring
  simp only [hd, ← mul_sum]
  rw [← binomialSum, twistSummand_reducedData]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_inv, ← mul_assoc]
  rw [← hxdef]
  have hTm := twistProduct_ne_zero hζ hS.product_ne_one 0 (m : ℤ)
  have hTx := twistProduct_ne_zero hζ hx 0 ((b : ℤ) - m)
  have hT0 : twistProduct ζ (θ 0) 0 (a : ℤ) ≠ 0 := twistProduct_ne_zero hζ (by
    have := hθ.monomial_ne_one (1 : Fin 6)
    simpa [sumData, Fin.prod_univ_four] using this) 0 _
  have hsum : binomialSum c ζ (θ 2) (θ 3) (z * ζ ^ (-(b : ℤ))) m *
      (twistProduct ζ (θ 2 * θ 3) 0 m * twistProduct ζ x 0 ((b : ℤ) - m) * θ 2 ^ b) =
      (-x⁻¹) ^ m * ζ ^ (halfProd m - (b : ℤ) * m) * binomialSum c ζ (θ 2) (θ 3) z 0 *
        twistProduct ζ (θ 1) 0 b := by
    rw [mul_assoc ((-x⁻¹) ^ m * _), ← hH b, ← mul_assoc, ← mul_assoc,
      (hzb b).binomialSum_eq m, mul_right_comm z _ (θ 2), hzx, twistProduct_mul_zpow hζ0,
      show (-1 : ℤ) + -(b : ℤ) = -(b : ℤ) - 1 by ring]
    have hr := twistProduct_reflect hζ hc hx' hx0 (b : ℤ) m
    rw [inv_inv] at hr
    linear_combination (binomialSum c ζ (θ 2) (θ 3) (z * ζ ^ (-(b : ℤ))) 0 * θ 2 ^ b) * hr
  rw [eq_div_of_mul_eq (mul_ne_zero (mul_ne_zero hTm hTx) (pow_ne_zero _ (h0 2))) hsum,
    show (-1 : F) ^ ((a : ℤ) + m) = (-1) ^ a * (-1) ^ m by
      rw [← Nat.cast_add, zpow_natCast, pow_add],
    show (-1 : F) ^ ((a : ℤ) + 2 * b - 2 * m) = (-1) ^ a by
      rw [show (a : ℤ) + 2 * b - 2 * m = (a : ℤ) + 2 * ((b : ℤ) - m) by ring,
        zpow_add₀ (by simp), zpow_mul]
      simp,
    show halfProd (a : ℤ) - (a : ℤ) * b - (b : ℤ) * b - b + b * m + m =
      (halfProd a - (a : ℤ) * b - (b : ℤ) * b - b + 2 * b * m + m - halfProd m) +
        (halfProd m - (b : ℤ) * m) by ring,
    zpow_add₀ hζ0, show 2 * (m : ℤ) - a - 2 * b = ((m : ℤ) - a - 2 * b) + m by ring,
    show 2 * (b : ℤ) - m = (b : ℤ) + b - m by ring,
    show (-x⁻¹) ^ m = (-1) ^ m * ((θ 1)⁻¹ ^ m * θ 2 ^ m * θ 3 ^ m) by
      rw [neg_pow, hxdef, mul_inv, mul_inv, inv_inv, inv_inv, mul_pow, mul_pow]]
  simp only [zpow_add₀ (h0 1) ((m : ℤ) - a - 2 * b) m, zpow_sub₀ (h0 2), zpow_sub₀ (h0 3),
    zpow_add₀ (h0 2), zpow_natCast, inv_pow]
  have hm1 : ((-1 : F) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  generalize ζ ^ (halfProd (a : ℤ) - (a : ℤ) * b - (b : ℤ) * b - b + 2 * b * m + m - halfProd m) =
    A, ζ ^ (halfProd (m : ℤ) - (b : ℤ) * m) = B, θ 1 ^ ((m : ℤ) - a - 2 * b) = E,
    θ 0 ^ ((a : ℤ) - b) = E₀
  have := h0 1
  have := h0 2
  have := h0 3
  field_simp
  rw [hm1]
  ring

end Twist

/-- **The transfer.** Non-vanishing from a level on in three indices gives it in four. -/
theorem nonvanishingFrom_of_reduced {u : ℂ} (hu : saddleData.root.IsRoot u) {N₀ : ℕ}
    (hN₀ : 0 < N₀) (h : NonvanishingFrom reducedData (reducedSaddle.point u) N₀) :
    NonvanishingFrom sumData (saddleData.point u) N₀ := fun N hN => by
  have hN0 : N ≠ 0 := by omega
  obtain ⟨h1, h2⟩ := h N hN
  refine ⟨sumAt_eq_reduced (Canon.QuantumDilog.isPrimitiveRoot_root hN0) ▸ h1, ?_⟩
  set z := saddleData.point u
  have hz := SevenThree.isAlgebraicSaddle hu
  have hθ : IsCriticalPower sumData fun i => exp (2 * π * I * z i / N) ^ N := by
    have e : (fun i => exp (2 * π * I * z i / N) ^ N) = fun i => exp (2 * π * I * z i) :=
      funext fun i => by
        rw [← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN0)]
    rw [e]
    exact isCriticalPower_exp hz.rootPhase hz.critical hz.symbol_ne_one
  obtain ⟨G, hG, hG'⟩ := exists_cuspTwist_eq_reduced
    (Complex.isPrimitiveRoot_exp N hN0) (Nat.pos_of_ne_zero hN0) hθ
  rw [hG']
  refine mul_ne_zero hG ?_
  convert h2 using 2
  funext i
  rw [reducedSaddle_point hu]
  fin_cases i <;> simp [← exp_add, mul_add, add_div, z]

end VolumeConjecture.ModularityAux.SevenThree

end
