/-
The q-binomial sum over the residues at a primitive root of unity.
-/
import Canon.Lemmas.EichlerIntegral.BrieskornGauss.QuadraticSum
import Canon.VolumeConjecture.Modularity.Proofs.FiniteCheck.TwistChirp
import Canon.VolumeConjecture.Modularity.Proofs.Twist.Shift

/-!
# A cyclic q-binomial sum

Let `ζ` be a primitive root of order `c`, and let `w₁`, `w₂` and `z` make the terms
`(-z) ^ d ζ ^ (d (d - 1) / 2) / ((w₁)_{m-d} (w₂)_d)` periodic in `d`.  Their sum over the residues
obeys a recurrence of first order in `m` and one in the powers of `ζ` in `z`.  It is not zero: the
sums at `m = 0` over the multiples of `z` by powers of `ζ` add up to `c`.

## Main definitions

* `VolumeConjecture.ModularityAux.binomialTerm`, `binomialSum`: the terms and their sum.
* `VolumeConjecture.ModularityAux.IsCyclicBinomial`: the hypotheses.

## Main results

* `VolumeConjecture.ModularityAux.IsCyclicBinomial.binomialSum_eq`: the sum at `m` from that at `0`.
* `VolumeConjecture.ModularityAux.IsCyclicBinomial.binomialSum_div`: the change of `z` to `z / ζ`.
* `VolumeConjecture.ModularityAux.IsCyclicBinomial.binomialSum_ne_zero`: it is not zero.
* `VolumeConjecture.ModularityAux.twistProduct_reflect`: a symbol of the inverse argument.
-/

noncomputable section

open Finset

namespace VolumeConjecture.ModularityAux

open TwistCheck (halfProd halfProd_add)

variable {F : Type*} [Field F]

/-- A term of the cyclic q-binomial sum. -/
def binomialTerm (ζ w₁ w₂ z : F) (m d : ℤ) : F :=
  (-z) ^ d * ζ ^ halfProd d / (twistProduct ζ w₁ 0 (m - d) * twistProduct ζ w₂ 0 d)

/-- The cyclic q-binomial sum. -/
def binomialSum (c : ℕ) (ζ w₁ w₂ z : F) (m : ℤ) : F :=
  ∑ d ∈ range c, binomialTerm ζ w₁ w₂ z m d

/-- The hypotheses: the terms have period `c` and no factor vanishes. -/
structure IsCyclicBinomial (c : ℕ) (ζ w₁ w₂ z : F) : Prop where
  root : IsPrimitiveRoot ζ c
  pos : 0 < c
  first_ne_zero : w₁ ≠ 0
  first_ne_one : w₁ ^ c ≠ 1
  second_ne_one : w₂ ^ c ≠ 1
  product_ne_one : (w₁ * w₂) ^ c ≠ 1
  shifted_ne_one : (z * w₁) ^ c ≠ 1
  period : z ^ c * (1 - w₁ ^ c) = -(1 - w₂ ^ c)

namespace IsCyclicBinomial

variable {c : ℕ} {ζ w₁ w₂ z : F}

theorem zeta_ne_zero (h : IsCyclicBinomial c ζ w₁ w₂ z) : ζ ≠ 0 := h.root.ne_zero h.pos.ne'

theorem zpow_order (h : IsCyclicBinomial c ζ w₁ w₂ z) (k : ℤ) : (ζ ^ k) ^ c = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h.root.pow_eq_one, one_zpow]

theorem z_ne_zero (h : IsCyclicBinomial c ζ w₁ w₂ z) : z ≠ 0 := fun hz => h.second_ne_one <| by
  have := h.period
  rw [hz, zero_pow h.pos.ne', zero_mul] at this
  linear_combination -this

/-- The hypotheses at the multiples of `z` by powers of the root. -/
theorem mul_root_zpow (h : IsCyclicBinomial c ζ w₁ w₂ z) (k : ℤ) :
    IsCyclicBinomial c ζ w₁ w₂ (z * ζ ^ k) where
  root := h.root
  pos := h.pos
  first_ne_zero := h.first_ne_zero
  first_ne_one := h.first_ne_one
  second_ne_one := h.second_ne_one
  product_ne_one := h.product_ne_one
  shifted_ne_one := by
    rw [mul_right_comm, mul_pow _ (ζ ^ k), h.zpow_order, mul_one]
    exact h.shifted_ne_one
  period := by rw [mul_pow, h.zpow_order, mul_one, h.period]

/-- A term at a multiple of `z`. -/
theorem binomialTerm_mul (m d : ℤ) (k : F) :
    binomialTerm ζ w₁ w₂ (z * k) m d = binomialTerm ζ w₁ w₂ z m d * k ^ d := by
  rw [binomialTerm, binomialTerm, ← neg_mul, mul_zpow]
  ring

/-- The terms have period `c`. -/
theorem periodic_binomialTerm (h : IsCyclicBinomial c ζ w₁ w₂ z) (m : ℤ) :
    Function.Periodic (binomialTerm ζ w₁ w₂ z m) (c : ℤ) := fun d => by
  have h0 := h.zeta_ne_zero
  have h1 := sub_ne_zero.2 (Ne.symm h.first_ne_one)
  have h2 := sub_ne_zero.2 (Ne.symm h.second_ne_one)
  have e1 : twistProduct ζ w₁ 0 (m - d) =
      twistProduct ζ w₁ 0 (m - (d + c)) * (1 - w₁ ^ c) := by
    rw [show m - d = m - (d + c) + c by ring, twistProduct_add h.root h.first_ne_one]
    congr 1
    simpa using twistProduct_mul_order h.root h.pos h.first_ne_one _ 1
  have e2 : twistProduct ζ w₂ 0 (d + c) = twistProduct ζ w₂ 0 d * (1 - w₂ ^ c) := by
    rw [twistProduct_add h.root h.second_ne_one]
    congr 1
    simpa using twistProduct_mul_order h.root h.pos h.second_ne_one _ 1
  have hc : (-z) ^ c * ζ ^ halfProd c = -(z ^ c) := by
    rw [TwistCheck.TwistPoint.halfProd_natCast, zpow_natCast,
      show Nat.div (Nat.mul c (Nat.sub c 1)) 2 = c.choose 2 from (Nat.choose_two_right c).symm,
      pow_choose_two_eq h.root h.pos, neg_pow z, mul_comm _ (z ^ c), mul_assoc, ← pow_add,
      show c + (c + 1) = 2 * c + 1 by ring, pow_succ, pow_mul]
    simp
  have hz : (-z) ^ (d + c) * ζ ^ halfProd (d + c) = (-z) ^ d * ζ ^ halfProd d * -(z ^ c) := by
    rw [halfProd_add, zpow_add₀ h0, zpow_add₀ h0, zpow_add₀ (neg_ne_zero.2 h.z_ne_zero),
      mul_comm d, zpow_mul ζ (c : ℤ), zpow_natCast ζ c, h.root.pow_eq_one, one_zpow, mul_one,
      zpow_natCast (-z)]
    linear_combination ((-z) ^ d * ζ ^ halfProd d) * hc
  have hn := twistProduct_ne_zero h.root h.first_ne_one 0 (m - (d + c))
  have hn' := twistProduct_ne_zero h.root h.second_ne_one 0 d
  rw [binomialTerm, binomialTerm, e1, e2, hz,
    div_eq_div_iff (mul_ne_zero hn (mul_ne_zero hn' h2))
      (mul_ne_zero (mul_ne_zero hn h1) hn')]
  linear_combination (-((-z) ^ d * ζ ^ halfProd d * twistProduct ζ w₁ 0 (m - (d + c)) *
    twistProduct ζ w₂ 0 d)) * h.period

/-- The term at `m - 1` from that at `m`. -/
theorem binomialTerm_sub_one (h : IsCyclicBinomial c ζ w₁ w₂ z) (m d : ℤ) :
    binomialTerm ζ w₁ w₂ z (m - 1) d =
      binomialTerm ζ w₁ w₂ z m d * (1 - w₁ * ζ ^ (m - d)) := by
  have hs := twistProduct_add_one h.root h.first_ne_one 0 (m - 1 - d)
  rw [show m - 1 - d + 1 = m - d by ring, zero_add, show m - 1 - d + 1 = m - d by ring] at hs
  have := one_sub_mul_zpow_ne_zero h.root h.first_ne_one (m - d)
  have := twistProduct_ne_zero h.root h.first_ne_one 0 (m - 1 - d)
  have := twistProduct_ne_zero h.root h.second_ne_one 0 d
  rw [binomialTerm, binomialTerm, hs]
  field_simp

/-- The next term at `m` from the term at `m - 1`. -/
theorem binomialTerm_succ (h : IsCyclicBinomial c ζ w₁ w₂ z) (m d : ℤ) :
    w₁ * ζ ^ (m - (d + 1)) * (1 - w₂ * ζ ^ (d + 1)) * binomialTerm ζ w₁ w₂ z m (d + 1) =
      -(z * w₁ * ζ ^ (m - 1)) * binomialTerm ζ w₁ w₂ z (m - 1) d := by
  have h0 := h.zeta_ne_zero
  have := one_sub_mul_zpow_ne_zero h.root h.second_ne_one (d + 1)
  have := twistProduct_ne_zero h.root h.first_ne_one 0 (m - (d + 1))
  have := twistProduct_ne_zero h.root h.second_ne_one 0 d
  rw [binomialTerm, binomialTerm, twistProduct_add_one h.root h.second_ne_one, zero_add,
    halfProd_add, show halfProd (1 : ℤ) = 0 from rfl, add_zero, mul_one,
    show m - 1 - d = m - (d + 1) by ring, zpow_add₀ h0 (halfProd d) d,
    zpow_add_one₀ (neg_ne_zero.2 h.z_ne_zero),
    show ζ ^ (m - 1) = ζ ^ (m - (d + 1)) * ζ ^ d by rw [← zpow_add₀ h0]; congr 1; ring]
  field_simp

/-- The recurrence in `m`. -/
theorem binomialSum_step (h : IsCyclicBinomial c ζ w₁ w₂ z) (m : ℤ) :
    (1 - w₁ * w₂ * ζ ^ m) * binomialSum c ζ w₁ w₂ z m =
      (1 - z * w₁ * ζ ^ (m - 1)) * binomialSum c ζ w₁ w₂ z (m - 1) := by
  have h0 := h.zeta_ne_zero
  set R : ℤ → F := fun d => w₁ * ζ ^ (m - d) * (1 - w₂ * ζ ^ d) * binomialTerm ζ w₁ w₂ z m d
    with hR
  have hper : Function.Periodic R (c : ℤ) := fun d => by
    simp only [hR, h.periodic_binomialTerm m d, zpow_add₀ h0, zpow_sub₀ h0, zpow_natCast,
      h.root.pow_eq_one, mul_one]
  have e : ∀ d : ℤ, (1 - w₁ * w₂ * ζ ^ m) * binomialTerm ζ w₁ w₂ z m d =
      binomialTerm ζ w₁ w₂ z (m - 1) d + R d := fun d => by
    rw [h.binomialTerm_sub_one, hR,
      show ζ ^ m = ζ ^ (m - d) * ζ ^ d by rw [← zpow_add₀ h0, sub_add_cancel]]
    ring
  rw [binomialSum, mul_sum, sum_congr rfl fun (d : ℕ) _ => e d, sum_add_distrib,
    ← EichlerIntegral.sum_range_add_of_periodic hper 1,
    sum_congr rfl fun (d : ℕ) _ => h.binomialTerm_succ m d, ← mul_sum, binomialSum]
  ring

/-- **The change of `z` to `z / ζ`.** -/
theorem binomialSum_div (h : IsCyclicBinomial c ζ w₁ w₂ z) (m : ℤ) :
    (1 - z * w₁ * ζ ^ (m - 1)) * binomialSum c ζ w₁ w₂ (z * ζ⁻¹) m =
      (w₂ - z * ζ⁻¹) * binomialSum c ζ w₁ w₂ z m := by
  have h0 := h.zeta_ne_zero
  have hsub : binomialSum c ζ w₁ w₂ z (m - 1) =
      binomialSum c ζ w₁ w₂ z m - w₁ * ζ ^ m * binomialSum c ζ w₁ w₂ (z * ζ⁻¹) m := by
    rw [binomialSum, binomialSum, binomialSum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [h.binomialTerm_sub_one, binomialTerm_mul, inv_zpow, zpow_sub₀ h0]
    ring
  refine mul_left_cancel₀ (mul_ne_zero h.first_ne_zero (zpow_ne_zero m h0)) ?_
  have hs := h.binomialSum_step m
  rw [hsub, zpow_sub_one₀ h0] at hs
  rw [zpow_sub_one₀ h0]
  linear_combination hs

/-- **The sum is not zero.** -/
theorem binomialSum_ne_zero [CharZero F] (h : IsCyclicBinomial c ζ w₁ w₂ z) :
    binomialSum c ζ w₁ w₂ z 0 ≠ 0 := fun hS => by
  have all : ∀ j : ℕ, binomialSum c ζ w₁ w₂ (z * (ζ⁻¹) ^ j) 0 = 0 := fun j => by
    induction j with
    | zero => simpa using hS
    | succ j ih =>
      have hj : IsCyclicBinomial c ζ w₁ w₂ (z * (ζ⁻¹) ^ j) := by
        have := h.mul_root_zpow (-(j : ℤ))
        rwa [zpow_neg, zpow_natCast, ← inv_pow] at this
      have := hj.binomialSum_div 0
      rw [ih, mul_zero] at this
      rw [pow_succ, ← mul_assoc]
      refine (mul_eq_zero.1 this).resolve_left ?_
      exact one_sub_mul_zpow_ne_zero h.root hj.shifted_ne_one _
  have key : ∑ j ∈ range c, binomialSum c ζ w₁ w₂ (z * (ζ⁻¹) ^ j) 0 = c := by
    simp only [binomialSum, binomialTerm_mul]
    rw [sum_comm, sum_eq_single_of_mem 0 (mem_range.2 h.pos)]
    · simp [binomialTerm, twistProduct_zero, show halfProd (0 : ℤ) = 0 from rfl]
    · intro d hd hd0
      simp only [zpow_natCast, ← mul_sum, ← pow_mul, mul_comm _ d]
      have hne : ζ⁻¹ ^ d ≠ 1 := h.root.inv.pow_ne_one_of_pos_of_lt hd0 (mem_range.1 hd)
      have hgeom := geom_sum_mul (ζ⁻¹ ^ d) c
      rw [← pow_mul, mul_comm d c, pow_mul, h.root.inv.pow_eq_one, one_pow, sub_self] at hgeom
      simp only [pow_mul]
      rw [(mul_eq_zero.1 hgeom).resolve_right (sub_ne_zero.2 hne), mul_zero]
  rw [sum_eq_zero fun j _ => all j] at key
  exact h.pos.ne' (Nat.cast_eq_zero.1 key.symm)

/-- **The sum at `m`.** -/
theorem binomialSum_eq (h : IsCyclicBinomial c ζ w₁ w₂ z) (m : ℕ) :
    binomialSum c ζ w₁ w₂ z m * twistProduct ζ (w₁ * w₂) 0 m =
      twistProduct ζ (z * w₁) (-1) m * binomialSum c ζ w₁ w₂ z 0 := by
  induction m with
  | zero => simp [twistProduct_zero]
  | succ i ih =>
    have hs := h.binomialSum_step ((i : ℤ) + 1)
    rw [add_sub_cancel_right] at hs
    rw [Nat.cast_succ, twistProduct_add_one h.root h.product_ne_one, zero_add,
      twistProduct_add_one h.root h.shifted_ne_one, show -1 + (i : ℤ) + 1 = i by ring]
    linear_combination twistProduct ζ (w₁ * w₂) 0 i * hs + (1 - z * w₁ * ζ ^ (i : ℤ)) * ih

end IsCyclicBinomial

/-- A symbol of the inverse argument. -/
theorem twistProduct_reflect {c : ℕ} {ζ w : F} (hζ : IsPrimitiveRoot ζ c) (hc : 0 < c)
    (hw : w ^ c ≠ 1) (hw0 : w ≠ 0) (b : ℤ) (m : ℕ) :
    twistProduct ζ w (-b - 1) m * twistProduct ζ w⁻¹ 0 (b - m) =
      (-w) ^ m * ζ ^ (halfProd m - b * m) * twistProduct ζ w⁻¹ 0 b := by
  have h0 : ζ ≠ 0 := hζ.ne_zero hc.ne'
  have hw' : w⁻¹ ^ c ≠ 1 := by rwa [inv_pow, ne_eq, inv_eq_one]
  induction m with
  | zero => simp [twistProduct_zero, show halfProd (0 : ℤ) = 0 from rfl]
  | succ i ih =>
    have e := twistProduct_add_one hζ hw' 0 (b - (i + 1))
    rw [show b - ((i : ℤ) + 1) + 1 = b - i by ring, zero_add,
      show b - ((i : ℤ) + 1) + 1 = b - i by ring] at e
    have hi : ζ ^ ((i : ℤ) - b) * ζ ^ (b - i) = 1 := by rw [← zpow_add₀ h0]; simp
    rw [e] at ih
    rw [Nat.cast_succ, twistProduct_add_one hζ hw, show -b - 1 + (i : ℤ) + 1 = i - b by ring,
      pow_succ, halfProd_add, show halfProd (1 : ℤ) = 0 from rfl, add_zero, mul_one,
      show halfProd (i : ℤ) + i - b * ((i : ℤ) + 1) = (halfProd i - b * i) + (i - b) by ring,
      zpow_add₀ h0]
    linear_combination (-w * ζ ^ ((i : ℤ) - b)) * ih -
      twistProduct ζ w (-b - 1) i * twistProduct ζ w⁻¹ 0 (b - ((i : ℤ) + 1)) *
        (mul_inv_cancel₀ hw0 * ζ ^ ((i : ℤ) - b) * ζ ^ (b - (i : ℤ)) + hi)

end VolumeConjecture.ModularityAux

end
