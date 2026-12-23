/-
The twist of a cusp under multiplication of the deformation by powers of the root.
-/
import Canon.VolumeConjecture.Modularity.Proofs.CuspData
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Shifts of the twist at a cusp

At a primitive root `ζ` of order `c` and a deformation `θ` whose powers `θ i ^ c` solve the
exponentiated saddle equations, the summands of `cuspTwist` have period `c`.  Translating the
residues by `k` is then multiplying `θ` by `ζ ^ k`, up to a factor that is not zero.  So a
homomorphism of fields that keeps the powers `θ i ^ c` moves a twist that is not zero between the
primitive roots.

## Main definitions

* `VolumeConjecture.ModularityAux.IsCriticalPower`: the exponentiated saddle equations.
* `VolumeConjecture.ModularityAux.shiftFactor`: the factor of a translation.

## Main results

* `VolumeConjecture.ModularityAux.twistSummand_congr`: the summands depend on residues alone.
* `VolumeConjecture.ModularityAux.shiftFactor_mul_cuspTwist`: the shift.
* `VolumeConjecture.ModularityAux.cuspTwist_ne_zero_of_ringHom`: the change of the root.
-/

noncomputable section

open Finset VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux

section Product

variable {F : Type*} [Field F] {c : ℕ} {w ζ : F}

/-- No factor of a symbol is zero. -/
theorem one_sub_mul_zpow_ne_zero (hζ : IsPrimitiveRoot ζ c) (hw : w ^ c ≠ 1) (m : ℤ) :
    1 - w * ζ ^ m ≠ 0 := fun h => hw <| by
  have e := congrArg (· ^ c) (sub_eq_zero.1 h)
  rw [mul_pow, ← zpow_natCast (ζ ^ m), ← zpow_mul, mul_comm m, zpow_mul, zpow_natCast,
    hζ.pow_eq_one, one_zpow, mul_one, one_pow] at e
  exact e.symm

theorem twistProduct_zero (lo : ℤ) : twistProduct ζ w lo 0 = 1 := by simp [twistProduct]

theorem twistProduct_ne_zero (hζ : IsPrimitiveRoot ζ c) (hw : w ^ c ≠ 1) (lo r : ℤ) :
    twistProduct ζ w lo r ≠ 0 :=
  div_ne_zero (prod_ne_zero_iff.2 fun _ _ => one_sub_mul_zpow_ne_zero hζ hw _)
    (prod_ne_zero_iff.2 fun _ _ => one_sub_mul_zpow_ne_zero hζ hw _)

/-- One more factor. -/
theorem twistProduct_add_one (hζ : IsPrimitiveRoot ζ c) (hw : w ^ c ≠ 1) (lo r : ℤ) :
    twistProduct ζ w lo (r + 1) = twistProduct ζ w lo r * (1 - w * ζ ^ (lo + r + 1)) := by
  rcases le_or_gt 0 r with hr | hr
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hr
    rw [twistProduct, twistProduct, show (-(m : ℤ)).toNat = 0 by omega,
      show (-((m : ℤ) + 1)).toNat = 0 by omega, show ((m : ℤ) + 1).toNat = m + 1 by omega,
      Int.toNat_natCast, prod_range_succ]
    simp [add_right_comm]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = -((m : ℤ) + 1) := ⟨(-r - 1).toNat, by omega⟩
    rw [twistProduct, twistProduct, show (-((m : ℤ) + 1) + 1).toNat = 0 by omega,
      show (-((m : ℤ) + 1)).toNat = 0 by omega, show (-(-((m : ℤ) + 1) + 1)).toNat = m by omega,
      show (-(-((m : ℤ) + 1))).toNat = m + 1 by omega, prod_range_succ,
      show lo + -((m : ℤ) + 1) + 1 = lo - m by ring]
    have := one_sub_mul_zpow_ne_zero hζ hw (lo - m)
    have : ∏ t ∈ range m, (1 - w * ζ ^ (lo - (t : ℤ))) ≠ 0 :=
      prod_ne_zero_iff.2 fun t _ => one_sub_mul_zpow_ne_zero hζ hw (lo - t)
    field_simp

/-- A product in two parts. -/
theorem twistProduct_add (hζ : IsPrimitiveRoot ζ c) (hw : w ^ c ≠ 1) (lo r m : ℤ) :
    twistProduct ζ w lo (r + m) = twistProduct ζ w lo r * twistProduct ζ w (lo + r) m := by
  induction m using Int.induction_on with
  | zero => simp [twistProduct_zero]
  | succ i ih =>
    rw [← add_assoc, twistProduct_add_one hζ hw, ih, twistProduct_add_one hζ hw, mul_assoc,
      show lo + r + i + 1 = lo + (r + i) + 1 by ring]
  | pred i ih =>
    refine mul_right_cancel₀ (one_sub_mul_zpow_ne_zero hζ hw (lo + (r + (-(i : ℤ) - 1)) + 1)) ?_
    rw [← twistProduct_add_one hζ hw, mul_assoc,
      show lo + (r + (-(i : ℤ) - 1)) + 1 = lo + r + (-(i : ℤ) - 1) + 1 by ring,
      ← twistProduct_add_one hζ hw, show r + (-(i : ℤ) - 1) + 1 = r + -(i : ℤ) by ring,
      show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring]
    exact ih

theorem twistProduct_mul_zpow (hζ : ζ ≠ 0) (lo k r : ℤ) :
    twistProduct ζ (w * ζ ^ k) lo r = twistProduct ζ w (lo + k) r := by
  unfold twistProduct
  congr 1 <;> refine prod_congr rfl fun t _ => ?_ <;>
    rw [mul_assoc, ← zpow_add₀ hζ] <;> ring_nf

/-- All factors at a primitive root multiply to `1 - w ^ c`. -/
theorem prod_one_sub_mul_pow (hζ : IsPrimitiveRoot ζ c) (hc : 0 < c) :
    ∏ i ∈ range c, (1 - w * ζ ^ (i + 1)) = 1 - w ^ c := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  have h := hζ.pow_sub_pow_eq_prod_sub_mul (1 : F) w hc
  have hinj : Set.InjOn (fun i : ℕ => ζ ^ i) (range (k + 1)) := fun i hi j hj e =>
    hζ.pow_inj (mem_range.1 hi) (mem_range.1 hj) e
  have hset : Polynomial.nthRootsFinset (k + 1) (1 : F) = (range (k + 1)).image (ζ ^ ·) := by
    refine (eq_of_subset_of_card_le (fun z hz => ?_) ?_).symm
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hz
      rw [Polynomial.mem_nthRootsFinset hc, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · rw [hζ.card_nthRootsFinset, card_image_of_injOn hinj, card_range]
  rw [one_pow, hset, prod_image hinj, prod_range_succ'] at h
  rw [h, prod_range_succ, hζ.pow_eq_one]
  simp [mul_comm w]

/-- A product over periods. -/
theorem twistProduct_mul_order (hζ : IsPrimitiveRoot ζ c) (hc : 0 < c) (hw : w ^ c ≠ 1)
    (lo m : ℤ) : twistProduct ζ w lo ((c : ℤ) * m) = (1 - w ^ c) ^ m := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hc.ne'
  have hone : ∀ lo : ℤ, twistProduct ζ w lo (c : ℤ) = 1 - w ^ c := fun lo => by
    have hlo : (ζ ^ lo) ^ c = 1 := by
      rw [← zpow_natCast (ζ ^ lo), ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one,
        one_zpow]
    rw [twistProduct, Int.toNat_natCast, show (-(c : ℤ)).toNat = 0 by omega, prod_range_zero,
      div_one, show w ^ c = (w * ζ ^ lo) ^ c by rw [mul_pow, hlo, mul_one],
      ← prod_one_sub_mul_pow hζ hc]
    refine prod_congr rfl fun t _ => ?_
    rw [mul_assoc, ← zpow_natCast ζ (t + 1), ← zpow_add₀ hζ0]
    push_cast
    ring_nf
  induction m using Int.induction_on generalizing lo with
  | zero => simp [twistProduct_zero]
  | succ i ih =>
    rw [mul_add, mul_one, twistProduct_add hζ hw, ih, hone,
      zpow_add_one₀ (sub_ne_zero.2 (Ne.symm hw))]
  | pred i ih =>
    have h := ih lo
    rw [show (c : ℤ) * -(i : ℤ) = (c : ℤ) * (-(i : ℤ) - 1) + c by ring,
      twistProduct_add hζ hw, hone] at h
    refine mul_right_cancel₀ (sub_ne_zero.2 (Ne.symm hw)) ?_
    rw [h, ← zpow_add_one₀ (sub_ne_zero.2 (Ne.symm hw)), sub_add_cancel]

theorem map_twistProduct {G : Type*} [Field G] (f : F →+* G) (ζ w : F) (lo r : ℤ) :
    f (twistProduct ζ w lo r) = twistProduct (f ζ) (f w) lo r := by
  simp [twistProduct, map_zpow₀]

end Product

variable {n : ℕ} {D : DilogData n} {F : Type*} [Field F] {c : ℕ} {ζ : F} {θ : Fin n → F}

/-- The rows of the polar form are integral. -/
theorem slopeExponent_cast (hD : HasRootPhase D) (σ : Fin n → ℤ) (i : Fin n) :
    (slopeExponent D σ i : ℚ) = ∑ l, (D.quad i l + D.quad l i) * σ l := by
  have h : ∑ l, (D.quad i l + D.quad l i) * (σ l : ℚ) =
      ((powerExponent D (σ + Pi.single i 1) - powerExponent D σ -
        powerExponent D (Pi.single i 1) : ℤ) : ℚ) := by
    simp only [Int.cast_sub, (hD _).1, Pi.add_apply, Int.cast_add, mul_add, add_mul,
      sum_add_distrib]
    simp [Pi.single_apply]
    ring
  rw [slopeExponent, h, Int.floor_intCast]

theorem slopeExponent_add (hD : HasRootPhase D) (σ k : Fin n → ℤ) (i : Fin n) :
    slopeExponent D (σ + k) i = slopeExponent D σ i + slopeExponent D k i := by
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_add, slopeExponent_cast hD, Pi.add_apply, mul_add, sum_add_distrib]

theorem powerExponent_add (hD : HasRootPhase D) (σ k : Fin n → ℤ) :
    powerExponent D (σ + k) =
      powerExponent D σ + powerExponent D k + ∑ i, k i * slopeExponent D σ i := by
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, (hD _).1, slopeExponent_cast hD, mul_sum,
    Pi.add_apply, add_mul, mul_add, sum_add_distrib]
  rw [sum_comm (f := fun i l => (k i : ℚ) * (D.quad l i * σ l))]
  simp only [mul_comm, mul_left_comm]
  ring

theorem powerExponent_mul (hD : HasRootPhase D) (hlin : ∀ i, D.lin i = -D.linN i) (c : ℕ)
    (k : Fin n → ℤ) :
    powerExponent D (fun i => (c : ℤ) * k i) =
      (c : ℤ) ^ 2 * powerExponent D k + (c.choose 2 : ℕ) * signExponent D k := by
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, (hD _).1, (hD _).2,
    Nat.cast_choose_two, hlin, neg_mul, sum_neg_distrib]
  rw [show ∑ i, ∑ j, D.quad i j * ((c : ℚ) * k i) * ((c : ℚ) * k j) =
      (c : ℚ) ^ 2 * ∑ i, ∑ j, D.quad i j * k i * k j by
        simp only [mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring,
    show ∑ i, D.linN i * ((c : ℚ) * k i) = (c : ℚ) * ∑ i, D.linN i * k i by
        simp only [mul_sum]
        exact sum_congr rfl fun i _ => by ring]
  ring

theorem signExponent_add (hD : HasRootPhase D) (σ k : Fin n → ℤ) :
    signExponent D (σ + k) = signExponent D σ + signExponent D k := by
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_add, (hD _).2, Pi.add_apply, mul_add, sum_add_distrib]

theorem signExponent_mul (hD : HasRootPhase D) (c : ℕ) (k : Fin n → ℤ) :
    signExponent D (fun i => (c : ℤ) * k i) = c * signExponent D k := by
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_mul, Int.cast_natCast, (hD _).2, mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- A power with a sum as exponent. -/
theorem zpow_finsetSum {a : F} (ha : a ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons b t hb ih => rw [prod_cons, sum_cons, zpow_add₀ ha, ih]

variable (D)

/-- The saddle equations of the potential at the exponentials `W` of the saddle. -/
structure IsCriticalPower (W : Fin n → F) : Prop where
  ne_zero : ∀ i, W i ≠ 0
  monomial_ne_one : ∀ j, ∏ l, W l ^ (D.term j).coeff l ≠ 1
  equation : ∀ i,
    (∏ j, (1 - ∏ l, W l ^ (D.term j).coeff l) ^ ((D.term j).sign * (D.term j).coeff i)) *
      ∏ l, W l ^ slopeExponent D (Pi.single i 1) l = (-1) ^ signExponent D (Pi.single i 1)

/-- The factor of a translation of the residues by `k`. -/
def shiftFactor (ζ : F) (θ : Fin n → F) (k : Fin n → ℤ) : F :=
  (-1) ^ signExponent D k * ζ ^ powerExponent D k * (∏ i, θ i ^ slopeExponent D k i) *
    ∏ j, twistProduct ζ (∏ i, θ i ^ (D.term j).coeff i) (D.term j).offset
      (∑ i, (D.term j).coeff i * k i) ^ (D.term j).sign

theorem map_cuspTwist {G : Type*} [Field G] (f : F →+* G) (c : ℕ) (ζ : F) (θ : Fin n → F) :
    f (cuspTwist D c ζ θ) = cuspTwist D c (f ζ) fun i => f (θ i) := by
  simp [cuspTwist, twistSummand, map_twistProduct, map_zpow₀]

variable {D}

theorem IsCriticalPower.theta_ne_zero (hc : 0 < c) (hθ : IsCriticalPower D fun i => θ i ^ c)
    (i : Fin n) : θ i ≠ 0 := fun h => hθ.ne_zero i (by simp [h, hc.ne'])

theorem monomial_pow (T : DilogTerm n) (θ : Fin n → F) (c : ℕ) :
    (∏ i, θ i ^ T.coeff i) ^ c = ∏ i, (θ i ^ c) ^ T.coeff i := by
  rw [← prod_pow]
  exact prod_congr rfl fun i _ => by
    rw [← zpow_natCast (θ i ^ T.coeff i), ← zpow_natCast (θ i), ← zpow_mul, ← zpow_mul, mul_comm]

theorem IsCriticalPower.pow_ne_one (hθ : IsCriticalPower D fun i => θ i ^ c)
    (j : Fin D.numTerms) : (∏ i, θ i ^ (D.term j).coeff i) ^ c ≠ 1 := by
  rw [monomial_pow]
  exact hθ.monomial_ne_one j

/-- **Translating the residues** is multiplying `θ` by powers of the root. -/
theorem twistSummand_add (hD : HasRootPhase D) (hζ : IsPrimitiveRoot ζ c) (hc : 0 < c)
    (hθ : IsCriticalPower D fun i => θ i ^ c) (σ k : Fin n → ℤ) :
    twistSummand D ζ θ (σ + k) =
      shiftFactor D ζ θ k * twistSummand D ζ (fun i => θ i * ζ ^ k i) σ := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hc.ne'
  have hterm : ∀ j, twistProduct ζ (∏ i, θ i ^ (D.term j).coeff i) (D.term j).offset
      (∑ i, (D.term j).coeff i * (σ + k) i) =
      twistProduct ζ (∏ i, θ i ^ (D.term j).coeff i) (D.term j).offset
          (∑ i, (D.term j).coeff i * k i) *
        twistProduct ζ (∏ i, (θ i * ζ ^ k i) ^ (D.term j).coeff i) (D.term j).offset
          (∑ i, (D.term j).coeff i * σ i) := fun j => by
    rw [show ∏ i, (θ i * ζ ^ k i) ^ (D.term j).coeff i = (∏ i, θ i ^ (D.term j).coeff i) *
        ζ ^ (∑ i, (D.term j).coeff i * k i) by
      simp only [zpow_finsetSum hζ0, mul_zpow, prod_mul_distrib, ← zpow_mul, mul_comm (k _)],
      twistProduct_mul_zpow hζ0, ← twistProduct_add hζ (hθ.pow_ne_one j)]
    congr 1
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  have hpow : ζ ^ (∑ i, k i * slopeExponent D σ i) = ∏ i, (ζ ^ k i) ^ slopeExponent D σ i := by
    simp only [zpow_finsetSum hζ0, ← zpow_mul]
  simp only [twistSummand, shiftFactor, hterm, mul_zpow, prod_mul_distrib, signExponent_add hD,
    powerExponent_add hD, slopeExponent_add hD, zpow_add₀ hζ0,
    zpow_add₀ (hθ.theta_ne_zero hc _), zpow_add₀ (neg_ne_zero.2 (one_ne_zero (α := F))), hpow]
  ring

theorem shiftFactor_ne_zero (hζ : IsPrimitiveRoot ζ c) (hc : 0 < c)
    (hθ : IsCriticalPower D fun i => θ i ^ c) (k : Fin n → ℤ) : shiftFactor D ζ θ k ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (zpow_ne_zero _ (hζ.ne_zero hc.ne')))
      (prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hθ.theta_ne_zero hc i)))
    (prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (twistProduct_ne_zero hζ (hθ.pow_ne_one j) _ _))

/-- `ζ ^ (c choose 2)` at a primitive root. -/
theorem pow_choose_two_eq (hζ : IsPrimitiveRoot ζ c) (hc : 0 < c) :
    ζ ^ c.choose 2 = (-1) ^ (c + 1) := by
  rcases Nat.even_or_odd' c with ⟨m, rfl | rfl⟩
  · have h : ζ ^ m = -1 := (IsPrimitiveRoot.eq_neg_one_of_two_right
      (hζ.pow hc (show 2 * m = m * 2 by ring)))
    rw [Nat.choose_two_right, Nat.mul_assoc, Nat.mul_div_cancel_left _ two_pos, pow_mul, h,
      show 2 * m - 1 = 2 * (m - 1) + 1 by omega]
    simp [pow_succ, pow_mul]
  · rw [Nat.choose_two_right, show (2 * m + 1) * (2 * m + 1 - 1) / 2 = (2 * m + 1) * m by
      rw [show 2 * m + 1 - 1 = 2 * m by omega, Nat.mul_left_comm,
        Nat.mul_div_cancel_left _ two_pos], pow_mul, hζ.pow_eq_one]
    simp [pow_succ, pow_mul]

/-- A translation by a multiple of `c` changes nothing. -/
theorem shiftFactor_mul_order (hD : HasRootPhase D) (hlin : ∀ i, D.lin i = -D.linN i)
    (hζ : IsPrimitiveRoot ζ c) (hc : 0 < c) (hθ : IsCriticalPower D fun i => θ i ^ c)
    (k : Fin n → ℤ) : shiftFactor D ζ θ (fun i => (c : ℤ) * k i) = 1 := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hc.ne'
  have h1 : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hsym : ∀ j, twistProduct ζ (∏ i, θ i ^ (D.term j).coeff i) (D.term j).offset
      (∑ i, (D.term j).coeff i * ((c : ℤ) * k i)) ^ (D.term j).sign =
      ∏ i, ((1 - ∏ l, (θ l ^ c) ^ (D.term j).coeff l) ^
        ((D.term j).sign * (D.term j).coeff i)) ^ k i := fun j => by
    simp only [mul_left_comm _ (c : ℤ), ← mul_sum]
    rw [twistProduct_mul_order hζ hc (hθ.pow_ne_one j), monomial_pow, ← zpow_mul, sum_mul,
      zpow_finsetSum (sub_ne_zero.2 (Ne.symm (hθ.monomial_ne_one j)))]
    exact prod_congr rfl fun i _ => by rw [← zpow_mul]; ring_nf
  have hpol : ∏ l, θ l ^ slopeExponent D (fun i => (c : ℤ) * k i) l =
      ∏ i, (∏ l, (θ l ^ c) ^ slopeExponent D (Pi.single i 1) l) ^ k i := by
    simp only [← prod_zpow]
    rw [prod_comm]
    refine prod_congr rfl fun l _ => ?_
    rw [show slopeExponent D (fun i => (c : ℤ) * k i) l =
        (c : ℤ) * ∑ i, slopeExponent D (Pi.single i 1) l * k i by
      apply Int.cast_injective (α := ℚ)
      simp only [Int.cast_mul, Int.cast_sum, slopeExponent_cast hD, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp [Pi.single_apply]
      ring, zpow_mul, zpow_natCast, zpow_finsetSum (hθ.ne_zero l)]
    simp only [zpow_mul]
  have hsign : ((-1 : F) ^ signExponent D fun i => (c : ℤ) * k i) *
      ζ ^ powerExponent D (fun i => (c : ℤ) * k i) = (-1) ^ signExponent D k := by
    rw [powerExponent_mul hD hlin, signExponent_mul hD, zpow_add₀ hζ0, zpow_mul, zpow_mul,
      zpow_mul ζ, show (c : ℤ) ^ 2 = ((c ^ 2 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
      zpow_natCast, zpow_natCast, pow_choose_two_eq hζ hc, sq, pow_mul, hζ.pow_eq_one, one_pow,
      one_zpow, one_mul, ← mul_zpow, ← pow_add, show c + (c + 1) = 2 * c + 1 by omega, pow_succ,
      pow_mul]
    simp
  have hk : (-1 : F) ^ signExponent D k =
      ∏ i, ((-1 : F) ^ signExponent D (Pi.single i 1)) ^ k i := by
    rw [show signExponent D k = ∑ i, signExponent D (Pi.single i 1) * k i by
      apply Int.cast_injective (α := ℚ)
      simp [(hD _).2, mul_sum, Pi.single_apply, mul_assoc], zpow_finsetSum h1]
    simp only [zpow_mul]
  rw [shiftFactor, hsign, hk, hpol, prod_congr rfl fun j _ => hsym j, prod_comm,
    mul_assoc, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_eq_one fun i _ => ?_
  rw [prod_zpow, mul_comm ((_ : F) ^ k i) (_ ^ k i), ← mul_zpow, hθ.equation, ← mul_zpow,
    ← zpow_add₀ h1, show signExponent D (Pi.single i 1) + signExponent D (Pi.single i 1) =
      2 * signExponent D (Pi.single i 1) by ring, zpow_mul]
  simp

/-- The summands depend on the residues alone. -/
theorem twistSummand_congr (hD : HasRootPhase D) (hlin : ∀ i, D.lin i = -D.linN i)
    (hζ : IsPrimitiveRoot ζ c) (hc : 0 < c) (hθ : IsCriticalPower D fun i => θ i ^ c)
    {σ σ' : Fin n → ℤ} (h : ∀ i, σ i ≡ σ' i [ZMOD c]) :
    twistSummand D ζ θ σ = twistSummand D ζ θ σ' := by
  choose k hk using fun i => Int.modEq_iff_dvd.1 (h i)
  rw [show σ' = σ + fun i => (c : ℤ) * k i from funext fun i => by simp [← hk i],
    twistSummand_add hD hζ hc hθ, shiftFactor_mul_order hD hlin hζ hc hθ, one_mul]
  congr 1
  funext i
  rw [zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow, mul_one]

/-- **The shift of the twist.** -/
theorem shiftFactor_mul_cuspTwist (hD : HasRootPhase D) (hlin : ∀ i, D.lin i = -D.linN i)
    (hζ : IsPrimitiveRoot ζ c) (hc : 0 < c) (hθ : IsCriticalPower D fun i => θ i ^ c)
    (k : Fin n → ℤ) :
    shiftFactor D ζ θ k * cuspTwist D c ζ (fun i => θ i * ζ ^ k i) = cuspTwist D c ζ θ := by
  have hc' : (0 : ℤ) < c := Int.natCast_pos.2 hc
  rw [cuspTwist, mul_sum,
    sum_congr rfl fun σ _ => (twistSummand_add hD hζ hc hθ (fun i => (σ i : ℤ)) k).symm]
  have hcast : ∀ z : ℤ, ((z % (c : ℤ)).toNat : ℤ) = z % c := fun z =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hc'.ne')
  have hmem : ∀ z : ℤ, (z % (c : ℤ)).toNat ∈ range c := fun z => by
    rw [mem_range]
    have := hcast z
    have := Int.emod_lt_of_pos z hc'
    omega
  refine sum_nbij' (fun σ i => (((σ i : ℤ) + k i) % (c : ℤ)).toNat)
    (fun σ i => (((σ i : ℤ) - k i) % (c : ℤ)).toNat)
    (fun σ _ => Fintype.mem_piFinset.2 fun i => hmem _)
    (fun σ _ => Fintype.mem_piFinset.2 fun i => hmem _) ?_ ?_ ?_
  · intro σ hσ
    funext i
    have h := mem_range.1 (Fintype.mem_piFinset.1 hσ i)
    simp only [hcast, Int.emod_sub_emod, add_sub_cancel_right]
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast h), Int.toNat_natCast]
  · intro σ hσ
    funext i
    have h := mem_range.1 (Fintype.mem_piFinset.1 hσ i)
    simp only [hcast, Int.emod_add_emod, sub_add_cancel]
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast h), Int.toNat_natCast]
  · intro σ _
    exact twistSummand_congr hD hlin hζ hc hθ fun i => by
      rw [hcast]; exact (Int.mod_modEq _ _).symm

/-- **The change of the root.** If a homomorphism of fields takes `ζ` to `ζ'` and the powers
`θ i ^ c` to those of `θ'`, the twist at `(ζ, θ)` is not zero when that at `(ζ', θ')` is not. -/
theorem cuspTwist_ne_zero_of_ringHom {G : Type*} [Field G] (f : F →+* G) (hD : HasRootPhase D)
    (hlin : ∀ i, D.lin i = -D.linN i) {ζ' : G} {θ' : Fin n → G} (hζ : IsPrimitiveRoot ζ' c)
    (hc : 0 < c) (hθ : IsCriticalPower D fun i => θ' i ^ c) (hfζ : f ζ = ζ')
    (hfθ : ∀ i, f (θ i) ^ c = θ' i ^ c) (h : cuspTwist D c ζ' θ' ≠ 0) :
    cuspTwist D c ζ θ ≠ 0 := fun h0 => h <| by
  have : NeZero c := ⟨hc.ne'⟩
  have hk : ∀ i, ∃ k : ℕ, ζ' ^ k = f (θ i) / θ' i := fun i => by
    obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one (ξ := f (θ i) / θ' i) (by
      rw [div_pow, hfθ, div_self (hθ.ne_zero i)])
    exact ⟨k, hk⟩
  choose k hk using hk
  have he : (fun i => f (θ i)) = fun i => θ' i * ζ' ^ (k i : ℤ) := funext fun i => by
    rw [zpow_natCast, hk, mul_div_cancel₀ _ (hθ.theta_ne_zero hc i)]
  rw [← shiftFactor_mul_cuspTwist hD hlin hζ hc hθ (fun i => (k i : ℤ)), ← he, ← hfζ,
    ← map_cuspTwist, h0, map_zero, mul_zero]

end VolumeConjecture.ModularityAux

end
