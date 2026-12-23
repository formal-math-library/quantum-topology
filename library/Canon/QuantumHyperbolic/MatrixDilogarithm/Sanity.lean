/-
Tests of the matrix quantum dilogarithms.
-/
import Canon.Lemmas.SpineCalculus.Dilogarithm.Analytic
import Canon.Lemmas.SpineCalculus.Dilogarithm.Pentagon
import Canon.Lemmas.SpineCalculus.Dilogarithm.RootTwist
import Canon.Lemmas.SpineCalculus.Dilogarithm.Symmetry
import Canon.QuantumHyperbolic.MatrixDilogarithm
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Tests of the matrix quantum dilogarithms

The values `g (0) = 1`, `|g (1)|² = N` and `h (1) = 1`, the period of `ω` on the curve
`x ^ N + y ^ N = z ^ N`, the values of entries, and the fact that `R̄` is the inverse of `R` and
that symmetrised dilogarithms of opposite sign and charge are inverse to each other.  Also the
dependence on the determinations of the roots, the exchange of two neighbouring vertices and the
charged pentagon identity.  The function `g` takes at every point the value of a plane with cuts
turned away from it, and every continuation of `g`, along cuts turned in any way, and every other
root change `h` by `N`-th roots of unity only.
-/

namespace QuantumHyperbolic.MatrixDilogarithmTest

open Finset
open scoped ComplexConjugate

variable (N : ℕ) [NeZero N]

/-- The character `a ↦ exp (2πi a / N)` of `ℤ / N`. -/
noncomputable abbrev chi : AddChar (ZMod N) ℂ := ZMod.stdAddChar

theorem chi_natCast (j : ℕ) : (chi N) (j : ZMod N) = (chi N) 1 ^ j := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_one]

theorem chi_ne_zero (a : ZMod N) : (chi N) a ≠ 0 := by
  simp [ZMod.stdAddChar_apply]

theorem chi_pow_card (a : ZMod N) : (chi N) a ^ N = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    AddChar.map_zero_eq_one]

theorem chi_isPrimitiveRoot : IsPrimitiveRoot ((chi N) 1) N := by
  have h := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  convert h using 1
  simpa using ZMod.stdAddChar_coe (N := N) 1

/-- The product of `1 - u ζ ^ a` over all residues is `1 - u ^ N`. -/
theorem prod_one_sub (u : ℂ) : ∏ j ∈ range N, (1 - u * (chi N) (j : ZMod N)) = 1 - u ^ N := by
  have h := congrArg (Polynomial.eval 1)
    (X_pow_sub_C_eq_prod (chi_isPrimitiveRoot N) (Nat.pos_of_ne_zero (NeZero.ne N))
      (rfl : u ^ N = u ^ N))
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    one_pow, Polynomial.eval_prod] at h
  rw [h]
  exact prod_congr rfl fun j _ => by rw [chi_natCast, mul_comm]

theorem one_sub_ne_zero {u : ℂ} (hu : u ^ N ≠ 1) (a : ZMod N) : 1 - u * (chi N) a ≠ 0 := fun h => hu <| by
  have h1 : u * (chi N) a = 1 := (sub_eq_zero.1 h).symm
  simpa [mul_pow, chi_pow_card] using congrArg (· ^ N) h1

/-- `g (0) = 1`. -/
theorem dilogG_zero : dilogG N 0 = 1 := by
  simp [dilogG]

theorem dilogG_ne_zero {u : ℂ} (hu : ∀ j ∈ Ico 1 N, 1 - u * (chi N) (j : ZMod N) ≠ 0) :
    dilogG N u ≠ 0 := by
  refine prod_ne_zero_iff.2 fun j hj => ?_
  rw [Ne, Complex.cpow_eq_zero_iff]
  exact fun h => hu j hj h.1

theorem chi_natCast_ne_one {j : ℕ} (hj : j ∈ Ico 1 N) : (chi N) (j : ZMod N) ≠ 1 := by
  rw [mem_Ico] at hj
  rw [chi_natCast]
  exact fun h => (chi_isPrimitiveRoot N).pow_ne_one_of_pos_of_lt (by omega) hj.2 h

theorem dilogG_one_ne_zero : dilogG N 1 ≠ 0 :=
  dilogG_ne_zero N fun j hj => by
    rw [one_mul]; exact sub_ne_zero.2 (chi_natCast_ne_one N hj).symm

/-- `h (1) = 1`. -/
theorem dilogH_one : dilogH N 1 = 1 := by
  simp [dilogH, dilogG_one_ne_zero N]

theorem dilogH_ne_zero {u : ℂ} (h0 : u ≠ 0) (hu : u ^ N ≠ 1) : dilogH N u ≠ 0 :=
  div_ne_zero (mul_ne_zero (zpow_ne_zero _ h0)
    (dilogG_ne_zero N fun _ _ => one_sub_ne_zero N hu _)) (dilogG_one_ne_zero N)

/-- `|g (1)|² = N`, the value given in the source. -/
theorem norm_dilogG_one_sq : ‖dilogG N 1‖ ^ 2 = N := by
  set a : ℕ → ℝ := fun j => ‖1 - (chi N) (j : ZMod N)‖ with ha
  have hrefl : ∀ j ∈ Ico 1 N, a (N - j) = a j := by
    intro j hj
    rw [mem_Ico] at hj
    simp only [ha]
    rw [Nat.cast_sub hj.2.le, ZMod.natCast_self, zero_sub, AddChar.map_neg_eq_inv]
    rw [ZMod.stdAddChar_apply, ← Circle.coe_inv, Circle.coe_inv_eq_conj]
    rw [← Complex.norm_conj (1 - _)]
    simp
  have hprod : ∏ j ∈ Ico 1 N, a j = N := by
    have hN := Nat.pos_of_ne_zero (NeZero.ne N)
    rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne N) with ⟨m, rfl⟩
    have := (chi_isPrimitiveRoot (m + 1)).prod_one_sub_pow_eq_order
    simp only [ha]
    rw [← norm_prod, prod_Ico_eq_prod_range]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have e : ∏ k ∈ range m, (1 - (ZMod.stdAddChar : AddChar (ZMod (m + 1)) ℂ) ((1 + k : ℕ) : ZMod (m + 1))) = ((m + 1 : ℕ) : ℂ) := by
      rw [← (by simpa using this : _ = ((m + 1 : ℕ) : ℂ))]
      exact prod_congr rfl fun k _ => by rw [chi_natCast, Nat.add_comm 1 k]
    rw [e]
    exact Complex.norm_natCast (m + 1)
  have hnorm : ‖dilogG N 1‖ = ∏ j ∈ Ico 1 N, a j ^ ((j : ℝ) / N) := by
    rw [dilogG, norm_prod]
    refine prod_congr rfl fun j _ => ?_
    rw [one_mul, show ((j : ℂ) / (N : ℂ)) = (((j : ℝ) / N : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_real]
  have hflip : ∏ j ∈ Ico 1 N, a j ^ ((j : ℝ) / N) =
      ∏ j ∈ Ico 1 N, a j ^ (((N - j : ℕ) : ℝ) / N) := by
    have := prod_Ico_reflect (fun i => a i ^ ((i : ℝ) / N)) 1 (m := N) (n := N) (by omega)
    rw [show N + 1 - N = 1 by omega, show N + 1 - 1 = N by omega] at this
    rw [← this]
    exact prod_congr rfl fun j hj => by rw [hrefl j hj]
  calc ‖dilogG N 1‖ ^ 2
      = ∏ j ∈ Ico 1 N, (a j ^ ((j : ℝ) / N) * a j ^ (((N - j : ℕ) : ℝ) / N)) := by
        rw [prod_mul_distrib, ← hflip, hnorm, sq]
    _ = ∏ j ∈ Ico 1 N, a j := prod_congr rfl fun j hj => by
        have hpos : 0 < a j := norm_pos_iff.2 (sub_ne_zero.2 (chi_natCast_ne_one N hj).symm)
        rw [← Real.rpow_add hpos, ← add_div, Nat.cast_sub (mem_Ico.1 hj).2.le,
          add_sub_cancel, div_self (Nat.cast_ne_zero.2 (NeZero.ne N)), Real.rpow_one]
    _ = N := hprod

/-- `ω (x, y, z | 0) = 1`. -/
theorem omega_zero (x y z : ℂ) : omega N x y z 0 = 1 := by
  simp [omega]

section Curve

variable {x y z : ℂ}

omit [NeZero N] in
theorem ratio_pow (hc : x ^ N + y ^ N = z ^ N) (hz : z ≠ 0) :
    (y / z) ^ N = 1 - (x / z) ^ N := by
  rw [div_pow, div_pow, eq_sub_iff_add_eq, ← add_div, add_comm, hc,
    div_self (pow_ne_zero _ hz)]

omit [NeZero N] in
theorem ratio_ne_one (hc : x ^ N + y ^ N = z ^ N) (hy : y ≠ 0) (hz : z ≠ 0) :
    (x / z) ^ N ≠ 1 := fun h => by
  have := ratio_pow N hc hz
  rw [h, sub_self] at this
  exact pow_ne_zero N (div_ne_zero hy hz) this

/-- The recursion of `ω` holds for every residue: this is the period `N` on the curve. -/
theorem omega_add_one (hc : x ^ N + y ^ N = z ^ N) (hy : y ≠ 0) (hz : z ≠ 0) (n : ZMod N) :
    omega N x y z (n + 1) = omega N x y z n * ((y / z) / (1 - x / z * (chi N) (n + 1))) := by
  have hstep : ∀ k : ℕ, ∏ j ∈ Icc 1 (k + 1), (y / z) / (1 - x / z * (chi N) (j : ZMod N)) =
      (∏ j ∈ Icc 1 k, (y / z) / (1 - x / z * (chi N) (j : ZMod N))) *
        ((y / z) / (1 - x / z * (chi N) ((k + 1 : ℕ) : ZMod N))) := fun k =>
    prod_Icc_succ_top (by omega) _
  have hlast : n + 1 = ((n.val + 1 : ℕ) : ZMod N) := by rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  rcases (Nat.succ_le_of_lt (ZMod.val_lt n)).lt_or_eq with hlt | heq
  · have hv : (n + 1).val = n.val + 1 := by rw [hlast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    simp only [omega, hv]
    rw [hstep, ← hlast]
  · have h1 : n.val + 1 = N := heq
    rw [hlast, h1, ZMod.natCast_self, omega_zero]
    rw [omega, ← ZMod.natCast_self N]
    have e : (∏ j ∈ Icc 1 n.val, (y / z) / (1 - x / z * (chi N) (j : ZMod N))) *
        ((y / z) / (1 - x / z * (chi N) ((N : ℕ) : ZMod N))) =
        ∏ j ∈ Icc 1 N, (y / z) / (1 - x / z * (chi N) (j : ZMod N)) := by
      have := hstep n.val
      rw [h1] at this
      exact this.symm
    rw [e, prod_div_distrib, prod_const, Nat.card_Icc]
    have hp : ∏ j ∈ Icc 1 N, (1 - x / z * (chi N) (j : ZMod N)) = 1 - (x / z) ^ N := by
      rw [← prod_one_sub N (x / z)]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
      rw [← Ico_add_one_right_eq_Icc 1 N, prod_Ico_eq_prod_range, Nat.add_sub_cancel]
      conv_lhs => rw [show range N = range (m + 1) by rw [hm], prod_range_succ]
      conv_rhs => rw [show range N = range (m + 1) by rw [hm], prod_range_succ']
      have hmN : ((1 + m : ℕ) : ZMod N) = ((0 : ℕ) : ZMod N) := by
        rw [show 1 + m = N by omega, ZMod.natCast_self, Nat.cast_zero]
      rw [hmN]
      exact congrArg (· * _) (prod_congr rfl fun k _ => by rw [add_comm])
    rw [hp, Nat.add_sub_cancel, ratio_pow N hc hz,
      div_self (sub_ne_zero.2 (ratio_ne_one N hc hy hz).symm)]

theorem omega_ne_zero (hc : x ^ N + y ^ N = z ^ N) (hy : y ≠ 0) (hz : z ≠ 0) (n : ZMod N) :
    omega N x y z n ≠ 0 :=
  prod_ne_zero_iff.2 fun _ _ =>
    div_ne_zero (div_ne_zero hy hz) (one_sub_ne_zero N (ratio_ne_one N hc hy hz) _)

theorem curve_shift (hc : x ^ N + y ^ N = z ^ N) : (x / (chi N) 1) ^ N + y ^ N = z ^ N := by
  rw [div_pow, chi_pow_card, div_one, hc]

/-- `ω (x / ζ, y, z | n) = ω (x, y, z | n) (1 - (x / z) ζ ^ n) / (1 - x / z)`. -/
theorem omega_shift (hc : x ^ N + y ^ N = z ^ N) (hy : y ≠ 0) (hz : z ≠ 0) (n : ZMod N) :
    omega N (x / (chi N) 1) y z n * (1 - x / z) = omega N x y z n * (1 - x / z * (chi N) n) := by
  rw [← ZMod.natCast_zmod_val n]
  induction n.val with
  | zero => simp [omega_zero]
  | succ k ih =>
    rw [Nat.cast_succ, omega_add_one N (curve_shift N hc) hy hz, omega_add_one N hc hy hz]
    have e : x / (chi N) 1 / z * (chi N) ((k : ZMod N) + 1) = x / z * (chi N) (k : ZMod N) := by
      rw [AddChar.map_add_eq_mul]
      field_simp [chi_ne_zero]
    rw [e]
    have h1 := one_sub_ne_zero N (ratio_ne_one N hc hy hz) (k : ZMod N)
    have h2 := one_sub_ne_zero N (ratio_ne_one N hc hy hz) ((k : ZMod N) + 1)
    rw [mul_right_comm, ih, mul_assoc, mul_div_cancel₀ _ h1, mul_assoc, div_mul_cancel₀ _ h2]

/-- `ω (x, y, z | n + k) ∏ (1 - (x / z) ζ ^ (n + i)) = ω (x, y, z | n) (y / z) ^ k`. -/
theorem omega_add_natCast (hc : x ^ N + y ^ N = z ^ N) (hy : y ≠ 0) (hz : z ≠ 0) (n : ZMod N)
    (k : ℕ) : omega N x y z (n + k) * ∏ i ∈ Icc 1 k, (1 - x / z * (chi N) (n + i)) =
      omega N x y z n * (y / z) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, omega_add_one N hc hy hz, prod_Icc_succ_top (by omega),
      pow_succ, ← mul_assoc (omega N x y z n), ← ih, Nat.cast_succ, ← add_assoc]
    linear_combination (omega N x y z (n + k) * ∏ i ∈ Icc 1 k, (1 - x / z * (chi N) (n + i))) *
      div_mul_cancel₀ (y / z) (one_sub_ne_zero N (ratio_ne_one N hc hy hz) (n + k + 1))

theorem sum_chi_mul {k : ZMod N} (hk : k ≠ 0) : ∑ n : ZMod N, (chi N) (k * n) = 0 := by
  simpa [mul_comm k, hk] using AddChar.sum_mulShift k (ZMod.isPrimitive_stdAddChar N)

/-- A sum of roots of unity against a product of fewer factors than the shift vanishes. -/
theorem sum_chi_mul_prod (u : ℂ) (j : ℕ) : ∀ m : ZMod N, (∀ s ≤ j, m + (s : ℕ) ≠ 0) →
    ∑ n : ZMod N, (chi N) (m * n) * ∏ i ∈ Icc 1 j, (1 - u * (chi N) (n + i)) = 0 := by
  induction j with
  | zero => intro m hm; simpa using sum_chi_mul N (by simpa using hm 0 le_rfl)
  | succ j ih =>
    intro m hm
    have e : ∀ n : ZMod N, (chi N) (m * n) * ∏ i ∈ Icc 1 (j + 1), (1 - u * (chi N) (n + i)) =
        (chi N) (m * n) * ∏ i ∈ Icc 1 j, (1 - u * (chi N) (n + i)) -
          u * (chi N) ((j + 1 : ℕ) : ZMod N) *
            ((chi N) ((m + 1) * n) * ∏ i ∈ Icc 1 j, (1 - u * (chi N) (n + i))) := fun n => by
      rw [prod_Icc_succ_top (by omega), add_mul m 1 n, one_mul, AddChar.map_add_eq_mul,
        AddChar.map_add_eq_mul]
      ring
    rw [sum_congr rfl fun n _ => e n, sum_sub_distrib, ← mul_sum,
      ih m (fun s hs => hm s (hs.trans (Nat.le_succ j))),
      ih (m + 1) (fun s hs => by simpa [add_comm, add_left_comm] using hm (s + 1) (by omega))]
    ring

/-- The sum of `1 / (1 - u ζ ^ n)` over all residues is `N / (1 - u ^ N)`. -/
theorem sum_inv_one_sub {u : ℂ} (hu : u ^ N ≠ 1) :
    ∑ n : ZMod N, (1 - u * (chi N) n)⁻¹ = N / (1 - u ^ N) := by
  have hgeo : ∀ n : ZMod N, (1 - u * (chi N) n)⁻¹ = (∑ j ∈ range N, (u * (chi N) n) ^ j) / (1 - u ^ N) :=
    fun n => by
      rw [eq_div_iff (sub_ne_zero.2 (Ne.symm hu)), inv_mul_eq_iff_eq_mul₀ (one_sub_ne_zero N hu n),
        mul_neg_geom_sum, mul_pow, chi_pow_card, mul_one]
  rw [sum_congr rfl fun n _ => hgeo n, ← sum_div, sum_comm]
  congr 1
  rw [sum_eq_single 0]
  · simp
  · intro j hj hj0
    have hk : (j : ZMod N) ≠ 0 := fun h => by
      rw [ZMod.natCast_eq_zero_iff] at h
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) h) (not_le.2 (mem_range.1 hj))
    simp_rw [mul_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← mul_sum]
    rw [sum_chi_mul N hk, mul_zero]
  · intro h; exact absurd (mem_range.2 (Nat.pos_of_ne_zero (NeZero.ne N))) h

/-- `R̄` is the inverse of the matrix `R`. -/
theorem matrixDilog_mul_matrixDilogInv (hc : x ^ N + y ^ N = z ^ N) (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : z ≠ 0) (α β α' β' : ZMod N) :
    ∑ γ, ∑ δ, matrixDilog N x y z α β γ δ * matrixDilogInv N x y z α' β' γ δ =
      if α = α' ∧ β = β' then 1 else 0 := by
  set u := x / z with hu
  set v := y / z with hv
  set p' : ZMod N := ((N / 2 + 1 : ℕ) : ZMod N)
  have hu1 : u ^ N ≠ 1 := ratio_ne_one N hc hy hz
  have hv0 : v ≠ 0 := div_ne_zero hy hz
  have hu' : 1 - u ≠ 0 := by simpa using one_sub_ne_zero N hu1 0
  by_cases hb : β = β'
  swap
  · rw [if_neg fun h => hb h.2]
    refine sum_eq_zero fun γ _ => sum_eq_zero fun δ _ => ?_
    simp only [matrixDilog, matrixDilogInv]
    by_cases h1 : γ + δ = β
    · rw [if_neg fun h2 => hb (h1.symm.trans h2), mul_zero]
    · rw [if_neg h1, zero_mul]
  subst hb
  set H := dilogH N (z / x)
  have hH : H ≠ 0 := dilogH_ne_zero N (div_ne_zero hz hx) fun h => hu1 <| by
    rw [hu, ← inv_div, inv_pow, h, inv_one]
  set B := (∑ k ∈ range N, u ^ k) / (N : ℂ) with hB
  -- reduce to one sum over `n = γ - α`
  have step : ∀ γ, ∑ δ, matrixDilog N x y z α β γ δ * matrixDilogInv N x y z α' β γ δ =
      B * (chi N) ((α - α') * (β - γ) + p' * (α ^ 2 - α' ^ 2)) *
        (omega N x y z (γ - α) / omega N (x / (chi N) 1) y z (γ - α')) := by
    intro γ
    rw [sum_eq_single (β - γ)]
    · simp only [matrixDilog, matrixDilogInv, add_sub_cancel, if_true]
      rw [show (α - α') * (β - γ) + p' * (α ^ 2 - α' ^ 2) = (α * (β - γ) + p' * α ^ 2) +
        (-(α' * (β - γ)) - p' * α' ^ 2) by ring,
        AddChar.map_add_eq_mul _ (α * (β - γ) + p' * α ^ 2)]
      change H * (chi N) (α * (β - γ) + p' * α ^ 2) * omega N x y z (γ - α) *
          (B / H * (chi N) (-(α' * (β - γ)) - p' * α' ^ 2) / omega N (x / (chi N) 1) y z (γ - α')) =
        B * ((chi N) (α * (β - γ) + p' * α ^ 2) * (chi N) (-(α' * (β - γ)) - p' * α' ^ 2)) *
          (omega N x y z (γ - α) / omega N (x / (chi N) 1) y z (γ - α'))
      field_simp
    · intro δ _ hδ
      rw [matrixDilog, if_neg fun h => hδ (by rw [← h]; abel), zero_mul]
    · intro h; exact absurd (mem_univ _) h
  rw [sum_congr rfl fun γ _ => step γ]
  obtain ⟨k, hk, hkN⟩ : ∃ k : ℕ, (k : ZMod N) = α - α' ∧ k < N :=
    ⟨_, ZMod.natCast_zmod_val _, ZMod.val_lt _⟩
  rw [← Fintype.sum_equiv (Equiv.addLeft α)
    (fun n => B * (chi N) ((α - α') * (β - (α + n)) + p' * (α ^ 2 - α' ^ 2)) *
      (omega N x y z n / omega N (x / (chi N) 1) y z (n + k))) _ fun n => by
        simp only [Equiv.coe_addLeft, add_sub_cancel_left, hk]
        ring_nf]
  have hω := fun m => omega_ne_zero N hc hy hz m
  have h1 := fun m => one_sub_ne_zero N hu1 (m : ZMod N)
  have ratio : ∀ n : ZMod N, omega N x y z n / omega N (x / (chi N) 1) y z (n + k) =
      (1 - u) * (∏ i ∈ Icc 1 k, (1 - u * (chi N) (n + i))) / (v ^ k * (1 - u * (chi N) (n + k))) := fun n => by
    have s := omega_shift N hc hy hz (n + k)
    have a := omega_add_natCast N hc hy hz n k
    rw [← hu] at s a
    rw [← hv] at a
    rw [div_eq_div_iff (omega_ne_zero N (curve_shift N hc) hy hz _)
      (mul_ne_zero (pow_ne_zero _ hv0) (h1 _)), ← mul_assoc, ← a]
    linear_combination (∏ i ∈ Icc 1 k, (1 - u * (chi N) (n + i))) * s * (-1)
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hα : α = α' := sub_eq_zero.1 (by simpa using hk.symm)
    subst hα
    rw [if_pos ⟨rfl, rfl⟩]
    simp only [ratio]
    simp only [sub_self, zero_mul, mul_zero, add_zero, AddChar.map_zero_eq_one, mul_one,
      Nat.cast_zero, pow_zero, one_mul, Icc_eq_empty_of_lt zero_lt_one, prod_empty]
    rw [← mul_sum, sum_congr rfl fun n _ => div_eq_mul_inv (1 - u) _, ← mul_sum,
      sum_inv_one_sub N hu1, hB, ← geom_sum_mul_neg u N]
    have hG : (∑ k ∈ range N, u ^ k) ≠ 0 := fun h => by
      have := geom_sum_mul_neg u N
      rw [h, zero_mul] at this
      exact hu1 (sub_eq_zero.1 this.symm).symm
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    field_simp
  · have hα : α - α' ≠ 0 := fun h => by
      rw [← hk, ZMod.natCast_eq_zero_iff] at h
      exact absurd (Nat.le_of_dvd hkpos h) (not_le.2 hkN)
    rw [if_neg fun h => hα (sub_eq_zero.2 h.1)]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have key := sum_chi_mul_prod N u j (-(α - α')) fun s hs h => by
      rw [← hk, neg_add_eq_zero, ZMod.natCast_eq_natCast_iff'] at h
      rw [Nat.mod_eq_of_lt hkN, Nat.mod_eq_of_lt (by omega)] at h
      omega
    calc _ = ∑ n : ZMod N, (B * (1 - u) / v ^ (j + 1) *
          (chi N) ((α - α') * (β - α) + p' * (α ^ 2 - α' ^ 2))) *
          ((chi N) (-(α - α') * n) * ∏ i ∈ Icc 1 j, (1 - u * (chi N) (n + i))) := by
          refine sum_congr rfl fun n _ => ?_
          rw [ratio n, prod_Icc_succ_top (by omega),
            show (α - α') * (β - (α + n)) + p' * (α ^ 2 - α' ^ 2) =
              ((α - α') * (β - α) + p' * (α ^ 2 - α' ^ 2)) + (-(α - α') * n) by ring,
            AddChar.map_add_eq_mul]
          field_simp [h1]
      _ = 0 := by rw [← mul_sum, key, mul_zero]

end Curve

/-- For `N = 3` the cube of `x g (1) h (x)` is the polynomial `(1 - x ζ) (1 - x ζ²)²`. -/
theorem dilogH_three_cube (x : ℂ) (hx : x ≠ 0) :
    (x * dilogG 3 1 * dilogH 3 x) ^ 3 =
      (1 - x * (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) 1) *
        (1 - x * (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) 2) ^ 2 := by
  have e : x * dilogG 3 1 * dilogH 3 x = dilogG 3 x := by
    rw [dilogH, show -(((3 / 2 : ℕ) : ℤ)) = -1 by norm_num, zpow_neg_one]
    field_simp [dilogG_one_ne_zero 3]
  rw [e, dilogG, show Ico 1 3 = ({1, 2} : Finset ℕ) by decide, prod_pair (by norm_num), mul_pow,
    ← Complex.cpow_nat_mul, ← Complex.cpow_nat_mul]
  norm_num

/-- For `N = 3` the entry of `R̄` with `α = 0`, `β = γ = 1` has `ω (x / ζ, y, z | 1)`, which is
`(y / z) / (1 - x / z)`. -/
theorem matrixDilogInv_three (x y z : ℂ) : matrixDilogInv 3 x y z 0 1 1 0 =
    (1 + x / z + (x / z) ^ 2) / 3 / dilogH 3 (z / x) * ((1 - x / z) / (y / z)) := by
  have e : x / (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) 1 / z *
      (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) 1 = x / z := by
    field_simp [chi_ne_zero]
  simp [matrixDilogInv, omega, show (1 : ZMod 3).val = 1 from rfl, sum_range_succ, e]
  field_simp

/-- The power `g ^ N` is the product of the `(1 - x ζ ^ j) ^ j`. -/
theorem dilogG_pow (x : ℂ) :
    dilogG N x ^ N = ∏ j ∈ Ico 1 N, (1 - x * (chi N) (j : ZMod N)) ^ j :=
  SpineCalculus.Dilogarithm.dilogG_pow_eq_prod x

/-- The function `g` is analytic on the open unit disc; with the last test and `g (0) = 1` this
determines it there. -/
theorem differentiableOn_dilogG : DifferentiableOn ℂ (dilogG N) (Metric.ball 0 1) :=
  SpineCalculus.Dilogarithm.differentiableOn_dilogG

/-- For every `N` the function `h` is `g` normalised at `1`, with the pole `x ^ (-p)` at `0`. -/
theorem pow_mul_dilogH {x : ℂ} (hx : x ≠ 0) :
    x ^ (N / 2) * dilogG N 1 * dilogH N x = dilogG N x := by
  rw [dilogH, zpow_neg, zpow_natCast]
  field_simp [dilogG_one_ne_zero N]

/-- The function `h` is analytic on the punctured unit disc. -/
theorem differentiableOn_dilogH : DifferentiableOn ℂ (dilogH N) (Metric.ball 0 1 \ {0}) := by
  have h : DifferentiableOn ℂ (fun x : ℂ => x ^ (-((N / 2 : ℕ) : ℤ))) (Metric.ball 0 1 \ {0}) :=
    fun x hx => (differentiableAt_zpow.2 (Or.inl hx.2)).differentiableWithinAt
  exact (h.mul ((differentiableOn_dilogG N).mono Set.sdiff_subset)).div_const _

/-- At every point `|g (x)| = √N |x| ^ p |h (x)|`, as `|g (1)| = √N`. -/
theorem norm_dilogG {x : ℂ} (hx : x ≠ 0) :
    ‖dilogG N x‖ = Real.sqrt N * ‖x‖ ^ (N / 2) * ‖dilogH N x‖ := by
  rw [← pow_mul_dilogH N hx, norm_mul, norm_mul, norm_pow, ← norm_dilogG_one_sq,
    Real.sqrt_sq (norm_nonneg _), mul_comm (‖x‖ ^ _)]

/-- The value put at `0` is `0` for `N > 2`. -/
theorem dilogH_zero (hN : 2 < N) : dilogH N 0 = 0 :=
  SpineCalculus.Dilogarithm.dilogH_zero hN

/-- For `N = 5` the function `h` has the pole `x⁻²` at `0`. -/
theorem dilogH_five (x : ℂ) (hx : x ≠ 0) : x ^ 2 * dilogG 5 1 * dilogH 5 x = dilogG 5 x := by
  rw [dilogH, show -(((5 / 2 : ℕ) : ℤ)) = -2 by norm_num, zpow_neg]
  field_simp [dilogG_one_ne_zero 5]

/-- For `N = 5` the entry with `α = δ = 1` and `γ = 1` is `ζ ^ (1 + 3) h (z / x)`. -/
theorem matrixDilog_five (x y z : ℂ) : matrixDilog 5 x y z 1 2 1 1 =
    (ZMod.stdAddChar : AddChar (ZMod 5) ℂ) 4 * dilogH 5 (z / x) := by
  have : (1 : ZMod 5) * 1 + ((5 / 2 + 1 : ℕ) : ZMod 5) * 1 ^ 2 = 4 := by decide
  simp only [matrixDilog, this, sub_self, omega_zero]
  simp [show (1 : ZMod 5) + 1 = 2 by decide, mul_comm]

/-- For `N = 3` the entry of `R̄` with `α = δ = γ = 1` is `[x / z] / h (z / x)`. -/
theorem matrixDilogInv_three' (x y z : ℂ) : matrixDilogInv 3 x y z 1 2 1 1 =
    (1 + x / z + (x / z) ^ 2) / 3 / dilogH 3 (z / x) := by
  have : -((1 : ZMod 3) * 1) - ((3 / 2 + 1 : ℕ) : ZMod 3) * 1 ^ 2 = 0 := by decide
  simp only [matrixDilogInv, this, sub_self, omega_zero]
  simp [show (1 : ZMod 3) + 1 = 2 by decide, sum_range_succ]

/-- For `N = 5` and `α = γ` the exponent is `α δ + 3 α²`, with the square of `α`: `ζ ^ 3` at
`α = 1`, `δ = 0` and `ζ ^ 4` at `α = 2`, `δ = 1`. -/
theorem matrixDilog_five_unequal (x y z : ℂ) :
    matrixDilog 5 x y z 1 1 1 0 =
        (ZMod.stdAddChar : AddChar (ZMod 5) ℂ) 3 * dilogH 5 (z / x) ∧
      matrixDilog 5 x y z 2 3 2 1 =
        (ZMod.stdAddChar : AddChar (ZMod 5) ℂ) 4 * dilogH 5 (z / x) := by
  have e1 : (1 : ZMod 5) * 0 + ((5 / 2 + 1 : ℕ) : ZMod 5) * 1 ^ 2 = 3 := by decide
  have e2 : (2 : ZMod 5) * 1 + ((5 / 2 + 1 : ℕ) : ZMod 5) * 2 ^ 2 = 4 := by decide
  constructor
  · simp only [matrixDilog, e1, sub_self, omega_zero]
    simp [mul_comm]
  · simp only [matrixDilog, e2, sub_self, omega_zero]
    simp [show (2 : ZMod 5) + 1 = 3 by decide, mul_comm]

/-- In `R̄` the exponents are opposite: `ζ ^ 2` at `α = 1`, `δ = 0` and `ζ` at `α = 2`, `δ = 1`. -/
theorem matrixDilogInv_five_unequal (x y z : ℂ) :
    matrixDilogInv 5 x y z 1 1 1 0 = (∑ k ∈ range 5, (x / z) ^ k) / 5 / dilogH 5 (z / x) *
        (ZMod.stdAddChar : AddChar (ZMod 5) ℂ) 2 ∧
      matrixDilogInv 5 x y z 2 3 2 1 = (∑ k ∈ range 5, (x / z) ^ k) / 5 / dilogH 5 (z / x) *
        (ZMod.stdAddChar : AddChar (ZMod 5) ℂ) 1 := by
  have e1 : -((1 : ZMod 5) * 0) - ((5 / 2 + 1 : ℕ) : ZMod 5) * 1 ^ 2 = 2 := by decide
  have e2 : -((2 : ZMod 5) * 1) - ((5 / 2 + 1 : ℕ) : ZMod 5) * 2 ^ 2 = 1 := by decide
  constructor
  · simp only [matrixDilogInv, e1, sub_self, omega_zero]
    simp
  · simp only [matrixDilogInv, e2, sub_self, omega_zero]
    simp [show (2 : ZMod 5) + 1 = 3 by decide]

/-- An entry off the support vanishes. -/
theorem matrixDilog_eq_zero {x y z : ℂ} {α β γ δ : ZMod N} (h : γ + δ ≠ β) :
    matrixDilog N x y z α β γ δ = 0 :=
  if_neg h

/-- The entry with all indices `0` is `h (z / x)`. -/
theorem matrixDilog_zero (x y z : ℂ) : matrixDilog N x y z 0 0 0 0 = dilogH N (z / x) := by
  simp [matrixDilog, omega_zero]

/-- For `N = 3` the entry with `α = δ = 1`, `β = 2`, `γ = 1` is `ζ ^ (1 + 2) h (z / x) = h (z / x)`. -/
theorem matrixDilog_three (x y z : ℂ) : matrixDilog 3 x y z 1 2 1 1 = dilogH 3 (z / x) := by
  have : (1 : ZMod 3) * 1 + ((3 / 2 + 1 : ℕ) : ZMod 3) * 1 ^ 2 = 0 := by decide
  simp only [matrixDilog, this, sub_self, omega_zero]
  simp [show (1 : ZMod 3) + 1 = 2 by decide]

/-- For `N = 3` the entry with `α = 0`, `β = γ = 1` is `h (z / x) (y / z) / (1 - (x / z) ζ)`. -/
theorem matrixDilog_three' (x y z : ℂ) : matrixDilog 3 x y z 0 1 1 0 =
    dilogH 3 (z / x) * ((y / z) / (1 - x / z * (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) 1)) := by
  simp [matrixDilog, omega, show (1 : ZMod 3).val = 1 from rfl]

open TuraevViro in
/-- The charge of the edge `{a, b}` that is `c₀` on `{0, 1}, {2, 3}`, `c₁` on `{1, 2}, {0, 3}` and
`1 - c₀ - c₁` on the other two. -/
def pairCharge (c₀ c₁ : ℤ) (s : TetEdge) : ℤ :=
  if s.1 = {0, 1} ∨ s.1 = {2, 3} then c₀
  else if s.1 = {1, 2} ∨ s.1 = {0, 3} then c₁ else 1 - c₀ - c₁

open TuraevViro in
theorem pairCharge_opposite (c₀ c₁ : ℤ) (s s' : TetEdge) (h : Disjoint s.1 s'.1) :
    pairCharge c₀ c₁ s = pairCharge c₀ c₁ s' := by
  have key : ∀ s s' : TetEdge, Disjoint s.1 s'.1 →
      ((s.1 = {0, 1} ∨ s.1 = {2, 3}) ↔ (s'.1 = {0, 1} ∨ s'.1 = {2, 3})) ∧
      ((s.1 = {1, 2} ∨ s.1 = {0, 3}) ↔ (s'.1 = {1, 2} ∨ s'.1 = {0, 3})) := by decide
  simp only [pairCharge, (key s s' h).1, (key s s' h).2]

/-- Every `w` other than `0, 1` is the first modulus of a charged tetrahedron of index `1` with
charges `1, 0, 0`, and the principal `N`-th root is a common determination for the numerators
`w - 1, -w, 1`. -/
theorem exists_chargedTetrahedron {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) :
    ∃ D : ChargedTetrahedron, D.modulus 0 = w ∧ D.index = 1 ∧ D.edgeCharge = ![1, 0, 0] ∧
      ∃ q : D.Roots N, ∀ j, q.root j = (![w - 1, -w, 1] j) ^ (N : ℂ)⁻¹ := by
  have h2 : 1 - w ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  refine ⟨{ orientation := 1, rank := 1, modulus := ![w, 1 / (1 - w), (w - 1) / w],
            modulus_ne_zero := fun j => ?_, modulus_succ := fun j => ?_,
            charge := pairCharge 1 0, charge_opposite := pairCharge_opposite 1 0,
            charge_sum := by decide },
    rfl, by simp [ChargedTetrahedron.index], ?_, ?_⟩
  · fin_cases j <;> simp [h0, h1, h2, sub_eq_zero]
  · fin_cases j <;> simp
    · rw [show 1 - (1 - w)⁻¹ = -w / (1 - w) by field_simp; ring, inv_div]
      field_simp
      ring
    · field_simp
      ring
  · funext i
    fin_cases i <;> rfl
  · refine ⟨⟨![w - 1, -w, 1], ?_, fun j => ?_, (· ^ (N : ℂ)⁻¹),
      fun p => Complex.cpow_nat_inv_pow p (NeZero.ne N)⟩, fun j => rfl⟩
    · simp
      ring
    · fin_cases j <;> simp
      · field_simp
        ring
      all_goals (first | rfl | ring)

/-- For the branching `v₀, v₁, v₂, v₃ = 1, 2, 0, 3`, a three-cycle, charges `5, 7, -11` on the
pairs at `{0, 1}, {1, 2}, {0, 2}` give the edge charges `7, -11, 5`. -/
theorem exists_edgeCharge_threeCycle :
    ∃ D : ChargedTetrahedron, D.rank 1 = 0 ∧ D.rank 2 = 1 ∧ D.rank 0 = 2 ∧
      D.charge ⟨{0, 1}, by decide⟩ = 5 ∧ D.charge ⟨{1, 2}, by decide⟩ = 7 ∧
      D.edgeCharge = ![7, -11, 5] := by
  refine ⟨{ orientation := 1, rank := (Equiv.swap 0 1).trans (Equiv.swap 1 2),
            modulus := ![2, -1, 1 / 2],
            modulus_ne_zero := fun j => by fin_cases j <;> simp,
            modulus_succ := fun j => by fin_cases j <;> simp <;> norm_num,
            charge := pairCharge 5 7, charge_opposite := pairCharge_opposite 5 7,
            charge_sum := by decide },
    by decide, by decide, by decide, rfl, rfl, ?_⟩
  funext i
  fin_cases i <;> decide

/-- No modulus is `1`, the next would be `0`. -/
theorem modulus_ne_one (D : ChargedTetrahedron) (j : Fin 3) : D.modulus j ≠ 1 := fun h =>
  D.modulus_ne_zero (j + 1) (by rw [D.modulus_succ, h, sub_self, div_zero])

/-- A modulus `0`, three moduli `2`, charges all `0`, charges unequal on opposite edges, and roots
whose powers give another triple are not allowed. -/
theorem not_exists_chargedTetrahedron :
    (¬ ∃ D : ChargedTetrahedron, D.modulus 0 = 0) ∧
      (¬ ∃ D : ChargedTetrahedron, D.modulus = ![2, 2, 2]) ∧
      (¬ ∃ D : ChargedTetrahedron, ∀ s, D.charge s = 0) ∧
      ¬ ∃ D : ChargedTetrahedron,
        D.charge ⟨{0, 1}, by decide⟩ = 1 ∧ D.charge ⟨{2, 3}, by decide⟩ = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨D, h⟩
  · exact D.modulus_ne_zero 0 h
  · have := D.modulus_succ 0
    simp [h] at this
    norm_num at this
  · have := D.charge_sum
    simp [h] at this
  · have := D.charge_opposite ⟨{0, 1}, by decide⟩ ⟨{2, 3}, by decide⟩ (by decide)
    rw [h.1, h.2] at this
    exact one_ne_zero this

omit [NeZero N] in
/-- The roots give the moduli: numerators with `p₁ = 1`, `p₂ = -2` have `w₀ = 1 / 2`. -/
theorem roots_modulus (D : ChargedTetrahedron) (q : D.Roots N) (h1 : q.root 1 ^ N = 1)
    (h2 : q.root 2 ^ N = -2) : D.modulus 0 = 1 / 2 := by
  have := q.modulus_eq 0
  rw [ChargedTetrahedron.Roots.root, q.determination_pow] at h1 h2
  simpa [h1, h2] using this

/-- The modulus after `2` is `-1`. -/
theorem modulus_after_two (D : ChargedTetrahedron) (h : D.modulus 0 = 2) : D.modulus 1 = -1 := by
  have := D.modulus_succ 0
  norm_num [h] at this
  exact this

/-- The index is `1` exactly when the order `v₀, v₁, v₂, v₃` has the orientation of the
tetrahedron; exchanging two places of the branching changes it. -/
theorem index_swap (D D' : ChargedTetrahedron) (ho : D'.orientation = D.orientation)
    (hr : D'.rank = D.rank.trans (Equiv.swap 0 1)) : D'.index = -D.index := by
  simp [ChargedTetrahedron.index, ho, hr, Equiv.Perm.sign_trans]

/-- Exchanging any two places of the branching changes the index. -/
theorem index_transposition (D D' : ChargedTetrahedron) (i j : Fin 4) (hij : i ≠ j)
    (ho : D'.orientation = D.orientation) (hr : D'.rank = D.rank.trans (Equiv.swap i j)) :
    D'.index = -D.index := by
  simp [ChargedTetrahedron.index, ho, hr, Equiv.Perm.sign_trans, Equiv.Perm.sign_swap hij]

omit [NeZero N] in
/-- The turn `1` changes no root, so that without a flattening the symmetrised dilogarithm is taken
at common determinations. -/
theorem turn_one (D : ChargedTetrahedron) (q : D.Roots N) : q.turn 1 = q.root :=
  funext fun j => by simp [ChargedTetrahedron.Roots.turn]

/-- Without charge the symmetrised dilogarithm of index `1` is `R (p₁', p₀', -p₂')`. -/
theorem symDilog_zero_pos (D : ChargedTetrahedron) (q : D.Roots N) (u : Fin 3 → rootsOfUnity N ℂ)
    (hp : D.index = 1) (h0 : D.edgeCharge 0 = 0) (h1 : D.edgeCharge 1 = 0) (α β γ δ : ZMod N) :
    symDilog N D q α β γ δ u =
      matrixDilog N (q.turn u 1) (q.turn u 0) (-(q.turn u 2)) α β γ δ := by
  simp [symDilog, hp, h0, h1]

/-- Without charge the symmetrised dilogarithm of index `-1` is `R̄`. -/
theorem symDilog_zero_neg (D : ChargedTetrahedron) (q : D.Roots N) (u : Fin 3 → rootsOfUnity N ℂ)
    (hp : D.index ≠ 1) (h0 : D.edgeCharge 0 = 0) (h1 : D.edgeCharge 1 = 0) (α β γ δ : ZMod N) :
    symDilog N D q α β γ δ u =
      matrixDilogInv N (q.turn u 1) (q.turn u 0) (-(q.turn u 2)) α β γ δ := by
  simp [symDilog, hp, h0, h1]

/-- For `N = 3` and `c₀ = 1` the indices `β, γ` are moved down by `2` and the factor is `-q₂/q₀`. -/
theorem symDilog_three (D : ChargedTetrahedron) (q : D.Roots 3) (hp : D.index = 1)
    (h0 : D.edgeCharge 0 = 1) (h1 : D.edgeCharge 1 = 0) : symDilog 3 D q 0 2 2 0 =
    -(q.root 2) / q.root 0 * matrixDilog 3 (q.root 1) (q.root 0) (-(q.root 2)) 0 0 0 0 := by
  simp [symDilog, turn_one, hp, h0, h1, show (3 : ℕ) / 2 = 1 from rfl]

/-- For `N = 3` and `c₁ = 1` the factor is `(-q₁/q₂)⁻¹ ζ ^ (2 (γ - α))`. -/
theorem symDilog_three' (D : ChargedTetrahedron) (q : D.Roots 3) (hp : D.index = 1)
    (h0 : D.edgeCharge 0 = 0) (h1 : D.edgeCharge 1 = 1) : symDilog 3 D q 0 1 1 0 =
    (-(q.root 1) / q.root 2)⁻¹ * (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) 2 *
      matrixDilog 3 (q.root 1) (q.root 0) (-(q.root 2)) 0 1 1 0 := by
  simp [symDilog, turn_one, hp, h0, h1, show (3 : ℕ) / 2 = 1 from rfl]

/-- For `N = 5` the scalar has the exponent `2` and the indices move down by `3`. -/
theorem symDilog_five (D : ChargedTetrahedron) (q : D.Roots 5) (hp : D.index = 1)
    (h0 : D.edgeCharge 0 = 1) (h1 : D.edgeCharge 1 = 0) : symDilog 5 D q 0 3 3 0 =
    (-(q.root 2) / q.root 0) ^ 2 * matrixDilog 5 (q.root 1) (q.root 0) (-(q.root 2)) 0 0 0 0 := by
  simp [symDilog, turn_one, hp, h0, h1, show (5 : ℕ) / 2 = 2 from rfl]

/-- The value is the same when one factor other than `0` multiplies the three roots. -/
theorem symDilog_eq_of_smul (D : ChargedTetrahedron) (q q' : D.Roots N)
    (u u' : Fin 3 → rootsOfUnity N ℂ) {l : ℂ} (hl : l ≠ 0)
    (hq : ∀ i, q'.turn u' i = l * q.turn u i) (α β γ δ : ZMod N) :
    symDilog N D q' α β γ δ u' = symDilog N D q α β γ δ u := by
  have hr : ∀ a b : ℂ, l * a / (l * b) = a / b := fun a b => mul_div_mul_left a b hl
  have hω : ∀ a b c : ℂ, ∀ n : ZMod N, omega N (l * a) (l * b) (l * c) n = omega N a b c n :=
    fun a b c n => by simp only [omega, hr]
  have hneg : ∀ a : ℂ, -(l * a) = l * -a := fun a => (mul_neg l a).symm
  simp only [symDilog, matrixDilog, matrixDilogInv, hq, hneg, hr, hω, mul_div_assoc l]

/-- Symmetrised dilogarithms of opposite sign and charge are inverse, so that two tetrahedra
glued along all their faces contract to the trace of an identity. -/
theorem symDilog_mul_symDilog_neg (D D' : ChargedTetrahedron) (r₁ : D.Roots N) (r₂ : D'.Roots N)
    (u₁ u₂ : Fin 3 → rootsOfUnity N ℂ) (hodd : Odd N) (hp : D.index = 1) (hp' : D'.index ≠ 1)
    (hroot : r₂.turn u₂ = r₁.turn u₁) (hc₀ : D'.edgeCharge 0 = -D.edgeCharge 0)
    (hc₁ : D'.edgeCharge 1 = -D.edgeCharge 1) (α β α' β' : ZMod N) :
    ∑ γ, ∑ δ, symDilog N D r₁ α β γ δ u₁ * symDilog N D' r₂ α' β' γ δ u₂ =
      if α = α' ∧ β = β' then 1 else 0 := by
  obtain ⟨q, hqe⟩ : ∃ q, r₁.turn u₁ = q := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀e⟩ : ∃ c, D.edgeCharge 0 = c := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁e⟩ : ∃ c, D.edgeCharge 1 = c := ⟨_, rfl⟩
  have hq : q 0 ^ N + q 1 ^ N + q 2 ^ N = 0 := by
    simp only [← hqe, r₁.turn_pow, r₁.numerator_sum]
  have hne : ∀ i, q i ≠ 0 := hqe ▸ r₁.turn_ne_zero u₁
  have h0 := hne 0
  have h1 := hne 1
  have h2 := hne 2
  set s : ZMod N := ((N / 2 + 1 : ℕ) : ZMod N) * (c₀ : ZMod N) with hs
  set r : ZMod N := ((N / 2 + 1 : ℕ) : ZMod N) * (c₁ : ZMod N) with hr
  have hc : q 1 ^ N + q 0 ^ N = (-(q 2)) ^ N := by
    rw [hodd.neg_pow]; linear_combination hq
  have hf : ((-(q 1) / q 2) ^ (-c₁) * (-(q 2) / q 0) ^ c₀) ^ (N / 2) *
      ((-(q 1) / q 2) ^ (-(-c₁)) * (-(q 2) / q 0) ^ (-c₀)) ^ (N / 2) = 1 := by
    rw [← mul_pow, neg_neg, zpow_neg, zpow_neg]
    have e1 : (-(q 1) / q 2) ^ c₁ ≠ 0 := zpow_ne_zero _ (div_ne_zero (neg_ne_zero.2 h1) h2)
    have e2 : (-(q 2) / q 0) ^ c₀ ≠ 0 := zpow_ne_zero _ (div_ne_zero (neg_ne_zero.2 h2) h0)
    rw [mul_mul_mul_comm, inv_mul_cancel₀ e1, mul_inv_cancel₀ e2, mul_one, one_pow]
  have key : ∀ γ δ, symDilog N D r₁ α β γ δ u₁ * symDilog N D' r₂ α' β' γ δ u₂ =
      (chi N) (r * (α' - α)) * (matrixDilog N (q 1) (q 0) (-(q 2)) α (β - s) (γ - s) δ *
        matrixDilogInv N (q 1) (q 0) (-(q 2)) α' (β' - s) (γ - s) δ) := by
    intro γ δ
    simp only [symDilog, hp, hp', hroot, hqe, hc₀, hc₁, hc₀e, hc₁e, if_true,
      if_false, Int.cast_neg, mul_neg, ← hs, ← hr, ← sub_eq_add_neg]
    rw [show r * (α' - α) = r * (γ - α) + -(r) * (γ - α') by ring, AddChar.map_add_eq_mul]
    linear_combination ((chi N) (r * (γ - α)) * (chi N) (-r * (γ - α')) *
      matrixDilog N (q 1) (q 0) (-(q 2)) α (β - s) (γ - s) δ *
      matrixDilogInv N (q 1) (q 0) (-(q 2)) α' (β' - s) (γ - s) δ) * hf
  simp only [key, ← mul_sum]
  rw [Fintype.sum_equiv (Equiv.subRight s) (fun γ => ∑ δ,
    matrixDilog N (q 1) (q 0) (-(q 2)) α (β - s) (γ - s) δ *
      matrixDilogInv N (q 1) (q 0) (-(q 2)) α' (β' - s) (γ - s) δ) (fun γ => ∑ δ,
    matrixDilog N (q 1) (q 0) (-(q 2)) α (β - s) γ δ *
      matrixDilogInv N (q 1) (q 0) (-(q 2)) α' (β' - s) γ δ) fun _ => rfl,
    matrixDilog_mul_matrixDilogInv N hc h1 h0 (neg_ne_zero.2 h2)]
  by_cases h : α = α' ∧ β = β'
  · rw [if_pos h, if_pos ⟨h.1, by rw [h.2]⟩, h.1]; simp
  · rw [if_neg h, if_neg fun hh => h ⟨hh.1, sub_left_injective hh.2⟩, mul_zero]

/-! ### Charged tetrahedra -/

/-- Reversing the orientation alone negates the index. -/
theorem index_orientation (D D' : ChargedTetrahedron) (ho : D'.orientation = -D.orientation)
    (hr : D'.rank = D.rank) : D'.index = -D.index := by
  simp [ChargedTetrahedron.index, ho, hr]

/-- With the branching `0, 1, 2, 3` the negative orientation has index `-1`. -/
theorem exists_index_identity_neg :
    ∃ D : ChargedTetrahedron, D.orientation = -1 ∧ D.rank = 1 ∧ D.index = -1 :=
  ⟨{ orientation := -1, rank := 1, modulus := ![2, -1, 1 / 2],
     modulus_ne_zero := fun j => by fin_cases j <;> simp,
     modulus_succ := fun j => by fin_cases j <;> simp <;> norm_num,
     charge := pairCharge 1 0, charge_opposite := pairCharge_opposite 1 0,
     charge_sum := by decide }, rfl, rfl, by simp [ChargedTetrahedron.index]⟩

omit [NeZero N] in
/-- Every charged tetrahedron with roots has a partner of the other index with the same roots and
the first two charges negated. -/
theorem exists_opposite (D : ChargedTetrahedron) (q : D.Roots N) :
    ∃ (D' : ChargedTetrahedron) (q' : D'.Roots N), D'.index = -D.index ∧
      D'.edgeCharge 0 = -D.edgeCharge 0 ∧ D'.edgeCharge 1 = -D.edgeCharge 1 ∧
        q'.root = q.root := by
  let im : TuraevViro.TetEdge → TuraevViro.TetEdge := fun s =>
    ⟨s.1.image D.rank, by rw [card_image_of_injective _ D.rank.injective, s.2]⟩
  have him : ∀ (i j : Fin 4) (h : ({D.rank.symm i, D.rank.symm j} : Finset (Fin 4)).card = 2),
      (im ⟨{D.rank.symm i, D.rank.symm j}, h⟩).1 = {i, j} := fun i j h => by
    simp [im, image_insert]
  let ch : TuraevViro.TetEdge → ℤ := fun s =>
    pairCharge (-D.edgeCharge 0) (-D.edgeCharge 1) (im s)
  have hv : ∀ (i j : Fin 4) (hij : ({i, j} : Finset (Fin 4)).card = 2)
      (h : ({D.rank.symm i, D.rank.symm j} : Finset (Fin 4)).card = 2),
      ch ⟨{D.rank.symm i, D.rank.symm j}, h⟩ =
        pairCharge (-D.edgeCharge 0) (-D.edgeCharge 1) ⟨{i, j}, hij⟩ := fun i j hij h =>
    congrArg (pairCharge (-D.edgeCharge 0) (-D.edgeCharge 1))
      (show im _ = (⟨{i, j}, hij⟩ : TuraevViro.TetEdge) from Subtype.ext (him i j h))
  refine ⟨{ orientation := -D.orientation, rank := D.rank, modulus := D.modulus,
            modulus_ne_zero := D.modulus_ne_zero, modulus_succ := D.modulus_succ,
            charge := ch, charge_opposite := fun s s' h =>
              pairCharge_opposite _ _ _ _ ((disjoint_image D.rank.injective).2 h),
            charge_sum := ?_ },
    ⟨q.numerator, q.numerator_sum, q.modulus_eq, q.determination, q.determination_pow⟩,
    by simp [ChargedTetrahedron.index], ?_, ?_, rfl⟩
  · rw [hv 0 1 (by decide), hv 1 2 (by decide), hv 0 2 (by decide)]
    simp +decide [pairCharge]
    ring
  · exact (hv 0 1 (by decide) _).trans (by simp [pairCharge])
  · exact (hv 1 2 (by decide) _).trans (by simp +decide [pairCharge])

/-! ### Common determinations -/

omit [NeZero N] in
/-- Common determinations give equal numerators equal roots. -/
theorem root_eq_of_pow_eq (D : ChargedTetrahedron) (q : D.Roots N) {i j : Fin 3}
    (h : q.root i ^ N = q.root j ^ N) : q.root i = q.root j := by
  rw [ChargedTetrahedron.Roots.root, ChargedTetrahedron.Roots.root, q.determination_pow,
    q.determination_pow] at h
  exact congrArg q.determination h

/-- The cube roots `1` and `exp (2πi / 3)` of two numerators `1` are no common determinations. -/
theorem not_exists_root_eq : ¬ ∃ (D : ChargedTetrahedron) (q : D.Roots 3),
    q.root 0 = 1 ∧ q.root 1 = (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) 1 := by
  rintro ⟨D, q, h0, h1⟩
  have h := root_eq_of_pow_eq 3 D q (i := 0) (j := 1) (by rw [h0, h1, one_pow, chi_pow_card])
  exact (chi_isPrimitiveRoot 3).ne_one (by norm_num) (by rw [← h1, ← h, h0])

omit [NeZero N] in
/-- Numerators are always those of an ideal tetrahedron with vertices `0, u₁, u₂, u₃`. -/
theorem exists_numerator_eq (D : ChargedTetrahedron) (q : D.Roots N) :
    ∃ u₁ u₂ u₃ : ℂ, q.numerator = ![u₁ * (u₃ - u₂), (u₂ - u₁) * u₃, -(u₂ * (u₃ - u₁))] := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
    ((q.numerator 0 - 1) ^ 2 + 4 * (q.numerator 0 + q.numerator 1)) two_pos
  refine ⟨1, (1 - q.numerator 0 + s) / 2, (1 + q.numerator 0 + s) / 2, funext fun j => ?_⟩
  fin_cases j <;> simp
  · ring
  · linear_combination -(1 / 4) * hs
  · linear_combination q.numerator_sum + 1 / 4 * hs

/-- Three numbers other than `0` with sum zero are numerators of the moduli of some tetrahedron. -/
theorem exists_modulus_eq {p : Fin 3 → ℂ} (hp : ∀ j, p j ≠ 0) (hsum : p 0 + p 1 + p 2 = 0) :
    ∃ D : ChargedTetrahedron, ∀ j, D.modulus j = -p (j + 1) / p (j + 2) := by
  have hj : ∀ j : Fin 3, p j + p (j + 1) + p (j + 2) = 0 := fun j => by
    fin_cases j <;> simp <;> linear_combination hsum
  refine ⟨{ orientation := 1, rank := 1, modulus := fun j => -p (j + 1) / p (j + 2),
            modulus_ne_zero := fun j => div_ne_zero (neg_ne_zero.2 (hp _)) (hp _),
            modulus_succ := fun j => ?_,
            charge := pairCharge 1 0, charge_opposite := pairCharge_opposite 1 0,
            charge_sum := by decide }, fun _ => rfl⟩
  have e : 1 - -p (j + 1) / p (j + 2) = -p j / p (j + 2) := by
    field_simp [hp]
    linear_combination hj j
  have h3 : ∀ i : Fin 3, i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i := by decide
  rw [e, one_div_div, (h3 j).1, (h3 j).2, neg_div, div_neg]

/-- The roots of numerators of some tetrahedron for common determinations are three numbers other
than `0`, with powers of sum zero, of which no two are different with one power. -/
theorem exists_root_eq_iff (r : Fin 3 → ℂ) :
    (∃ (D : ChargedTetrahedron) (q : D.Roots N), q.root = r) ↔
      (∀ j, r j ≠ 0) ∧ r 0 ^ N + r 1 ^ N + r 2 ^ N = 0 ∧ ∀ i j, r i ^ N = r j ^ N → r i = r j := by
  constructor
  · rintro ⟨D, q, rfl⟩
    refine ⟨fun j => ?_, ?_, fun i j h => root_eq_of_pow_eq N D q h⟩
    · rw [← turn_one]; exact q.turn_ne_zero 1 j
    · simp only [← turn_one, q.turn_pow, q.numerator_sum]
  · rintro ⟨hr, hsum, hc⟩
    obtain ⟨D, hD⟩ := exists_modulus_eq (fun j => pow_ne_zero N (hr j)) hsum
    refine ⟨D, ⟨fun j => r j ^ N, hsum, hD,
      Function.extend (fun j => r j ^ N) r (· ^ (N : ℂ)⁻¹), fun p => ?_⟩, funext fun j => ?_⟩
    · by_cases h : ∃ j, r j ^ N = p
      · rw [Function.extend_def, dif_pos h, h.choose_spec]
      · rw [Function.extend_apply' _ _ _ h, Complex.cpow_nat_inv_pow _ (NeZero.ne N)]
    · have h : ∃ i, r i ^ N = r j ^ N := ⟨j, rfl⟩
      exact (dif_pos h).trans (hc _ _ h.choose_spec)

/-- With a turn all three numbers other than `0` with powers of sum zero occur. -/
theorem exists_turn_eq {r : Fin 3 → ℂ} (hr : ∀ j, r j ≠ 0)
    (hsum : r 0 ^ N + r 1 ^ N + r 2 ^ N = 0) :
    ∃ (D : ChargedTetrahedron) (q : D.Roots N) (u : Fin 3 → rootsOfUnity N ℂ), q.turn u = r := by
  obtain ⟨D, hD⟩ := exists_modulus_eq (fun j => pow_ne_zero N (hr j)) hsum
  let q : D.Roots N := ⟨fun j => r j ^ N, hsum, hD, (· ^ (N : ℂ)⁻¹),
    fun p => Complex.cpow_nat_inv_pow p (NeZero.ne N)⟩
  have hq : ∀ j, q.root j ≠ 0 := fun j => turn_one N D q ▸ q.turn_ne_zero 1 j
  exact ⟨D, q, fun j => rootsOfUnity.mkOfPowEq (r j / q.root j) <| by
    rw [div_pow, ChargedTetrahedron.Roots.root, q.determination_pow,
      div_self (pow_ne_zero N (hr j))], funext fun j => div_mul_cancel₀ _ (hq j)⟩

/-- Where the three numerators are distinct, turned roots are those of another common determination,
so a turn gives new entries only where two numerators are equal. -/
theorem exists_symDilog_eq_turn (D : ChargedTetrahedron) (q : D.Roots N)
    (u : Fin 3 → rootsOfUnity N ℂ) (hq : Function.Injective q.numerator) :
    ∃ q' : D.Roots N, q'.numerator = q.numerator ∧
      ∀ α β γ δ : ZMod N, symDilog N D q' α β γ δ = symDilog N D q α β γ δ u := by
  let q' : D.Roots N := ⟨q.numerator, q.numerator_sum, q.modulus_eq,
    Function.extend q.numerator (q.turn u) q.determination, fun p => by
      by_cases h : ∃ j, q.numerator j = p
      · obtain ⟨j, rfl⟩ := h
        rw [hq.extend_apply, q.turn_pow]
      · rw [Function.extend_apply' _ _ _ h, q.determination_pow]⟩
  have h : q'.turn 1 = q.turn u :=
    (turn_one N D q').trans (funext fun j => hq.extend_apply _ _ j)
  exact ⟨q', rfl, fun α β γ δ => by simp only [symDilog, h]⟩

/-- For `N = 3`, index `1` and `c₀ = c₁ = 1` the entry with `α = 1`, `γ = 0` has the scalar
`(-q₁/q₂)⁻¹ (-q₂/q₀)`, the phase `ζ` and the value `h (-q₂/q₁)` of `R`. -/
theorem symDilog_charges_pos (D : ChargedTetrahedron) (q : D.Roots 3) (hp : D.index = 1)
    (h0 : D.edgeCharge 0 = 1) (h1 : D.edgeCharge 1 = 1) : symDilog 3 D q 1 1 0 1 =
    (-(q.root 1) / q.root 2)⁻¹ * (-(q.root 2) / q.root 0) *
      (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) 1 * dilogH 3 (-(q.root 2) / q.root 1) := by
  have e1 : ((3 / 2 + 1 : ℕ) : ZMod 3) * ((1 : ℤ) : ZMod 3) * (0 - 1) = 1 := by decide
  have e2 : (1 : ZMod 3) - ((3 / 2 + 1 : ℕ) : ZMod 3) * ((1 : ℤ) : ZMod 3) = 2 := by decide
  have e3 : (0 : ZMod 3) - ((3 / 2 + 1 : ℕ) : ZMod 3) * ((1 : ℤ) : ZMod 3) = 1 := by decide
  simp only [symDilog, turn_one, h0, h1, hp, if_true, e1, e2, e3, matrixDilog_three]
  simp

/-- For `N = 3`, index `-1` and `c₀ = c₁ = 1` the entry with `α = 1`, `γ = 2` has the same
scalar, the phase `ζ²` and the value `[x/z] / h (z/x)` of `R̄` at `x = q₁`, `z = -q₂`. -/
theorem symDilog_charges_neg (D : ChargedTetrahedron) (q : D.Roots 3) (hp : D.index ≠ 1)
    (h0 : D.edgeCharge 0 = 1) (h1 : D.edgeCharge 1 = 1) : symDilog 3 D q 1 0 2 1 =
    (-(q.root 1) / q.root 2)⁻¹ * (-(q.root 2) / q.root 0) *
      (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) 2 *
      ((1 + q.root 1 / -(q.root 2) + (q.root 1 / -(q.root 2)) ^ 2) / 3 /
        dilogH 3 (-(q.root 2) / q.root 1)) := by
  have e1 : ((3 / 2 + 1 : ℕ) : ZMod 3) * ((1 : ℤ) : ZMod 3) * (2 - 1) = 2 := by decide
  have e2 : (0 : ZMod 3) + ((3 / 2 + 1 : ℕ) : ZMod 3) * ((1 : ℤ) : ZMod 3) = 2 := by decide
  have e3 : (2 : ZMod 3) + ((3 / 2 + 1 : ℕ) : ZMod 3) * ((1 : ℤ) : ZMod 3) = 1 := by decide
  simp only [symDilog, turn_one, h0, h1, if_neg hp, e1, e2, e3, matrixDilogInv_three']
  simp

/-- For `N = 5` and `c₀ = 0`, `c₁ = 1` the entry with `α = 0`, `γ = 1`, `δ = 2` has the scalar
`(-q₁/q₂)⁻²`, the phase `ζ ^ 3` and the value of `R` at `γ - α = 1`. -/
theorem symDilog_five_charge (D : ChargedTetrahedron) (q : D.Roots 5) (hp : D.index = 1)
    (h0 : D.edgeCharge 0 = 0) (h1 : D.edgeCharge 1 = 1) : symDilog 5 D q 0 3 1 2 =
    ((-(q.root 1) / q.root 2) ^ 2)⁻¹ * (ZMod.stdAddChar : AddChar (ZMod 5) ℂ) 3 *
      (dilogH 5 (-(q.root 2) / q.root 1) * (q.root 0 / -(q.root 2) /
        (1 - q.root 1 / -(q.root 2) * (ZMod.stdAddChar : AddChar (ZMod 5) ℂ) 1))) := by
  have e1 : ((5 / 2 + 1 : ℕ) : ZMod 5) * ((1 : ℤ) : ZMod 5) * (1 - 0) = 3 := by decide
  have e2 : (3 : ZMod 5) - ((5 / 2 + 1 : ℕ) : ZMod 5) * ((0 : ℤ) : ZMod 5) = 3 := by decide
  have e3 : (1 : ZMod 5) - ((5 / 2 + 1 : ℕ) : ZMod 5) * ((0 : ℤ) : ZMod 5) = 1 := by decide
  simp only [symDilog, turn_one, h0, h1, hp, if_true, e1, e2, e3]
  simp [matrixDilog, omega, show (1 : ZMod 5) + 2 = 3 by decide, show (5 : ℕ) / 2 = 2 from rfl,
    show (1 : ZMod 5).val = 1 from rfl]
  exact Or.inl (Or.inl (by rw [← inv_pow, inv_div]))

/-- Only a common factor of the roots is harmless: turning one root can change an entry. -/
theorem exists_symDilog_ne : ∃ (D : ChargedTetrahedron) (q : D.Roots 3)
    (u : Fin 3 → rootsOfUnity 3 ℂ), u 1 = 1 ∧ u 2 = 1 ∧
      symDilog 3 D q 0 1 1 0 u ≠ symDilog 3 D q 0 1 1 0 := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 3 = -2 :=
    ⟨(-2) ^ ((3 : ℕ) : ℂ)⁻¹, Complex.cpow_nat_inv_pow _ (by norm_num)⟩
  have hw0 : w ≠ 0 := fun h => by norm_num [h] at hw
  let D : ChargedTetrahedron :=
    { orientation := 1, rank := 1, modulus := ![1 / 2, 2, -1],
      modulus_ne_zero := fun j => (by fin_cases j <;> simp),
      modulus_succ := fun j => (by fin_cases j <;> simp <;> norm_num),
      charge := pairCharge 0 0, charge_opposite := pairCharge_opposite 0 0,
      charge_sum := (by decide) }
  let q : D.Roots 3 :=
    { numerator := ![1, 1, -2]
      numerator_sum := by simp; norm_num
      modulus_eq := fun j => (by fin_cases j <;> simp [D])
      determination := fun p => if p = -2 then w else p ^ ((3 : ℕ) : ℂ)⁻¹
      determination_pow := fun p => by
        split_ifs with h
        · rw [h, hw]
        · exact Complex.cpow_nat_inv_pow _ (by norm_num) }
  have h01 : (1 : ℂ) ≠ -2 := by norm_num
  have h0 : q.root 0 = 1 := (if_neg h01).trans (Complex.one_cpow _)
  have h1 : q.root 1 = 1 := (if_neg h01).trans (Complex.one_cpow _)
  have h2 : q.root 2 = w := if_pos rfl
  set ζ : ℂ := (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) 1
  refine ⟨D, q, ![rootsOfUnity.mkOfPowEq ζ (chi_pow_card 3 1), 1, 1], rfl, rfl, fun h => ?_⟩
  have hp : D.index = 1 := by simp [D, ChargedTetrahedron.index]
  have c0 : D.edgeCharge 0 = 0 := by decide
  have c1 : D.edgeCharge 1 = 0 := by decide
  rw [symDilog_zero_pos 3 D q _ hp c0 c1, symDilog_zero_pos 3 D q _ hp c0 c1, matrixDilog_three',
    matrixDilog_three'] at h
  have hu : (-w / 1) ^ 3 ≠ 1 := by rw [div_one, Odd.neg_pow (by decide), hw]; norm_num
  have hH := dilogH_ne_zero 3 (div_ne_zero (neg_ne_zero.2 hw0) one_ne_zero) hu
  have hden : 1 - 1 / -w * ζ ≠ 0 := one_sub_ne_zero 3 (by
    rw [div_pow, one_pow, Odd.neg_pow (by decide), hw]; norm_num) _
  simp only [ChargedTetrahedron.Roots.turn, h0, h1, h2, Matrix.cons_val,
    rootsOfUnity.val_mkOfPowEq_coe, Pi.one_apply, OneMemClass.coe_one, Units.val_one, one_mul,
    mul_one] at h
  have hne : (1 / -w / (1 - 1 / -w * ζ)) ≠ 0 :=
    div_ne_zero (div_ne_zero one_ne_zero (neg_ne_zero.2 hw0)) hden
  have h' : ζ * (1 / -w / (1 - 1 / -w * ζ)) = 1 / -w / (1 - 1 / -w * ζ) :=
    (show _ = ζ / -w / (1 - 1 / -w * ζ) by ring).trans (mul_left_cancel₀ hH h)
  exact (chi_isPrimitiveRoot 3).ne_one (by norm_num)
    ((mul_eq_right₀ hne).1 h')

/-- Any two determinations of the roots give tensors that differ by a monomial change only: one
`N`-th root of unity, a character of `α + δ` and `γ - α`, and a shift of `α`. -/
theorem symDilog_roots_monomial (hN : Odd N) (D : ChargedTetrahedron) (q q' : D.Roots N)
    (u u' : Fin 3 → rootsOfUnity N ℂ) :
    ∃ η : ℂ, η ^ N = 1 ∧ ∃ m k l : ZMod N, ∀ α β γ δ : ZMod N,
      symDilog N D q' α β γ δ u' =
        η * (chi N) (k * (α + δ) + l * (γ - α)) * symDilog N D q (α - m) β γ δ u := by
  obtain ⟨η, m, n, hη, h⟩ := SpineCalculus.Dilogarithm.exists_symDilog_roots hN D q q' u u'
  refine ⟨η, hη, m, SpineCalculus.Dilogarithm.orient N (D.index = 1) * m,
    SpineCalculus.Dilogarithm.orient N (D.index = 1) * n, fun α β γ δ => ?_⟩
  rw [h, mul_add, ← mul_assoc, ← mul_assoc]

/-- Exchanging `v₀, v₁` of a tetrahedron of index `1` turns the branching of index `-1`, exchanges
the second and third numerators and charges, and changes the tensor by the monomial matrices `T`,
up to a `2 N`-th root of unity. -/
theorem symDilog_swap_zero_one (hN : Odd N) (D : ChargedTetrahedron) (q : D.Roots N)
    (u : Fin 3 → rootsOfUnity N ℂ) (hp : D.index = 1) :
    ∃ (D' : ChargedTetrahedron) (q' : D'.Roots N) (u' : Fin 3 → rootsOfUnity N ℂ),
      D'.orientation = D.orientation ∧ D'.rank = D.rank.trans (Equiv.swap 0 1) ∧
      D'.charge = D.charge ∧ D'.index = -1 ∧
      q'.turn u' = ![q.turn u 0, q.turn u 2, q.turn u 1] ∧
      D'.edgeCharge = ![D.edgeCharge 0, D.edgeCharge 2, D.edgeCharge 1] ∧
      ∃ c : ℂ, c ^ (2 * N) = 1 ∧ ∀ α β γ δ : ZMod N,
        symDilog N D' q' α δ γ β u' =
          c * (chi N) (((N / 2 + 1 : ℕ) : ZMod N) * (γ ^ 2 - α ^ 2)) *
            symDilog N D q (-α) β (-γ) δ u := by
  have hne := q.turn_ne_zero u
  have hq : q.turn u 0 ^ N + q.turn u 1 ^ N + q.turn u 2 ^ N = 0 := by
    simp only [q.turn_pow, q.numerator_sum]
  obtain ⟨E, r, w, hr⟩ := exists_turn_eq N (r := ![q.turn u 0, q.turn u 2, q.turn u 1])
    (fun j => by fin_cases j <;> simp [hne]) (by simp; linear_combination hq)
  let σ : Equiv.Perm (Fin 4) := D.rank.trans (Equiv.swap 0 1)
  have e0 : σ.symm 0 = D.rank.symm 1 := by simp [σ]
  have e1 : σ.symm 1 = D.rank.symm 0 := by simp [σ]
  have e2 : σ.symm 2 = D.rank.symm 2 := by simp [σ, Equiv.swap_apply_of_ne_of_ne]
  let D' : ChargedTetrahedron :=
    { orientation := D.orientation, rank := σ, modulus := E.modulus,
      modulus_ne_zero := E.modulus_ne_zero, modulus_succ := E.modulus_succ,
      charge := D.charge, charge_opposite := D.charge_opposite,
      charge_sum := by
        simp only [e0, e1, e2, Finset.pair_comm (D.rank.symm 1) (D.rank.symm 0)]
        linear_combination D.charge_sum }
  have hi : D'.index = -1 := by
    rw [← hp, ChargedTetrahedron.index, ChargedTetrahedron.index]
    simp [D', σ, Equiv.Perm.sign_trans]
  have hec : D'.edgeCharge = ![D.edgeCharge 0, D.edgeCharge 2, D.edgeCharge 1] := by
    simp [ChargedTetrahedron.edgeCharge, D', e0, e1, e2,
      Finset.pair_comm (D.rank.symm 1) (D.rank.symm 0)]
  have hsum : 1 - D.edgeCharge 0 - D.edgeCharge 1 = D.edgeCharge 2 := by
    simp [ChargedTetrahedron.edgeCharge]
    linear_combination -D.charge_sum
  let q' : D'.Roots N :=
    ⟨r.numerator, r.numerator_sum, r.modulus_eq, r.determination, r.determination_pow⟩
  have hr' : q'.turn w = ![q.turn u 0, q.turn u 2, q.turn u 1] := hr
  refine ⟨D', q', w, rfl, rfl, rfl, hi, hr', hec, ?_⟩
  obtain ⟨c, hc, h⟩ := SpineCalculus.Dilogarithm.dilogEntry_swap01 (P := D.index = 1)
    (P' := D'.index = 1) hp (by simp [hi]) hN hq hne (D.edgeCharge 0) (D.edgeCharge 1)
  refine ⟨c, hc, fun α β γ δ => ?_⟩
  simp only [SpineCalculus.Dilogarithm.symDilog_eq, hec, hr', Matrix.cons_val_zero,
    Matrix.cons_val_one, ← hsum]
  rw [h]
  simp only [mul_assoc (SpineCalculus.Dilogarithm.kerTInv N α _), ← mul_sum,
    SpineCalculus.Dilogarithm.sum_kerTInv, SpineCalculus.Dilogarithm.sum_kerT,
    SpineCalculus.Dilogarithm.half]
  rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
  have hν := SpineCalculus.Dilogarithm.nu_ne_zero (N := N)
  field_simp

/-- The charge of an edge is that of the opposite edge, for the places of the branching. -/
theorem charge_symm_opposite (D : ChargedTetrahedron) {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    D.charge ⟨{D.rank.symm i, D.rank.symm j}, Finset.card_pair (by simpa)⟩ =
      D.charge ⟨{D.rank.symm k, D.rank.symm l}, Finset.card_pair (by simpa)⟩ :=
  D.charge_opposite _ _ (by simp [hik.symm, hil.symm, hjk.symm, hjl.symm])

/-- Exchanging `v₂, v₃` of a tetrahedron of index `1` turns the branching of index `-1`, exchanges
the second and third numerators and charges, and changes the tensor by the Fourier matrices `S` of
the second factors, up to a `2 N`-th root of unity. -/
theorem symDilog_swap_two_three (hN : Odd N) (D : ChargedTetrahedron) (q : D.Roots N)
    (u : Fin 3 → rootsOfUnity N ℂ) (hp : D.index = 1) :
    ∃ (D' : ChargedTetrahedron) (q' : D'.Roots N) (u' : Fin 3 → rootsOfUnity N ℂ),
      D'.orientation = D.orientation ∧ D'.rank = D.rank.trans (Equiv.swap 2 3) ∧
      D'.charge = D.charge ∧ D'.index = -1 ∧
      q'.turn u' = ![q.turn u 0, q.turn u 2, q.turn u 1] ∧
      D'.edgeCharge = ![D.edgeCharge 0, D.edgeCharge 2, D.edgeCharge 1] ∧
      ∃ c : ℂ, c ^ (2 * N) = 1 ∧ ∀ α β γ δ : ZMod N,
        symDilog N D' q' γ β α δ u' =
          c / N * ∑ b, ∑ d, (chi N) (δ * d - β * b) * symDilog N D q α b γ d u := by
  have hne := q.turn_ne_zero u
  have hq : q.turn u 0 ^ N + q.turn u 1 ^ N + q.turn u 2 ^ N = 0 := by
    simp only [q.turn_pow, q.numerator_sum]
  obtain ⟨E, r, w, hr⟩ := exists_turn_eq N (r := ![q.turn u 0, q.turn u 2, q.turn u 1])
    (fun j => by fin_cases j <;> simp [hne]) (by simp; linear_combination hq)
  let σ : Equiv.Perm (Fin 4) := D.rank.trans (Equiv.swap 2 3)
  have e0 : σ.symm 0 = D.rank.symm 0 := by simp [σ, Equiv.swap_apply_of_ne_of_ne]
  have e1 : σ.symm 1 = D.rank.symm 1 := by simp [σ, Equiv.swap_apply_of_ne_of_ne]
  have e2 : σ.symm 2 = D.rank.symm 3 := by simp [σ]
  have h13 := charge_symm_opposite D (i := 1) (j := 3) (k := 0) (l := 2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have h03 := charge_symm_opposite D (i := 0) (j := 3) (k := 1) (l := 2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  let D' : ChargedTetrahedron :=
    { orientation := D.orientation, rank := σ, modulus := E.modulus,
      modulus_ne_zero := E.modulus_ne_zero, modulus_succ := E.modulus_succ,
      charge := D.charge, charge_opposite := D.charge_opposite,
      charge_sum := by
        simp only [e0, e1, e2, h13, h03]
        linear_combination D.charge_sum }
  have hi : D'.index = -1 := by
    rw [← hp, ChargedTetrahedron.index, ChargedTetrahedron.index]
    simp [D', σ, Equiv.Perm.sign_trans]
  have hec : D'.edgeCharge = ![D.edgeCharge 0, D.edgeCharge 2, D.edgeCharge 1] := by
    simp [ChargedTetrahedron.edgeCharge, D', e0, e1, e2, h13, h03]
  have hsum : 1 - D.edgeCharge 0 - D.edgeCharge 1 = D.edgeCharge 2 := by
    simp [ChargedTetrahedron.edgeCharge]
    linear_combination -D.charge_sum
  let q' : D'.Roots N :=
    ⟨r.numerator, r.numerator_sum, r.modulus_eq, r.determination, r.determination_pow⟩
  have hr' : q'.turn w = ![q.turn u 0, q.turn u 2, q.turn u 1] := hr
  refine ⟨D', q', w, rfl, rfl, rfl, hi, hr', hec, ?_⟩
  obtain ⟨c, hc, h⟩ := SpineCalculus.Dilogarithm.dilogEntry_swap23 (P := D.index = 1)
    (P' := D'.index = 1) hp (by simp [hi]) hN hq hne (D.edgeCharge 0) (D.edgeCharge 1)
  refine ⟨c, ?_, fun α β γ δ => ?_⟩
  · rw [mul_comm 2 N, pow_mul, hc]
    rcases Int.even_or_odd (D.edgeCharge 0) with h | h <;> simp [h.neg_one_zpow, ← pow_mul]
  simp only [SpineCalculus.Dilogarithm.symDilog_eq, hec, hr', Matrix.cons_val_zero,
    Matrix.cons_val_one, ← hsum]
  rw [h, div_mul_eq_mul_div, mul_div_assoc]
  congr 1
  rw [Finset.sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.sum_div]
  refine sum_congr rfl fun d _ => ?_
  rw [SpineCalculus.Dilogarithm.kerSInv, SpineCalculus.Dilogarithm.kerS, Matrix.of_apply,
    Matrix.of_apply, div_mul_div_comm, SpineCalculus.Dilogarithm.rootN_mul_self,
    ← AddChar.map_add_eq_mul, neg_add_eq_sub, div_mul_eq_mul_div]

/-- Exchanging `v₁, v₂` of a tetrahedron of index `1` turns the branching of index `-1`, exchanges
the first and third numerators and charges, and changes the tensor by a Fourier matrix `S` of the
first and a monomial matrix `T` of the last factor, up to a `2 N`-th root of unity and the phase of
`g (1)`. -/
theorem symDilog_swap_one_two (hN : Odd N) (D : ChargedTetrahedron) (q : D.Roots N)
    (u : Fin 3 → rootsOfUnity N ℂ) (hp : D.index = 1) :
    ∃ (D' : ChargedTetrahedron) (q' : D'.Roots N) (u' : Fin 3 → rootsOfUnity N ℂ),
      D'.orientation = D.orientation ∧ D'.rank = D.rank.trans (Equiv.swap 1 2) ∧
      D'.charge = D.charge ∧ D'.index = -1 ∧
      q'.turn u' = ![q.turn u 2, q.turn u 1, q.turn u 0] ∧
      D'.edgeCharge = ![D.edgeCharge 2, D.edgeCharge 1, D.edgeCharge 0] ∧
      ∃ c : ℂ, c ^ (2 * N) = 1 ∧ ∀ α β γ δ : ZMod N,
        symDilog N D' q' α γ β δ u' =
          c * (dilogG N 1 / N) * ∑ a, (chi N) (((N / 2 + 1 : ℕ) : ZMod N) * δ ^ 2 - α * a) *
            symDilog N D q a β γ (-δ) u := by
  have hne := q.turn_ne_zero u
  have hq : q.turn u 0 ^ N + q.turn u 1 ^ N + q.turn u 2 ^ N = 0 := by
    simp only [q.turn_pow, q.numerator_sum]
  obtain ⟨E, r, w, hr⟩ := exists_turn_eq N (r := ![q.turn u 2, q.turn u 1, q.turn u 0])
    (fun j => by fin_cases j <;> simp [hne]) (by simp; linear_combination hq)
  let σ : Equiv.Perm (Fin 4) := D.rank.trans (Equiv.swap 1 2)
  have e0 : σ.symm 0 = D.rank.symm 0 := by simp [σ, Equiv.swap_apply_of_ne_of_ne]
  have e1 : σ.symm 1 = D.rank.symm 2 := by simp [σ]
  have e2 : σ.symm 2 = D.rank.symm 1 := by simp [σ]
  let D' : ChargedTetrahedron :=
    { orientation := D.orientation, rank := σ, modulus := E.modulus,
      modulus_ne_zero := E.modulus_ne_zero, modulus_succ := E.modulus_succ,
      charge := D.charge, charge_opposite := D.charge_opposite,
      charge_sum := by
        simp only [e0, e1, e2, Finset.pair_comm (D.rank.symm 2) (D.rank.symm 1)]
        linear_combination D.charge_sum }
  have hi : D'.index = -1 := by
    rw [← hp, ChargedTetrahedron.index, ChargedTetrahedron.index]
    simp [D', σ, Equiv.Perm.sign_trans]
  have hec : D'.edgeCharge = ![D.edgeCharge 2, D.edgeCharge 1, D.edgeCharge 0] := by
    simp [ChargedTetrahedron.edgeCharge, D', e0, e1, e2,
      Finset.pair_comm (D.rank.symm 2) (D.rank.symm 1)]
  have hsum : 1 - D.edgeCharge 0 - D.edgeCharge 1 = D.edgeCharge 2 := by
    simp [ChargedTetrahedron.edgeCharge]
    linear_combination -D.charge_sum
  let q' : D'.Roots N :=
    ⟨r.numerator, r.numerator_sum, r.modulus_eq, r.determination, r.determination_pow⟩
  have hr' : q'.turn w = ![q.turn u 2, q.turn u 1, q.turn u 0] := hr
  refine ⟨D', q', w, rfl, rfl, rfl, hi, hr', hec, ?_⟩
  obtain ⟨c, hc, h⟩ := SpineCalculus.Dilogarithm.dilogEntry_swap12 (P := D.index = 1)
    (P' := D'.index = 1) hp (by simp [hi]) hN hq hne (D.edgeCharge 0) (D.edgeCharge 1)
  refine ⟨c * (-1) ^ (N / 2), ?_, fun α β γ δ => ?_⟩
  · rw [mul_pow, ← pow_mul, mul_comm (N / 2), mul_assoc 2, pow_mul (-1 : ℂ) 2, neg_one_sq, one_pow,
      mul_one, mul_comm 2 N, pow_mul, hc]
    rcases Int.even_or_odd (D.edgeCharge 1) with h | h <;> simp [h.neg_one_zpow, ← pow_mul]
  simp only [SpineCalculus.Dilogarithm.symDilog_eq, hec, hr', Matrix.cons_val_zero,
    Matrix.cons_val_one, ← hsum]
  rw [h, mul_assoc, mul_assoc]
  congr 1
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_assoc (SpineCalculus.Dilogarithm.kerSInv N α _), ← mul_sum,
    SpineCalculus.Dilogarithm.sum_kerT, SpineCalculus.Dilogarithm.half]
  rw [SpineCalculus.Dilogarithm.kerSInv, Matrix.of_apply, SpineCalculus.Dilogarithm.nu,
    sub_eq_add_neg, AddChar.map_add_eq_mul, ← SpineCalculus.Dilogarithm.rootN_mul_self (N := N)]
  field_simp [SpineCalculus.Dilogarithm.rootN_ne_zero (N := N)]

/-! ### The pentagon -/

/-- The five-term relations among the ratios `-q₁/q₂` and `-q₀/q₂` of the turned roots of five
charged tetrahedra. -/
def FiveTermRoots {D : Fin 5 → ChargedTetrahedron} (q : ∀ t, (D t).Roots N)
    (w : Fin 5 → Fin 3 → rootsOfUnity N ℂ) : Prop :=
  let u t := -((q t).turn (w t) 1) / (q t).turn (w t) 2
  let v t := -((q t).turn (w t) 0) / (q t).turn (w t) 2
  u 1 = u 0 * u 2 ∧ u 3 = u 2 * u 4 ∧ v 0 = u 4 * v 1 ∧ v 4 = u 0 * v 3 ∧ v 2 = v 1 * v 3

/-- The relations among the charges `c₀` and `c₁` of the same tetrahedra. -/
def FiveTermCharges (D : Fin 5 → ChargedTetrahedron) : Prop :=
  let a t := (D t).edgeCharge 0
  let b t := (D t).edgeCharge 1
  a 1 = a 2 + a 0 ∧ a 3 = a 4 + a 2 ∧ b 1 = b 0 + a 4 ∧ b 3 = b 4 + a 0 ∧ b 2 = b 1 + b 3

/-- Five charged tetrahedra of index `1` with the five-term relations exist, with charges
`0, 0, 1`. -/
theorem exists_fiveTerm (hN : Odd N) :
    ∃ (D : Fin 5 → ChargedTetrahedron) (q : ∀ t, (D t).Roots N)
      (w : Fin 5 → Fin 3 → rootsOfUnity N ℂ),
      (∀ t, (D t).index = 1 ∧ (D t).edgeCharge = ![0, 0, 1]) ∧ FiveTermRoots N q w ∧
        FiveTermCharges D := by
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r ^ N = 2 := ⟨_, Complex.cpow_nat_inv_pow _ (NeZero.ne N)⟩
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ N = 3 / 4 := ⟨_, Complex.cpow_nat_inv_pow _ (NeZero.ne N)⟩
  have hr0 : r ≠ 0 := fun h => by simp [h, NeZero.ne N] at hr
  have hs0 : s ≠ 0 := fun h => by simp [h, NeZero.ne N] at hs; norm_num at hs
  let u : Fin 5 → ℂ := ![r, r * s, s, r * s, r]
  let v : Fin 5 → ℂ := ![-1, -1 / r, 1 / r ^ 2, -1 / r, -1]
  have h (t : Fin 5) : ∀ j, (![v t, u t, -1] : Fin 3 → ℂ) j ≠ 0 := fun j => by
    fin_cases j <;> fin_cases t <;> simp [u, v, hr0, hs0]
  have hc (t : Fin 5) : v t ^ N + u t ^ N + (-1) ^ N = 0 := by
    have h2 : (r ^ 2) ^ N = 2 ^ 2 := by rw [← pow_mul, mul_comm, pow_mul, hr]
    fin_cases t <;>
      simp [u, v, hN.neg_one_pow, div_pow, mul_pow, hr, hs, h2] <;> norm_num
  choose D q w hq using fun t => exists_turn_eq N (h t) (by simpa using hc t)
  let D' (t : Fin 5) : ChargedTetrahedron :=
    { orientation := 1, rank := 1, modulus := (D t).modulus,
      modulus_ne_zero := (D t).modulus_ne_zero, modulus_succ := (D t).modulus_succ,
      charge := pairCharge 0 0, charge_opposite := pairCharge_opposite 0 0,
      charge_sum := by decide }
  let q' (t : Fin 5) : (D' t).Roots N := ⟨(q t).numerator, (q t).numerator_sum, (q t).modulus_eq,
    (q t).determination, (q t).determination_pow⟩
  have hq' : ∀ t, (q' t).turn (w t) = ![v t, u t, -1] := hq
  have hc' : ∀ t, (D' t).edgeCharge = ![0, 0, 1] := fun t => by
    funext i; fin_cases i <;> rfl
  refine ⟨D', q', w, fun t => ⟨by simp [D', ChargedTetrahedron.index], hc' t⟩, ?_,
    by simp [FiveTermCharges, hc']⟩
  simp only [FiveTermRoots, hq', Matrix.cons_val, neg_div_neg_eq, div_one]
  refine ⟨rfl, mul_comm r s, ?_, ?_, ?_⟩ <;> simp [u, v] <;> field_simp

/-- The pentagon identity: for five charged tetrahedra of index `1` whose roots and charges match,
the product of three tensors is that of two, up to one `N`-th root of unity. -/
theorem symDilog_pentagon (hN : Odd N) (D : Fin 5 → ChargedTetrahedron)
    (q : ∀ t, (D t).Roots N) (w : Fin 5 → Fin 3 → rootsOfUnity N ℂ)
    (hp : ∀ t, (D t).index = 1) (hr : FiveTermRoots N q w) (hc : FiveTermCharges D) :
    ∃ ξ : ℂ, ξ ^ N = 1 ∧ ∀ α β γ ε φ δ : ZMod N,
      ∑ m, ∑ n, ∑ k, symDilog N (D 4) (q 4) α β m n (w 4) *
          symDilog N (D 2) (q 2) m γ ε k (w 2) * symDilog N (D 0) (q 0) n k φ δ (w 0) =
        ξ * ∑ g, symDilog N (D 1) (q 1) β γ g δ (w 1) * symDilog N (D 3) (q 3) α g ε φ (w 3) := by
  have hne t := (q t).turn_ne_zero (w t)
  let u (t : Fin 5) : ℂ := -((q t).turn (w t) 1) / (q t).turn (w t) 2
  let v (t : Fin 5) : ℂ := -((q t).turn (w t) 0) / (q t).turn (w t) 2
  obtain ⟨hu1, hu3, hv0, hv4, hv2⟩ := hr
  obtain ⟨ha1, ha3, hb1, hb3, hb2⟩ := hc
  have hu' : ∀ t, (q t).turn (w t) 1 / -((q t).turn (w t) 2) = u t := fun t =>
    (div_neg _).trans (neg_div _ _).symm
  have hv' : ∀ t, (q t).turn (w t) 0 / -((q t).turn (w t) 2) = v t := fun t =>
    (div_neg _).trans (neg_div _ _).symm
  have hc : ∀ t, u t ^ N + v t ^ N = 1 := fun t => by
    rw [← hu', ← hv', div_pow, div_pow, ← add_div, hN.neg_pow,
      div_eq_one_iff_eq (neg_ne_zero.2 (pow_ne_zero _ (hne t 2)))]
    simp only [(q t).turn_pow]
    linear_combination (q t).numerator_sum
  obtain ⟨ξ, hξ, h⟩ := SpineCalculus.Dilogarithm.dilogEntry_pentagon
    (a := fun t => (D t).edgeCharge 0) (b := fun t => (D t).edgeCharge 1) hN hu' hv' hc
    (fun t => by rw [← hu']; simp [hne]) (fun t => by rw [← hv']; simp [hne])
    hu1 hu3 hv0 hv4 hv2 ha1 ha3 hb1 hb3 hb2
  refine ⟨ξ, hξ, fun α β γ ε φ δ => ?_⟩
  simp only [SpineCalculus.Dilogarithm.symDilog_eq, hp]
  exact h α β γ ε φ δ

/-! ### The cut plane and the product of the moduli -/

/-- The function `g` is analytic wherever no factor meets the cut of the principal power, so it is
the continuation from the disc to the radially cut plane. -/
theorem differentiableAt_dilogG {x : ℂ}
    (hx : ∀ j ∈ Ico 1 N, 1 - x * ZMod.stdAddChar (j : ZMod N) ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (dilogG N) x := by
  unfold dilogG
  exact DifferentiableAt.fun_finsetProd fun j hj =>
    DifferentiableAt.cpow (by fun_prop) (by fun_prop) (hx j hj)

/-- The point `1` lies in the cut plane, so `g (1)` is the value of the continuation. -/
theorem differentiableAt_dilogG_one : DifferentiableAt ℂ (dilogG N) 1 :=
  differentiableAt_dilogG N fun j hj => by
    rw [one_mul, Complex.mem_slitPlane_iff]
    have hne : (ZMod.stdAddChar : AddChar (ZMod N) ℂ) (j : ZMod N) ≠ 1 := fun h => by
      have h0 : (j : ZMod N) = 0 :=
        ZMod.injective_stdAddChar (by rw [h, AddChar.map_zero_eq_one])
      rw [ZMod.natCast_eq_zero_iff] at h0
      have := Nat.le_of_dvd (mem_Ico.1 hj).1 h0
      have := (mem_Ico.1 hj).2
      omega
    have hn : ‖(ZMod.stdAddChar : AddChar (ZMod N) ℂ) (j : ZMod N)‖ = 1 := by
      rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _
    set u := (ZMod.stdAddChar : AddChar (ZMod N) ℂ) (j : ZMod N)
    rcases ((Complex.re_le_norm u).trans hn.le).lt_or_eq with h | h
    · left; simp only [Complex.sub_re, Complex.one_re]; linarith
    · refine absurd (Complex.ext h ?_) hne
      have := Complex.normSq_apply u
      rw [← Complex.sq_norm, hn, h] at this
      simp only [Complex.one_im]
      nlinarith

/-- The product of the three moduli is `-1`. -/
theorem prod_modulus (D : ChargedTetrahedron) :
    D.modulus 0 * D.modulus 1 * D.modulus 2 = -1 := by
  have h0 := D.modulus_succ 0
  have h1 := D.modulus_succ 1
  have n1 : 1 - D.modulus 0 ≠ 0 := fun h => D.modulus_ne_zero 1 (by simpa [h] using h0)
  have n0 := D.modulus_ne_zero 0
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl] at h0 h1
  rw [h1, h0]
  have e : 1 - 1 / (1 - D.modulus 0) = -D.modulus 0 / (1 - D.modulus 0) := by
    field_simp; ring
  rw [e, one_div_div]
  field_simp

/-! ### Turns and flattenings -/

/-- The ratios of turned roots are all `N`-th roots of the moduli with product `-1`. -/
theorem exists_turn_ratio_iff (hN : Odd N) (D : ChargedTetrahedron) (q : D.Roots N)
    (w : Fin 3 → ℂ) :
    (∃ u : Fin 3 → rootsOfUnity N ℂ, ∀ j, w j = -q.turn u (j + 1) / q.turn u (j + 2)) ↔
      (∀ j, w j ^ N = D.modulus j) ∧ w 0 * w 1 * w 2 = -1 := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨fun j => by rw [hu, div_pow, hN.neg_pow, q.turn_pow, q.turn_pow, q.modulus_eq], ?_⟩
    have h0 := q.turn_ne_zero u 0
    have h1 := q.turn_ne_zero u 1
    have h2 := q.turn_ne_zero u 2
    rw [hu, hu, hu]
    change -q.turn u 1 / q.turn u 2 * (-q.turn u 2 / q.turn u 0) * (-q.turn u 0 / q.turn u 1) = -1
    field_simp
  · rintro ⟨hw, hp⟩
    have hw0 : ∀ j, w j ≠ 0 := fun j h => D.modulus_ne_zero j <| by
      rw [← hw, h, zero_pow (NeZero.ne N)]
    have hr : ∀ j, q.root j ≠ 0 := fun j => by simpa [ChargedTetrahedron.Roots.turn] using q.turn_ne_zero 1 j
    have hpow : ∀ j, q.root j ^ N = q.numerator j := fun j => q.determination_pow _
    have hn : ∀ j, q.numerator j ≠ 0 := fun j => by rw [← hpow]; exact pow_ne_zero _ (hr j)
    have h0 : (-q.root 2 / (w 1 * q.root 0)) ^ N = 1 := by
      rw [div_pow, hN.neg_pow, mul_pow, hw, hpow, hpow, q.modulus_eq]
      change -q.numerator 2 / (-q.numerator 2 / q.numerator 0 * q.numerator 0) = 1
      rw [div_mul_cancel₀ _ (hn 0), div_self (neg_ne_zero.2 (hn 2))]
    have h1 : (-q.root 2 * w 0 / q.root 1) ^ N = 1 := by
      rw [div_pow, mul_pow, hN.neg_pow, hw, hpow, hpow, q.modulus_eq]
      change -q.numerator 2 * (-q.numerator 1 / q.numerator 2) / q.numerator 1 = 1
      have := hn 1
      have := hn 2
      field_simp
    refine ⟨![rootsOfUnity.mkOfPowEq _ h0, rootsOfUnity.mkOfPowEq _ h1, 1], fun j => ?_⟩
    have e0 := hr 0
    have e1 := hr 1
    have e2 := hr 2
    have f0 := hw0 0
    have f1 := hw0 1
    fin_cases j <;> simp [ChargedTetrahedron.Roots.turn] <;> field_simp
    linear_combination hp

/-- The ratios of turned roots are the root moduli `exp ((log w j + f j (N + 1) πi) / N)` of the
flattenings `f` of the tetrahedron, integers for which the numbers `log w j + f j πi` have sum zero:
a turn is a flattening modulo `N`. -/
theorem exists_turn_ratio_iff_flattening (hN : Odd N) (D : ChargedTetrahedron) (q : D.Roots N)
    (w : Fin 3 → ℂ) :
    (∃ u : Fin 3 → rootsOfUnity N ℂ, ∀ j, w j = -q.turn u (j + 1) / q.turn u (j + 2)) ↔
      ∃ f : Fin 3 → ℤ, ∑ j, (Complex.log (D.modulus j) + f j * (Real.pi * Complex.I)) = 0 ∧
        ∀ j, w j = Complex.exp
          ((Complex.log (D.modulus j) + f j * (N + 1) * (Real.pi * Complex.I)) / N) := by
  rw [exists_turn_ratio_iff N hN]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hlog := fun j => Complex.exp_log (D.modulus_ne_zero j)
  obtain ⟨m, hm⟩ := hN
  have hm' : (N : ℂ) = 2 * m + 1 := by exact_mod_cast hm
  constructor
  · rintro ⟨hw, hp⟩
    have hk : ∀ j, ∃ k : ℤ, w j = Complex.exp ((Complex.log (D.modulus j) +
        2 * k * (Real.pi * Complex.I)) / N) := fun j => by
      have h0 : w j ≠ 0 := fun h => D.modulus_ne_zero j <| by
        rw [← hw, h, zero_pow (NeZero.ne N)]
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
        (show Complex.exp (N * Complex.log (w j)) = Complex.exp (Complex.log (D.modulus j)) by
          rw [Complex.exp_nat_mul, Complex.exp_log h0, hw, hlog])
      refine ⟨k, ?_⟩
      rw [show Complex.log (D.modulus j) + 2 * k * (Real.pi * Complex.I) =
        N * Complex.log (w j) by rw [hk]; ring, mul_div_cancel_left₀ _ hN0, Complex.exp_log h0]
    choose k hk using hk
    obtain ⟨M, hM⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (show Complex.exp ((∑ j, (Complex.log (D.modulus j) + 2 * k j * (Real.pi * Complex.I))) / N) =
          Complex.exp (Real.pi * Complex.I) by
        rw [Complex.exp_pi_mul_I, ← hp, hk 0, hk 1, hk 2, ← Complex.exp_add, ← Complex.exp_add,
          Fin.sum_univ_three, add_div, add_div])
    rw [div_eq_iff hN0, Fin.sum_univ_three] at hM
    refine ⟨![2 * k 0 - N * (2 * M + 1), 2 * k 1, 2 * k 2], ?_, fun j => ?_⟩
    · rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val]
      push_cast
      linear_combination hM
    · rw [hk j, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-k j + ![(m + 1) * (2 * M + 1), 0, 0] j, ?_⟩
      rw [div_eq_iff hN0, add_mul, div_mul_cancel₀ _ hN0, hm']
      fin_cases j <;> simp [hm'] <;> ring
  · rintro ⟨f, hf, hw⟩
    have hexp : ∀ n : ℤ, Complex.exp (n * (N + 1) * (Real.pi * Complex.I)) = 1 := fun n =>
      Complex.exp_eq_one_iff.2 ⟨n * (m + 1), by rw [hm']; push_cast; ring⟩
    refine ⟨fun j => ?_, ?_⟩
    · rw [hw, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hN0, Complex.exp_add, hlog, hexp, mul_one]
    · rw [Fin.sum_univ_three] at hf
      have h : (Complex.exp (∑ j, Complex.log (D.modulus j)))⁻¹ = -1 := by
        rw [Fin.sum_univ_three, Complex.exp_add, Complex.exp_add, hlog, hlog, hlog, prod_modulus]
        norm_num
      rw [hw, hw, hw, ← Complex.exp_add, ← Complex.exp_add, ← h, ← Complex.exp_neg,
        Fin.sum_univ_three]
      congr 1
      field_simp
      linear_combination (N + 1) * hf

/-! ### Independence of the cuts -/

/-- Any value of a branch of `g` at a point other than a root of unity, that is any `N`-th root of
the product of the `(1 - x ζ ^ j) ^ j`, is the value of `g` times an `N`-th root of unity. -/
theorem exists_eq_mul_dilogG {x v : ℂ} (hx : x ^ N ≠ 1)
    (hv : v ^ N = ∏ j ∈ Ico 1 N, (1 - x * (chi N) (j : ZMod N)) ^ j) :
    ∃ η : ℂ, η ^ N = 1 ∧ v = η * dilogG N x := by
  have h0 : dilogG N x ≠ 0 := dilogG_ne_zero N fun _ _ => one_sub_ne_zero N hx _
  refine ⟨v / dilogG N x, ?_, (div_mul_cancel₀ v h0).symm⟩
  rw [div_pow, hv, ← dilogG_pow, div_self (pow_ne_zero _ h0)]

/-- So `h` formed from any branches of `g` at `x` and at `1` is `dilogH` times an `N`-th root of
unity: another choice of cuts changes `h` no further. -/
theorem exists_eq_mul_dilogH {x v w : ℂ} (hx : x ^ N ≠ 1)
    (hv : v ^ N = ∏ j ∈ Ico 1 N, (1 - x * (chi N) (j : ZMod N)) ^ j)
    (hw : w ^ N = ∏ j ∈ Ico 1 N, (1 - (chi N) (j : ZMod N)) ^ j) :
    ∃ η : ℂ, η ^ N = 1 ∧ x ^ (-((N / 2 : ℕ) : ℤ)) * v / w = η * dilogH N x := by
  obtain ⟨a, ha, rfl⟩ := exists_eq_mul_dilogG N hx hv
  have h1 := dilogG_one_ne_zero N
  refine ⟨a / (w / dilogG N 1), ?_, ?_⟩
  · rw [div_pow, div_pow, ha, hw, dilogG_pow]
    simp only [one_mul]
    rw [div_self (prod_ne_zero_iff.2 fun j hj =>
      pow_ne_zero _ (sub_ne_zero.2 (chi_natCast_ne_one N hj).symm)), one_div_one]
  · rw [dilogH]
    field_simp

open scoped Topology in
/-- The choice of the cuts is harmless.  A continuation `f` of the function of the unit disc to
an open connected set `U` around `0`, as one has with the cuts turned in any way, differs from
`g` at every point of `U`, on the radial cuts too, by an `N`-th root of unity; so does `h`. -/
theorem dilogH_continuation {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hfg : f =ᶠ[𝓝 0] dilogG N) {x : ℂ} (hx : x ∈ U) :
    ∃ ξ : ℂ, ξ ^ N = 1 ∧ f x = ξ * dilogG N x ∧
      x ^ (-((N / 2 : ℕ) : ℤ)) * f x / dilogG N 1 = ξ * dilogH N x := by
  have hP : DifferentiableOn ℂ
      (fun y : ℂ => ∏ j ∈ Ico 1 N, (1 - y * (chi N) (j : ZMod N)) ^ j) U := by fun_prop
  have key : Set.EqOn (fun y => f y ^ N) (fun y => ∏ j ∈ Ico 1 N, (1 - y * (chi N) (j : ZMod N)) ^ j) U :=
    ((hf.fun_pow N).analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hP.analyticOnNhd hU)
      hc h0 (hfg.mono fun y hy => by simp only [hy]; exact dilogG_pow N y)
  have hpow : f x ^ N = dilogG N x ^ N := (key hx).trans (dilogG_pow N x).symm
  obtain ⟨ξ, hξ, hfx⟩ : ∃ ξ : ℂ, ξ ^ N = 1 ∧ f x = ξ * dilogG N x := by
    by_cases hg : dilogG N x = 0
    · refine ⟨1, one_pow N, ?_⟩
      rw [hg, zero_pow (NeZero.ne N)] at hpow
      rw [eq_zero_of_pow_eq_zero hpow, hg, mul_zero]
    · exact ⟨f x / dilogG N x, by rw [div_pow, hpow, div_self (pow_ne_zero N hg)],
        (div_mul_cancel₀ _ hg).symm⟩
  refine ⟨ξ, hξ, hfx, ?_⟩
  rw [hfx, dilogH]
  ring

/-- A power taken with the logarithm whose cut is turned by `ε` is the principal one where the
turn carries no argument past `π`. -/
theorem exp_rotate_eq_cpow {w : ℂ} (hw : w ≠ 0) {ε : ℝ} (h1 : -Real.pi < w.arg - ε)
    (h2 : w.arg - ε ≤ Real.pi) (c : ℂ) :
    Complex.exp ((Complex.log (w * Complex.exp (-(ε * Complex.I))) + ε * Complex.I) * c) =
      w ^ c := by
  have hw' : w * Complex.exp (-(ε * Complex.I)) = Complex.exp (Complex.log w - ε * Complex.I) := by
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_log hw]
  have him : (Complex.log w - ε * Complex.I).im = w.arg - ε := by simp [Complex.log_im]
  rw [hw', Complex.log_exp (him ▸ h1) (him ▸ h2), sub_add_cancel, Complex.cpow_def_of_ne_zero hw]

/-- The plane cut from `1` in the direction `e ^ (iε)` is the domain of the turned logarithm. -/
theorem rotate_mem_slitPlane_iff (u : ℂ) (ε : ℝ) :
    (1 - u) * Complex.exp (-(ε * Complex.I)) ∈ Complex.slitPlane ↔
      ∀ t : ℝ, 0 ≤ t → u ≠ 1 + t * Complex.exp (ε * Complex.I) := by
  rw [Complex.mem_slitPlane_iff_not_le_zero]
  constructor
  · intro h t ht he
    refine h ?_
    rw [he, sub_add_cancel_left, neg_mul, mul_assoc, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero, mul_one, Complex.nonpos_iff]
    simp [ht]
  · intro h hle
    rw [Complex.nonpos_iff] at hle
    refine h (-((1 - u) * Complex.exp (-(ε * Complex.I))).re) (neg_nonneg.2 hle.1) ?_
    have hr : ((((1 - u) * Complex.exp (-(ε * Complex.I))).re : ℝ) : ℂ) =
        (1 - u) * Complex.exp (-(ε * Complex.I)) :=
      Complex.ext rfl (by simpa using hle.2.symm)
    rw [Complex.ofReal_neg, hr, neg_mul, mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero]
    ring

/-- Below a bound on `ε` the point lies off the turned cuts and no argument passes `π`. -/
theorem eventually_rotate {w : ℂ} (hw : w ≠ 0) :
    ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), -Real.pi < w.arg - ε ∧ w.arg - ε ≤ Real.pi ∧
      w * Complex.exp (-(ε * Complex.I)) ∈ Complex.slitPlane := by
  filter_upwards [Ioo_mem_nhdsGT (show 0 < w.arg + Real.pi by
    linarith [Complex.neg_pi_lt_arg w])] with ε hε
  have h1 : -Real.pi < w.arg - ε := by linarith [hε.2]
  have h2 : w.arg - ε < Real.pi := by linarith [hε.1, Complex.arg_le_pi w]
  refine ⟨h1, h2.le, Complex.mem_slitPlane_iff_arg.2 ⟨?_, mul_ne_zero hw (Complex.exp_ne_zero _)⟩⟩
  have hw' : w * Complex.exp (-(ε * Complex.I)) = Complex.exp (Complex.log w - ε * Complex.I) := by
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_log hw]
  have him : (Complex.log w - ε * Complex.I).im = w.arg - ε := by simp [Complex.log_im]
  rw [← Complex.log_im, hw', Complex.log_exp (him ▸ h1) (him ▸ h2.le), him]
  exact h2.ne

/-- At every point other than the roots of unity, also on a radial cut, `g` has the value of its
continuation to a plane with the cuts turned by some `ε > 0` away from the point: on that plane
there is a holomorphic function that is `g` on the unit disc and at the point. -/
theorem exists_rotatedCut_branch {x : ℂ} (hx : x ^ N ≠ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ G : ℂ → ℂ,
      (∀ j ∈ Ico 1 N, ∀ t : ℝ, 0 ≤ t →
        x * (chi N) (j : ZMod N) ≠ 1 + t * Complex.exp (ε * Complex.I)) ∧
      (∀ y : ℂ, (∀ j ∈ Ico 1 N, ∀ t : ℝ, 0 ≤ t →
        y * (chi N) (j : ZMod N) ≠ 1 + t * Complex.exp (ε * Complex.I)) →
          DifferentiableAt ℂ G y) ∧
      (∀ y : ℂ, ‖y‖ < 1 → G y = dilogG N y) ∧ G x = dilogG N x := by
  have hall : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ j ∈ Ico 1 N,
      -Real.pi < (1 - x * (chi N) (j : ZMod N)).arg - ε ∧
      (1 - x * (chi N) (j : ZMod N)).arg - ε ≤ Real.pi ∧
      (1 - x * (chi N) (j : ZMod N)) * Complex.exp (-(ε * Complex.I)) ∈ Complex.slitPlane :=
    (Finset.eventually_all _).2 fun j _ => eventually_rotate (one_sub_ne_zero N hx _)
  obtain ⟨ε, hε, hlt⟩ := (hall.and (Ioo_mem_nhdsGT (half_pos Real.pi_pos))).exists
  refine ⟨ε, hlt.1, fun y => ∏ j ∈ Ico 1 N, Complex.exp
    ((Complex.log ((1 - y * (chi N) (j : ZMod N)) * Complex.exp (-(ε * Complex.I))) +
      ε * Complex.I) * ((j : ℂ) / N)),
    fun j hj => (rotate_mem_slitPlane_iff _ _).1 (hε j hj).2.2, fun y hy => ?_, fun y hy => ?_,
    ?_⟩
  · refine DifferentiableAt.fun_finsetProd fun j hj => DifferentiableAt.cexp ?_
    refine DifferentiableAt.mul_const ?_ _
    refine DifferentiableAt.add_const _ ?_
    refine DifferentiableAt.clog ?_ ((rotate_mem_slitPlane_iff _ _).2 (hy j hj))
    exact ((differentiableAt_id.mul_const _).const_sub 1).mul_const _
  · simp only [dilogG]
    refine prod_congr rfl fun j _ => ?_
    have h1 : ‖y * (chi N) (j : ZMod N)‖ < 1 := by
      rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]; exact hy
    have hre : 0 < (1 - y * (chi N) (j : ZMod N)).re := by
      have := Complex.re_le_norm (y * (chi N) (j : ZMod N))
      rw [Complex.sub_re, Complex.one_re]; linarith
    have hw0 : 1 - y * (chi N) (j : ZMod N) ≠ 0 := fun h => by simp [h] at hre
    have harg := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
    exact exp_rotate_eq_cpow hw0 (by linarith [hlt.1, hlt.2, harg.1])
      (by linarith [hlt.1, harg.2, Real.pi_pos]) _
  · simp only [dilogG]
    exact prod_congr rfl fun j hj =>
      exp_rotate_eq_cpow (one_sub_ne_zero N hx _) (hε j hj).1 (hε j hj).2.1 _

/-- On the cut through `2 ζ²` for `N = 3` the negative factor has the root `e ^ (iπ/3)`. -/
theorem dilogH_three_cut :
    2 * (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) 2 * dilogG 3 1 *
        dilogH 3 (2 * (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) 2) =
      Complex.exp (Real.pi / 3 * Complex.I) *
        (1 - 2 * (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) 1) ^ ((2 : ℂ) / 3) := by
  have h := pow_mul_dilogH 3 (mul_ne_zero two_ne_zero (chi_ne_zero 3 2))
  rw [show 3 / 2 = 1 from rfl, pow_one] at h
  rw [h, dilogG, show Ico 1 3 = ({1, 2} : Finset ℕ) by decide, prod_pair (by norm_num)]
  congr 1
  · rw [mul_assoc, ← AddChar.map_add_eq_mul, show (2 : ZMod 3) + ((1 : ℕ) : ZMod 3) = 0 by decide,
      AddChar.map_zero_eq_one, mul_one, show (1 : ℂ) - 2 = -1 by norm_num,
      Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one]
    congr 1
    push_cast
    ring
  · rw [mul_assoc, ← AddChar.map_add_eq_mul, show (2 : ZMod 3) + ((2 : ℕ) : ZMod 3) = 1 by decide]
    norm_num

/-! ### Values -/

/-- For `N = 3` the value `g (1)` is `√3 e ^ (iπ/18)`, and `h (-1) = -e ^ (-iπ/6) / √3`. -/
theorem dilogH_three_neg_one :
    dilogG 3 1 = Real.sqrt 3 * Complex.exp (Real.pi / 18 * Complex.I) ∧
      dilogH 3 (-1) = -Complex.exp (-(Real.pi / 6 * Complex.I)) / Real.sqrt 3 := by
  have hs : (Real.sqrt 3 : ℝ) ≠ 0 := by positivity
  have hc : ∀ r θ : ℝ, 0 < r → -Real.pi < θ → θ ≤ Real.pi → ∀ a : ℂ,
      ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ a =
        Complex.exp ((Real.log r + θ * Complex.I) * a) := fun r θ hr h1 h2 a => by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)),
      Complex.log_ofReal_mul hr (Complex.exp_ne_zero _),
      Complex.log_exp (by simpa using h1) (by simpa using h2)]
  have hz : (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) 1 = -1 / 2 + Real.sqrt 3 / 2 * Complex.I := by
    have := ZMod.stdAddChar_coe (N := 3) 1
    rw [Int.cast_one] at this
    rw [this, show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / ((3 : ℕ) : ℂ) =
      ((Real.pi - Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub,
      Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  have hz2 : (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) 2 = -1 / 2 - Real.sqrt 3 / 2 * Complex.I := by
    have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [show (2 : ZMod 3) = 1 + 1 by decide, AddChar.map_add_eq_mul, hz]
    linear_combination (Complex.I ^ 2 / 4) * h3 + (3 / 4) * Complex.I_sq
  have he : ∀ θ : ℝ, Complex.exp (θ * Complex.I) = Real.cos θ + Real.sin θ * Complex.I := fun θ => by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) * Real.sqrt 3 = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hg (x a b : ℂ) (ha : 1 - x * (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) 1 = a)
      (hb : 1 - x * (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) 2 = b) :
      dilogG 3 x = a ^ ((1 : ℂ) / 3) * b ^ ((2 : ℂ) / 3) := by
    rw [dilogG, show Ico 1 3 = ({1, 2} : Finset ℕ) by decide, prod_pair (by norm_num)]
    simp only [Nat.cast_one, Nat.cast_ofNat, ha, hb]
  have g1 : dilogG 3 1 = Real.sqrt 3 * Complex.exp (Real.pi / 18 * Complex.I) := by
    rw [hg 1 ((Real.sqrt 3 : ℝ) * Complex.exp ((-(Real.pi / 6) : ℝ) * Complex.I))
        ((Real.sqrt 3 : ℝ) * Complex.exp ((Real.pi / 6 : ℝ) * Complex.I)),
      hc _ _ (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
      hc _ _ (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
      ← Complex.exp_add]
    · conv_rhs => rw [← Real.exp_log (show 0 < Real.sqrt 3 by positivity), Complex.ofReal_exp,
        ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · rw [hz, he, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six, Real.sin_pi_div_six]
      push_cast
      linear_combination (-1 / 2 : ℂ) * h3
    · rw [hz2, he, Real.cos_pi_div_six, Real.sin_pi_div_six]
      push_cast
      linear_combination (-1 / 2 : ℂ) * h3
  refine ⟨g1, ?_⟩
  rw [dilogH, g1, hg (-1) (((1 : ℝ) : ℂ) * Complex.exp ((Real.pi / 3 : ℝ) * Complex.I))
      (((1 : ℝ) : ℂ) * Complex.exp ((-(Real.pi / 3) : ℝ) * Complex.I)),
    hc _ _ one_pos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    hc _ _ one_pos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]), ← Complex.exp_add,
    show -(((3 / 2 : ℕ) : ℕ) : ℤ) = -1 by norm_num, zpow_neg_one, inv_neg, inv_one, neg_one_mul,
    neg_div, neg_div, mul_comm ((Real.sqrt 3 : ℝ) : ℂ), ← div_div, ← Complex.exp_sub]
  · congr 3
    simp only [Real.log_one]
    push_cast
    ring
  · rw [hz, he, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  · rw [hz2, he, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring


end QuantumHyperbolic.MatrixDilogarithmTest
