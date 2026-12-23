import Canon.QuantumGroup.DividedPower
import Canon.QuantumGroup.RootDatum
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.Sl2WeylRep
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.KBinomial
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tests for quantum divided powers

The divided power `x^(n)` is `1` for `n = 0`, `x` for `n = 1` and, over a field,
`x ^ n / [n]!`, so `x ^ 2 / (v + v⁻¹)` for `n = 2`; it satisfies `[n]! x^(n) = x ^ n` and the
product rule `x^(m) x^(n) = [m+n choose m] x^(m+n)` as long as the quantum factorial does not
vanish, does not change under `v ↦ v⁻¹` and is the ordinary divided power `x ^ n / n!` at
`v = 1`.  Explicit values are computed over the rational numbers at `v = 2`, where `[2] = 5/2`
and `[3]! = 105/8`, at the fourth root of unity `v = i`, where `[2] = 0` and the convention
gives `0`, and over the integers at `v = 1`, where `[2] = 2` is not a unit.  In the
Weyl modules of quantum `sl₂` the divided powers of `E` and `F` are the matrices of Gaussian
binomials, and in the quantum group of rank one at a parameter that is not a root of unity no
divided power of a generator vanishes.  In every quantum group `E_i` commutes past the divided
powers of `F_i` by `E_i F_i^(s+1) = F_i^(s+1) E_i + F_i^(s) [K_i; -s]`, and the quantum Serre
relations read `∑ (-1)^l E_i^(n-l) E_j E_i^(l) = 0` in divided powers.  A divided power has the
weight of the power: `K x^(n) = c ^ n x^(n) K` when `K x = c x K`, so that in a quantum group
`K_μ E_i^(n) = q^(n ⟨μ, α_i⟩) E_i^(n) K_μ` and `K_μ F_i^(n) = q^(-n ⟨μ, α_i⟩) F_i^(n) K_μ`.
-/

namespace QuantumGroup.DividedPowerSanity

/-! ### General properties -/

section CommRing

variable {k U : Type*} [CommRing k] [Semiring U] [Algebra k U] (v : kˣ) (x : U)

/-- The zeroth divided power is `1`. -/
theorem zeroth : dividedPowerB v x 0 = 1 := by
  simp [dividedPowerB]

/-- The first divided power of `x` is `x`. -/
theorem first : dividedPowerB v x 1 = x := by
  simp [dividedPowerB]

/-- If `[n]!` is a unit of the ground ring then `[n]! x^(n) = x ^ n`. -/
theorem qFactorial_smul_of_isUnit {n : ℕ} (h : IsUnit (qFactorial v n)) :
    qFactorial v n • dividedPowerB v x n = x ^ n := by
  rw [dividedPowerB, smul_smul, Ring.mul_inverse_cancel _ h, one_smul]

/-- If `[n]!` is a unit of the ground ring then the divided power `x^(n)` is the only `y` with
`[n]! y = x ^ n`. -/
theorem eq_of_qFactorial_smul_eq {n : ℕ} (h : IsUnit (qFactorial v n)) {y : U}
    (hy : qFactorial v n • y = x ^ n) : y = dividedPowerB v x n := by
  rw [dividedPowerB, ← hy, smul_smul, Ring.inverse_mul_cancel _ h, one_smul]

/-- If `[n]!` is not a unit of the ground ring then the divided power `x^(n)` is `0`, by
convention. -/
theorem eq_zero_of_not_isUnit {n : ℕ} (h : ¬ IsUnit (qFactorial v n)) :
    dividedPowerB v x n = 0 := by
  rw [dividedPowerB, Ring.inverse_non_unit _ h, zero_smul]

/-- The divided powers with respect to `v⁻¹` and to `v` agree. -/
theorem inv_parameter (n : ℕ) : dividedPowerB v⁻¹ x n = dividedPowerB v x n := by
  rw [dividedPowerB, dividedPowerB, qFactorial_inv]

/-- Algebra homomorphisms commute with divided powers. -/
theorem map_algHom {U' : Type*} [Semiring U'] [Algebra k U'] (f : U →ₐ[k] U') (n : ℕ) :
    f (dividedPowerB v x n) = dividedPowerB v (f x) n := by
  rw [dividedPowerB, dividedPowerB, map_smul, map_pow]

/-- A divided power has the weight of the power: if `K x = c • (x K)` for a scalar `c`, then
`K x^(n) = c ^ n • (x^(n) K)`. -/
theorem mul_dividedPower_of_mul_eq_smul {K : U} {c : k} (h : K * x = c • (x * K)) (n : ℕ) :
    K * dividedPowerB v x n = c ^ n • (dividedPowerB v x n * K) := by
  have hp : K * x ^ n = c ^ n • (x ^ n * K) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
        ← mul_assoc, pow_succ]
  rw [dividedPowerB, mul_smul_comm, hp, smul_mul_assoc, smul_comm]

end CommRing

section Field

variable {k U : Type*} [Field k] [Semiring U] [Algebra k U] (v : kˣ) (x : U)

/-- Over a field the divided power is `x ^ n / [n]!`, with the inverse of the field. -/
theorem eq_inv_smul (n : ℕ) : dividedPowerB v x n = (qFactorial v n)⁻¹ • x ^ n := by
  rw [dividedPowerB, Ring.inverse_eq_inv']

/-- The second divided power is `x ^ 2 / (v + v⁻¹)`: the quantum integer `[2]` is balanced. -/
theorem second : dividedPowerB v x 2 = ((v : k) + ((v⁻¹ : kˣ) : k))⁻¹ • x ^ 2 := by
  rw [eq_inv_smul, qFactorial_two]

/-- If `[n]!` does not vanish then `[n]! x^(n) = x ^ n`. -/
theorem qFactorial_smul {n : ℕ} (h : qFactorial v n ≠ 0) :
    qFactorial v n • dividedPowerB v x n = x ^ n := by
  rw [eq_inv_smul, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- If `[n]!` vanishes then the divided power `x^(n)` is `0`, by convention. -/
theorem eq_zero_of_qFactorial_eq_zero {n : ℕ} (h : qFactorial v n = 0) :
    dividedPowerB v x n = 0 := by
  rw [eq_inv_smul, h, inv_zero, zero_smul]

/-- The product rule `x^(m) x^(n) = [m+n choose m] x^(m+n)`, valid when `[m+n]! ≠ 0`. -/
theorem product_rule {m n : ℕ} (h : qFactorial v (m + n) ≠ 0) :
    dividedPowerB v x m * dividedPowerB v x n = qBinomial v (m + n) m • dividedPowerB v x (m + n) := by
  have hb := qBinomial_mul_qFactorial v (Nat.le_add_right m n)
  rw [Nat.add_sub_cancel_left] at hb
  have hm : qFactorial v m ≠ 0 := by
    rintro h0
    rw [h0] at hb
    exact h (by rw [← hb]; ring)
  have hn : qFactorial v n ≠ 0 := by
    rintro h0
    rw [h0] at hb
    exact h (by rw [← hb]; ring)
  have hbn : qBinomial v (m + n) m ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hb
    exact h hb.symm
  simp only [eq_inv_smul, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]
  congr 1
  rw [← hb]
  field_simp

/-- The rule `x x^(n) = [n+1] x^(n+1)`, valid when `[n+1]! ≠ 0`. -/
theorem mul_rule {n : ℕ} (h : qFactorial v (n + 1) ≠ 0) :
    x * dividedPowerB v x n = qInt v ((n : ℤ) + 1) • dividedPowerB v x (n + 1) := by
  have h1 := product_rule v x (m := 1) (n := n) (by rwa [add_comm])
  rw [first, add_comm 1 n, qBinomial_one_right] at h1
  rw [h1]
  push_cast
  rfl

/-- At `v = 1` the quantum divided power is the ordinary divided power `x ^ n / n!`. -/
theorem classical (n : ℕ) : dividedPowerB (1 : kˣ) x n = ((n.factorial : k))⁻¹ • x ^ n := by
  rw [eq_inv_smul, qFactorial_one_unit]

/-- The quantum Serre expression in divided powers:
`∑ (-1)^l [n choose l] x^(n-l) y x^l = [n]! ∑ (-1)^l x^(n-l) y x^(l)`, with divided powers of `x`
on the right, when `[n]! ≠ 0`.  So the Serre relation is `∑ (-1)^l x^(n-l) y x^(l) = 0`. -/
theorem serre_sum (y : U) (n : ℕ) (h : qFactorial v n ≠ 0) :
    ∑ l ∈ Finset.range (n + 1), ((-1 : k) ^ l * qBinomial v n l) • (x ^ (n - l) * y * x ^ l) =
      qFactorial v n • ∑ l ∈ Finset.range (n + 1),
        (-1 : k) ^ l • (dividedPowerB v x (n - l) * y * dividedPowerB v x l) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hb := qBinomial_mul_qFactorial v hln
  have hl0 : qFactorial v l ≠ 0 := by
    rintro h0
    rw [h0] at hb
    exact h (by rw [← hb]; ring)
  have hnl0 : qFactorial v (n - l) ≠ 0 := by
    rintro h0
    rw [h0] at hb
    exact h (by rw [← hb]; ring)
  simp only [eq_inv_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  rw [← hb]
  field_simp

end Field

section Triple

variable {k U : Type*} [Field k] [Ring U] [Algebra k U] (v : kˣ)

/-- In an algebra with elements `E`, `F`, `K`, `K'` satisfying the relations of quantum `sl₂`
at a parameter `v` that is not a root of unity, `E` commutes past the divided powers of `F` by
`E F^(s+1) = F^(s+1) E + F^(s) [K; -s]`, where `[K; -s] = (v^(-s) K - v^s K') / (v - v⁻¹)`. -/
theorem E_mul_dividedPower_F (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) {E F K K' : U}
    (hKK' : K * K' = 1) (hK'K : K' * K = 1)
    (hKF : K * F = (v : k) ^ (-2 : ℤ) • (F * K))
    (hEF : E * F - F * E = ((v : k) - (v : k)⁻¹)⁻¹ • (K - K')) (s : ℕ) :
    E * dividedPowerB v F (s + 1) = dividedPowerB v F (s + 1) * E +
      dividedPowerB v F s *
        (((v : k) - (v : k)⁻¹)⁻¹ • ((v : k) ^ (-(s : ℤ)) • K - (v : k) ^ (s : ℤ) • K')) := by
  have h := KBinomial.mul_dividedPower_F hv hKK' hK'K hKF hEF s
  rw [kBracket, neg_neg] at h
  exact h

end Triple

/-! ### Values -/

/-- Over the rational numbers at `v = 2`, where `[2] = 5/2`: the second divided power of `1`. -/
theorem rat_two_sq (v : ℚˣ) (hv : (v : ℚ) = 2) (x : ℚ) (hx : x = 1) :
    dividedPowerB v x 2 = 2 / 5 := by
  rw [eq_inv_smul, qFactorial_two, Units.val_inv_eq_inv_val, hv, hx]
  norm_num

/-- Over the rational numbers at `v = 2`, where `[3]! = [2] [3] = 5/2 * 21/4`: the third divided
power of `1`. -/
theorem rat_two_cube (v : ℚˣ) (hv : (v : ℚ) = 2) (x : ℚ) (hx : x = 1) :
    dividedPowerB v x 3 = 8 / 105 := by
  have h2 : qInt v ((2 : ℕ) : ℤ) = 5 / 2 := by
    have := qInt_two v
    rw [Units.val_inv_eq_inv_val, hv] at this
    rw [Nat.cast_ofNat, this]
    norm_num
  have h3 : qInt v ((2 : ℕ) + 1 : ℤ) = 21 / 4 := by
    rw [qInt_natCast_succ, h2, Units.val_zpow_eq_zpow_val, hv]
    norm_num
  rw [eq_inv_smul, qFactorial_succ, qFactorial_two, Units.val_inv_eq_inv_val, hv, h3, hx]
  norm_num

/-- Over the rational numbers at `v = 2`: the second divided power of `3` is `3 ^ 2 / [2]`. -/
theorem rat_three_sq (v : ℚˣ) (hv : (v : ℚ) = 2) (x : ℚ) (hx : x = 3) :
    dividedPowerB v x 2 = 18 / 5 := by
  rw [eq_inv_smul, qFactorial_two, Units.val_inv_eq_inv_val, hv, hx]
  norm_num

/-- A divided power is not the plain power: at `v = 2` the second divided power of `1` is not
`1 ^ 2`. -/
theorem rat_two_sq_ne_pow (v : ℚˣ) (hv : (v : ℚ) = 2) (x : ℚ) (hx : x = 1) :
    dividedPowerB v x 2 ≠ x ^ 2 := by
  rw [rat_two_sq v hv x hx, hx]
  norm_num

/-- At the fourth root of unity `v = i` the quantum integer `[2] = i + i⁻¹` vanishes, and the
second divided power is `0` by convention. -/
theorem complex_I_sq {U : Type*} [Semiring U] [Algebra ℂ U] (x : U) :
    dividedPowerB (Units.mk0 Complex.I Complex.I_ne_zero) x 2 = 0 := by
  apply eq_zero_of_qFactorial_eq_zero
  rw [qFactorial_two, Units.val_inv_eq_inv_val, Units.val_mk0, Complex.inv_I]
  ring

/-- Over the integers at `v = 1` the quantum integer `[2] = 2` is not a unit, and the second
divided power is `0` by convention: the integers do not contain `x ^ 2 / 2`. -/
theorem int_one_sq {U : Type*} [Semiring U] [Algebra ℤ U] (x : U) :
    dividedPowerB (1 : ℤˣ) x 2 = 0 := by
  apply eq_zero_of_not_isUnit
  rw [qFactorial_one_unit]
  decide

/-! ### Weyl modules and the quantum group of rank one -/

section Weyl

variable {k : Type*} [Field k] (v : kˣ) (n r : ℕ)

/-- In the Weyl module of highest weight `n` of quantum `sl₂` the divided power `E^(r)` is the
matrix `Sl2Weyl.EDiv`, which sends the basis vector `e_j` to `[n - j + r choose r] e_(j - r)`. -/
theorem weyl_E (h : qFactorial v r ≠ 0) :
    dividedPowerB v (Sl2Weyl.E v n) r = Sl2Weyl.EDiv v n r := by
  rw [eq_inv_smul, Sl2Weyl.E_pow, smul_smul, inv_mul_cancel₀ h, one_smul]

/-- In the Weyl module of highest weight `n` of quantum `sl₂` the divided power `F^(r)` is the
matrix `Sl2Weyl.FDiv`, which sends the basis vector `e_j` to `[j + r choose r] e_(j + r)`. -/
theorem weyl_F (h : qFactorial v r ≠ 0) :
    dividedPowerB v (Sl2Weyl.F v n) r = Sl2Weyl.FDiv v n r := by
  rw [eq_inv_smul, Sl2Weyl.F_pow, smul_smul, inv_mul_cancel₀ h, one_smul]

/-- The entries of the divided power `F^(r)` on a Weyl module are Gaussian binomials. -/
theorem weyl_F_apply (h : qFactorial v r ≠ 0) (i j : Fin (n + 1)) :
    dividedPowerB v (Sl2Weyl.F v n) r i j =
      if (i : ℕ) = (j : ℕ) + r then qBinomial v (i : ℕ) r else 0 := by
  rw [weyl_F v n r h, Sl2Weyl.FDiv_apply]

/-- On the Weyl module of highest weight `n` the divided power `E^(n)` sends the lowest weight
vector to the highest weight vector, with coefficient `1`, although `E ^ (n + 1) = 0`. -/
theorem weyl_E_top (h : qFactorial v n ≠ 0) :
    dividedPowerB v (Sl2Weyl.E v n) n 0 (Fin.last n) = 1 := by
  rw [weyl_E v n n h, Sl2Weyl.EDiv_self_apply]

end Weyl

section RankOne

variable {I : Type*} [Unique I] (C : CartanDatum I) {k : Type*} [Field k] (q : kˣ)

/-- In the quantum group of rank one at a parameter `q` that is not a root of unity, no divided
power `E^(r) = E ^ r / [r]!` (taken at `q_i = q ^ d`) vanishes. -/
theorem E_dividedPower_ne_zero (hq : ∀ n : ℤ, q ^ n = 1 → n = 0) (i : I) (r : ℕ) :
    dividedPowerB (q ^ C.d i) (Uq.E k q (RootDatum.rootLattice C) i) r ≠ 0 := by
  obtain rfl : i = default := Unique.eq_default i
  have hv : ∀ n : ℤ, (q ^ C.d default) ^ n = 1 → n = 0 :=
    pow_zpow_eq_one q hq (C.d_pos default).ne'
  intro h0
  have h1 := congrArg (Sl2Weyl.rootLatticeRep q r (val_sub_val_inv_ne_zero _ hv)) h0
  rw [eq_inv_smul, Sl2Weyl.rootLatticeRep,
    Sl2Weyl.rep_inv_qFactorial_smul_E_pow q _ _ r _ _ default r (qFactorial_ne_zero _ hv r),
    map_zero] at h1
  have h2 := congrFun (congrFun h1 0) (Fin.last r)
  rw [Sl2Weyl.EDiv_self_apply] at h2
  exact one_ne_zero h2

/-- In the quantum group of rank one at a parameter `q` that is not a root of unity, no divided
power `F^(r) = F ^ r / [r]!` (taken at `q_i = q ^ d`) vanishes. -/
theorem F_dividedPower_ne_zero (hq : ∀ n : ℤ, q ^ n = 1 → n = 0) (i : I) (r : ℕ) :
    dividedPowerB (q ^ C.d i) (Uq.F k q (RootDatum.rootLattice C) i) r ≠ 0 := by
  obtain rfl : i = default := Unique.eq_default i
  have hv : ∀ n : ℤ, (q ^ C.d default) ^ n = 1 → n = 0 :=
    pow_zpow_eq_one q hq (C.d_pos default).ne'
  intro h0
  have h1 := congrArg (Sl2Weyl.rootLatticeRep q r (val_sub_val_inv_ne_zero _ hv)) h0
  rw [eq_inv_smul, Sl2Weyl.rootLatticeRep,
    Sl2Weyl.rep_inv_qFactorial_smul_F_pow q _ _ r _ _ default r (qFactorial_ne_zero _ hv r),
    map_zero] at h1
  have h2 := congrFun (congrFun h1 (Fin.last r)) 0
  rw [Sl2Weyl.FDiv_self_apply] at h2
  exact one_ne_zero h2

/-- In quantum `sl₂` over `ℚ(q)`, with `q` the indeterminate, `[r]! E^(r) = E ^ r` for all `r`:
the divided powers are honest quotients of the powers. -/
theorem sl2_qFactorial_smul_E (r : ℕ) :
    qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) r •
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 1)) 0) r =
      Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 ^ r :=
  qFactorial_smul _ _ (qFactorial_ne_zero _ ratFuncX_zpow_eq_one r)

/-- In quantum `sl₂` over `ℚ(q)`, with `q` the indeterminate, the divided power `E^(r)` is not
zero. -/
theorem sl2_E_dividedPower_ne_zero (r : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 1)) 0) r ≠ 0 := by
  have h := E_dividedPower_ne_zero (CartanDatum.typeA 1)
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ratFuncX_zpow_eq_one 0 r
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rwa [hd, pow_one] at h

end RankOne

/-! ### Divided powers in a quantum group -/

section QuantumGroup

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k]
  (q : kˣ) (R : RootDatum C Λ)

/-- In every quantum group, at a parameter with `q_i = q ^ d i` not a root of unity, the
generator `E_i` commutes past the divided powers of `F_i` by
`E_i F_i^(s+1) = F_i^(s+1) E_i + F_i^(s) (q_i^(-s) K_i - q_i^s K_i⁻¹) / (q_i - q_i⁻¹)`. -/
theorem uq_E_mul_dividedPower_F (i : I) (hq : ∀ n : ℕ, n ≠ 0 → (q ^ C.d i) ^ n ≠ 1) (s : ℕ) :
    Uq.E k q R i * dividedPowerB (q ^ C.d i) (Uq.F k q R i) (s + 1) =
      dividedPowerB (q ^ C.d i) (Uq.F k q R i) (s + 1) * Uq.E k q R i +
        dividedPowerB (q ^ C.d i) (Uq.F k q R i) s *
          ((((q ^ C.d i : kˣ) : k) - ((q ^ C.d i : kˣ) : k)⁻¹)⁻¹ •
            (((q ^ C.d i : kˣ) : k) ^ (-(s : ℤ)) • Uq.K k q R (R.root i) -
              ((q ^ C.d i : kˣ) : k) ^ (s : ℤ) • Uq.K k q R (-R.root i))) := by
  refine E_mul_dividedPower_F (q ^ C.d i) hq (Uq.K_mul_K_neg _) (Uq.K_neg_mul_K _) ?_ ?_ s
  · rw [Uq.K_mul_F, R.pairing_root, C.cartan_diag, ← Units.val_zpow_eq_zpow_val,
      ← zpow_natCast q (C.d i), ← zpow_mul, mul_neg]
  · rw [Uq.E_mul_F_sub, Units.val_inv_eq_inv_val]

/-- In every quantum group the divided power `E_i^(n)` has the weight `n α_i`:
`K_μ E_i^(n) = q^(n ⟨μ, α_i⟩) E_i^(n) K_μ` for every `μ` of the lattice. -/
theorem uq_K_mul_dividedPower_E (μ : Λ) (i : I) (n : ℕ) :
    Uq.K k q R μ * dividedPowerB (q ^ C.d i) (Uq.E k q R i) n =
      ((q ^ R.pairing i μ : kˣ) : k) ^ n •
        (dividedPowerB (q ^ C.d i) (Uq.E k q R i) n * Uq.K k q R μ) :=
  mul_dividedPower_of_mul_eq_smul _ _ (Uq.K_mul_E μ i) n

/-- In every quantum group the divided power `F_i^(n)` has the weight `-n α_i`:
`K_μ F_i^(n) = q^(-n ⟨μ, α_i⟩) F_i^(n) K_μ` for every `μ` of the lattice. -/
theorem uq_K_mul_dividedPower_F (μ : Λ) (i : I) (n : ℕ) :
    Uq.K k q R μ * dividedPowerB (q ^ C.d i) (Uq.F k q R i) n =
      ((q ^ (-R.pairing i μ) : kˣ) : k) ^ n •
        (dividedPowerB (q ^ C.d i) (Uq.F k q R i) n * Uq.K k q R μ) :=
  mul_dividedPower_of_mul_eq_smul _ _ (Uq.K_mul_F μ i) n

/-- The quantum Serre relation in divided powers: for `i ≠ j` and `n = 1 - a i j`, if the quantum
factorial `[n]!` at `q_i` does not vanish then `∑ (-1)^l E_i^(n-l) E_j E_i^(l) = 0` in the
quantum group. -/
theorem uq_serre_dividedPower_E {i j : I} (hij : i ≠ j)
    (h : qFactorial (q ^ C.d i) (C.serreExp i j) ≠ 0) :
    ∑ l ∈ Finset.range (C.serreExp i j + 1), (-1 : k) ^ l •
      (dividedPowerB (q ^ C.d i) (Uq.E k q R i) (C.serreExp i j - l) * Uq.E k q R j *
        dividedPowerB (q ^ C.d i) (Uq.E k q R i) l) = 0 := by
  have h1 := Uq.qSerre_E (k := k) (q := q) (R := R) hij
  rw [qSerre, serre_sum _ _ _ _ h] at h1
  exact (smul_eq_zero.mp h1).resolve_left h

end QuantumGroup

end QuantumGroup.DividedPowerSanity
