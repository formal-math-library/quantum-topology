import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.GenericImage
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.EvenBinomialValues
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModule

/-!
# Commutation of the divided powers in `U_ℏ`

Moving `E_i^(r)` past `F_i^(s) K_i^s` gives a sum of `F_i^(s-t) K_i^(s-t)`, an even binomial in
`K_i²` and `E_i^(r-t)`, each term with a power of `v`: Lusztig's commutation formula read in the
even integral form.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Sections 5.4 and 5.5.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.exists_dividedE_mul_dividedF_K`: the formula.
* `Canon.FormalQuantumGroup.IsStandardData.dividedE_mul_dividedF_K_of_ne`: different indices.
-/

noncomputable section

open PowerSeries
open Finsupp (single)
open scoped Polynomial

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k]

/-- Series in one symbol `X` read in `U_ℏ` at `X = H i`. -/
def cartanHom (a : I → I → ℤ) (d : I → kˣ) (i : I) :
    PowerSeries k[X] →ₐ[k] FormalQuantumGroup a d :=
  (mk a d).comp (mapAlgHom (Polynomial.aeval (freeH i)))

variable {a : I → I → ℤ} {d : I → kˣ} (i : I)

variable (d) in
/-- The series of `K_i^m` in the symbol `X`. -/
abbrev cartanPower (m : ℤ) : PowerSeries k[X] :=
  expSeries (k := k) (((m : k) * half d i) • Polynomial.X)

variable (d) in
/-- The series `q_i^z`. -/
abbrev qScalar (z : ℤ) : PowerSeries k[X] :=
  scalarSeries ((q d i ^ z : (PowerSeries k)ˣ) : PowerSeries k)

/-- Scalars go to scalars. -/
theorem cartanHom_scalarSeries (r : PowerSeries k) :
    cartanHom a d i (scalarSeries r) = algebraMap (PowerSeries k) (FormalQuantumGroup a d) r := by
  rw [cartanHom, AlgHom.comp_apply, mapAlgHom_scalarSeries]
  rfl

/-- The series of `K_i^m` goes to `K (m α_i)`. -/
theorem cartanHom_cartanPower [Fintype I] [DecidableEq I] (m : ℤ) :
    cartanHom a d i (cartanPower d i m) = K a d (m • single i (1 : ℤ)) := by
  rw [K_eq_mk, cartanHom, AlgHom.comp_apply, mapAlgHom_expSeries_apply, map_smul,
    Polynomial.aeval_X, cartanSymbol, Finset.sum_eq_single i] <;>
    simp +contextual [eq_comm]

/-- The powers of `K_i` multiply. -/
theorem cartanPower_mul (m n : ℤ) :
    cartanPower d i m * cartanPower d i n = cartanPower d i (m + n) := by
  rw [← expSeries_add_of_commute (Commute.all _ _)]
  congr 1
  push_cast
  rw [add_mul, add_smul]

/-- The powers of `q_i` multiply. -/
theorem qScalar_mul (y z : ℤ) : qScalar d i y * qScalar d i z = qScalar d i (y + z) := by
  rw [← map_mul, ← Units.val_mul, ← zpow_add]

/-- A product of powers of `q_i`. -/
theorem prod_qScalar (f : ℕ → ℤ) (t : ℕ) :
    ∏ j ∈ Finset.range t, qScalar d i (f j) = qScalar d i (∑ j ∈ Finset.range t, f j) := by
  induction t with
  | zero => simp [qScalar]
  | succ t ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, qScalar_mul]

/-- An exponential of the argument of a binomial. -/
theorem expSeries_symbol (m z : ℤ) :
    expSeries (k := k) (((m : k) * half d i) • Polynomial.X + ((z : k) * half d i) • (1 : k[X])) =
      qScalar d i z * cartanPower d i m := by
  rw [expSeries_add_of_commute (Commute.all _ _), expSeries_smul_one, mul_comm,
    QuantumGroup.formalExp_intCast_mul]
  rfl

/-- `d_i` is twice its half. -/
theorem coe_eq_two_mul_half : (d i : k) = 2 * half d i := by
  rw [half, ← mul_assoc, show (2 : k) = algebraMap ℚ k 2 by simp [map_ofNat], ← map_mul]
  norm_num

variable [CharZero k]

/-- The product of the two-term factors of the binomial `[K_i; c; t]` without its denominator. -/
abbrev binomialNumerator (d : I → kˣ) (i : I) (c : ℤ) (t : ℕ) : PowerSeries k[X] :=
  ∏ j ∈ Finset.range t,
    (qScalar d i (c - j) * cartanPower d i 1 - qScalar d i (j - c) * cartanPower d i (-1))

/-- The denominator `∏ (q_i^(j+1) - q_i^(-j-1))` over `j < t`. -/
abbrev binomialDenominator (d : I → kˣ) (i : I) (t : ℕ) : PowerSeries k :=
  ∏ j ∈ Finset.range t, (((q d i ^ ((j : ℤ) + 1) : (PowerSeries k)ˣ) : PowerSeries k) -
    ((q d i ^ (-((j : ℤ) + 1)) : (PowerSeries k)ˣ) : PowerSeries k))

omit [CharZero k] in
/-- The denominator is the Pochhammer product up to a power of `q_i`. -/
theorem scalarSeries_pochhammerSeries (t : ℕ) :
    scalarSeries (A := k[X]) (pochhammerSeries (d i : k) t) =
      qScalar d i (∑ j ∈ Finset.range t, ((j : ℤ) + 1)) *
        scalarSeries (binomialDenominator d i t) := by
  rw [← prod_qScalar, map_prod, pochhammerSeries, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← map_mul, mul_sub, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add,
    add_neg_cancel, zpow_zero, Units.val_one]
  congr 3
  rw [show ((j : ℤ) + 1) + ((j : ℤ) + 1) = 2 * ((j : ℤ) + 1) by ring, q,
    ← QuantumGroup.formalExp_intCast_mul, coe_eq_two_mul_half]
  push_cast
  congr 1
  ring

/-- The binomial `[K_i; c; t] K_i^t`, without its denominator, as an even binomial. -/
theorem binomialNumerator_mul_cartanPower (c : ℤ) (t : ℕ) :
    ∃ z : ℤ, binomialNumerator d i c t * cartanPower d i t =
      qScalar d i z * scalarSeries (binomialDenominator d i t) *
        (cartanPower d i (2 * (t / 2 : ℕ)) * evenCartanSeries (d i : k) ((d i : k) • Polynomial.X +
          (((c - t + 1 + ((t - 1) / 2 : ℕ) : ℤ) : k) * (d i : k)) • (1 : k[X])) t) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (t - 1) / 2 = m := ⟨_, rfl⟩
  rw [hm]
  set u : ℤ := c - t + 1 + (m : ℤ) with hu
  set y := (d i : k) • Polynomial.X + ((u : k) * (d i : k)) • (1 : k[X]) with hy
  set h := t / 2
  refine ⟨(∑ j ∈ Finset.range t, ((j : ℤ) - c)) + 2 * h * u +
    ∑ j ∈ Finset.range t, ((j : ℤ) + 1), ?_⟩
  have hexp : cartanPower d i (2 * (h : ℕ)) * qScalar d i (2 * h * u) *
      expSeries (k := k) (-((h : ℕ) : k) • y) = 1 := by
    rw [mul_comm (cartanPower d i _), ← expSeries_symbol, neg_smul,
      show ((((2 * (h : ℕ)) : ℤ) : k) * half d i) • Polynomial.X +
          ((((2 * (h : ℕ) * u) : ℤ) : k) * half d i) • (1 : k[X]) = (h : k) • y by
        rw [hy, coe_eq_two_mul_half, smul_add, smul_smul, smul_smul]
        push_cast
        congr 2 <;> ring,
      mul_comm, expSeries_neg_mul]
  have hfac : ∀ j ∈ Finset.range t,
      (qScalar d i (c - j) * cartanPower d i 1 - qScalar d i (j - c) * cartanPower d i (-1)) *
          cartanPower d i 1 =
        qScalar d i (j - c) * (qScalar d i (2 * (c - j)) * cartanPower d i 2 - 1) := fun j _ => by
    rw [sub_mul, mul_assoc, mul_assoc, cartanPower_mul, cartanPower_mul, mul_sub, ← mul_assoc,
      qScalar_mul, show (j : ℤ) - c + 2 * (c - j) = c - j by ring, neg_add_cancel,
      show (1 : ℤ) + 1 = 2 from rfl]
    simp [cartanPower, expSeries_zero_eq_one]
  have hpow : ∏ _j ∈ Finset.range t, cartanPower d i 1 = cartanPower d i t := by
    clear hexp hfac hy hu h u y hm
    induction t with
    | zero => simp [cartanPower, expSeries_zero_eq_one]
    | succ t ih => rw [Finset.prod_range_succ, ih, cartanPower_mul, Nat.cast_succ]
  have hprod : ∏ j ∈ Finset.range t, (qScalar d i (2 * (c - j)) * cartanPower d i 2 - 1) =
      ∏ j ∈ Finset.range t, (expSeries (k := k)
        (y + ((d i : k) * ((j : k) - (m : k))) • (1 : k[X])) - 1) := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    rw [← expSeries_symbol, hy, add_assoc, ← add_smul, Nat.cast_sub (by omega : j ≤ t - 1),
      Nat.cast_sub (by omega : 1 ≤ t), coe_eq_two_mul_half, hu]
    push_cast
    congr 4
    ring
  rw [← hpow, binomialNumerator, ← Finset.prod_mul_distrib, Finset.prod_congr rfl hfac,
    Finset.prod_mul_distrib, prod_qScalar, hprod, ← qScalar_mul, ← qScalar_mul]
  have key := scalarSeries_mul_evenCartanSeries (k := k) (d i).ne_zero y t
  rw [hm] at key
  linear_combination
    -qScalar d i (∑ j ∈ Finset.range t, ((j : ℤ) - c)) * cartanPower d i (2 * (h : ℕ)) *
        qScalar d i (2 * h * u) * key -
      qScalar d i (∑ j ∈ Finset.range t, ((j : ℤ) - c)) *
        (∏ j ∈ Finset.range t, (expSeries (k := k)
          (y + ((d i : k) * ((j : k) - (m : k))) • (1 : k[X])) - 1)) * hexp +
      qScalar d i (∑ j ∈ Finset.range t, ((j : ℤ) - c)) * cartanPower d i (2 * (h : ℕ)) *
        qScalar d i (2 * h * u) * evenCartanSeries (d i : k) y t *
        scalarSeries_pochhammerSeries (d := d) i t

variable [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → kˣ}
  (hd : ∀ i, (d i : k) = D.d i)

include hd in
omit [CharZero k] in
/-- Moving `K γ` past a divided power of `E i`. -/
theorem dividedE_mul_K (i : I) (n : ℕ) (γ : I →₀ ℤ) :
    dividedE D.a d i n * K D.a d γ =
      ((vParam k ^ (-(n : ℤ) * D.form γ (single i 1)) : (PowerSeries k)ˣ) : PowerSeries k) •
        (K D.a d γ * dividedE D.a d i n) := by
  have h : ∀ n : ℕ, K D.a d γ * E D.a d i ^ n =
      ((vParam k ^ ((n : ℤ) * D.form γ (single i 1)) : (PowerSeries k)ˣ) : PowerSeries k) •
        (E D.a d i ^ n * K D.a d γ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, K_mul_E hd, ← vParam,
        mul_smul_comm, smul_smul, ← Units.val_mul, ← zpow_add, ← mul_assoc]
      push_cast
      congr 3
      ring
  rw [dividedE, mul_smul_comm, h, smul_mul_assoc, smul_comm (invFactorial d i n), smul_smul,
    ← Units.val_mul, ← zpow_add, neg_mul, neg_add_cancel, zpow_zero, Units.val_one, one_smul]

include hd in
/-- The image of `[K_i; c; t]` times its denominator. -/
theorem binomialDenominator_smul_genericHom_kBinom (i : I) (c : ℤ) (t : ℕ) :
    algebraMap (PowerSeries k) (LaurentSeries k) (binomialDenominator d i t) •
        genericHom hd (QuantumGroup.kBinom i c t) =
      toLaurent D.a d (cartanHom D.a d i (binomialNumerator d i c t)) := by
  have hgs : ∀ z : ℤ, genericScalar k (((qVar ^ D.d i) ^ z : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      algebraMap (PowerSeries k) (LaurentSeries k)
        ((q d i ^ z : (PowerSeries k)ˣ) : PowerSeries k) := fun z => by
    rw [map_q_zpow_eq hd, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_zpow₀, map_pow, genericScalar_qVar]
  induction t with
  | zero => simp [binomialDenominator, binomialNumerator, QuantumGroup.kBinom]
  | succ t ih =>
    have hne : ((q d i ^ ((t : ℤ) + 1) : (PowerSeries k)ˣ) : PowerSeries k) -
        ((q d i ^ (-((t : ℤ) + 1)) : (PowerSeries k)ˣ) : PowerSeries k) ≠ 0 := fun e => by
      have h0 : binomialDenominator d i (t + 1) = 0 := by
        rw [binomialDenominator, Finset.prod_range_succ, e, mul_zero]
      have h1 := scalarSeries_pochhammerSeries (d := d) i (t + 1)
      rw [h0, map_zero, mul_zero, ← map_zero (scalarSeries (A := k[X]) (k := k))] at h1
      exact pochhammerSeries_ne_zero (d i).ne_zero _
        (PowerSeries.map_injective _ (RingHom.injective _) h1)
    rw [QuantumGroup.kBinom, map_mul, genericHom_smul, map_inv₀, map_sub, map_sub,
      genericHom_smul, genericHom_smul, hgs, hgs, hgs, hgs, QuantumGroup.Ki, genericHom_K,
      genericHom_K, binomialDenominator, Finset.prod_range_succ, map_mul, mul_smul_comm,
      smul_smul, mul_assoc, map_sub (algebraMap (PowerSeries k) (LaurentSeries k)),
      mul_inv_cancel₀ (by rw [← map_sub]; simpa using
        (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries k) (LaurentSeries k))).2 hne),
      mul_one, ← smul_mul_assoc, ih, binomialNumerator, binomialNumerator,
      Finset.prod_range_succ, map_mul (cartanHom D.a d i), map_mul (toLaurent D.a d)]
    congr 1
    simp only [map_sub, map_mul, cartanHom_scalarSeries, cartanHom_cartanPower,
      ← Algebra.smul_def, toLaurent_smul, one_smul, neg_smul, algebraMap_smul]
    rfl

omit [CharZero k] in
/-- The even binomial in the symbol of `K_i`. -/
theorem cartanHom_even (i : I) (m : ℤ) (u : k) (t : ℕ) :
    cartanHom D.a d i (cartanPower d i m * evenCartanSeries (d i : k)
        ((d i : k) • Polynomial.X + u • (1 : k[X])) t) =
      K D.a d (m • single i (1 : ℤ)) * mk D.a d (evenCartanSeries (d i : k)
        ((d i : k) • freeH i + u • (1 : Free I k)) t) := by
  rw [map_mul, cartanHom_cartanPower, cartanHom, AlgHom.comp_apply, mapAlgHom_evenCartanSeries]
  simp

variable {w : List I}

/-- Lusztig's commutation formula in the even integral form. -/
theorem IsStandardData.exists_dividedE_mul_dividedF_K (h : IsStandardData D d w) (i : I)
    (r s : ℕ) :
    ∃ z u : ℕ → ℤ, dividedE D.a d i r *
        (dividedF D.a d i s * K D.a d ((s : ℤ) • single i (1 : ℤ))) =
      ∑ t ∈ Finset.range (min r s + 1),
        ((vParam k ^ z t : (PowerSeries k)ˣ) : PowerSeries k) •
          (dividedF D.a d i (s - t) * K D.a d (((s - t : ℕ) : ℤ) • single i (1 : ℤ)) *
            (K D.a d (((2 * (t / 2) : ℕ) : ℤ) • single i (1 : ℤ)) *
              FormalQuantumGroup.mk D.a d (evenCartanSeries (d i : k)
                ((d i : k) • freeH i + ((u t : k) * (d i : k)) • (1 : Free I k)) t)) *
            dividedE D.a d i (r - t)) := by
  have hd := h.coe_scaling
  set u : ℕ → ℤ := fun t => 2 * (t : ℤ) - r - s - t + 1 + ((t - 1) / 2 : ℕ) with hu
  choose z hz using fun t : ℕ => binomialNumerator_mul_cartanPower (d := d) i
    (2 * (t : ℤ) - r - s) t
  refine ⟨fun t => -((r - t : ℕ) : ℤ) * D.form ((s : ℤ) • single i (1 : ℤ)) (single i 1) +
    (D.d i : ℤ) * z t, u, h.toLaurent_injective ?_⟩
  rw [← mul_assoc, map_mul, map_mul (toLaurent D.a d) (dividedE _ _ _ _), ← genericHom_dividedE hd,
    ← genericHom_dividedF hd, ← map_mul (genericHom hd), QuantumGroup.dividedE_mul_dividedF,
    map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hts : t ≤ s := (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)).trans (min_le_right _ _)
  rw [map_mul, map_mul, genericHom_dividedE, genericHom_dividedF, toLaurent_smul, mul_assoc,
    ← map_mul (toLaurent D.a d) (dividedE D.a d i (r - t)), dividedE_mul_K hd, toLaurent_smul,
    mul_smul_comm, map_mul (toLaurent D.a d) (K D.a d _) (dividedE _ _ _ _)]
  have hKt : genericHom hd (QuantumGroup.kBinom i (2 * (t : ℤ) - r - s) t) *
        toLaurent D.a d (K D.a d ((t : ℤ) • single i (1 : ℤ))) =
      algebraMap (PowerSeries k) (LaurentSeries k)
          ((q d i ^ z t : (PowerSeries k)ˣ) : PowerSeries k) •
        toLaurent D.a d (K D.a d (((2 * (t / 2) : ℕ) : ℤ) • single i (1 : ℤ)) *
          FormalQuantumGroup.mk D.a d (evenCartanSeries (d i : k)
            ((d i : k) • freeH i + ((u t : k) * (d i : k)) • (1 : Free I k)) t)) := by
    have hne : algebraMap (PowerSeries k) (LaurentSeries k) (binomialDenominator d i t) ≠ 0 := by
      intro e
      have h0 := (map_eq_zero_iff _
        (IsFractionRing.injective (PowerSeries k) (LaurentSeries k))).1 e
      have h1 := scalarSeries_pochhammerSeries (d := d) i t
      rw [h0, map_zero, mul_zero, ← map_zero (scalarSeries (A := k[X]) (k := k))] at h1
      exact pochhammerSeries_ne_zero (d i).ne_zero _
        (PowerSeries.map_injective _ (RingHom.injective _) h1)
    refine (smul_right_injective _ hne) ?_
    simp only
    rw [← smul_mul_assoc, binomialDenominator_smul_genericHom_kBinom hd,
      ← cartanHom_cartanPower, ← map_mul, ← map_mul, hz t, map_mul, map_mul (cartanHom D.a d i),
      cartanHom_scalarSeries, cartanHom_scalarSeries, cartanHom_even, ← map_mul (algebraMap _ _),
      ← Algebra.smul_def, toLaurent_smul, map_mul (algebraMap _ (LaurentSeries k)), mul_comm,
      mul_smul]
    rfl
  have hcomm : K D.a d (((s - t : ℕ) : ℤ) • single i (1 : ℤ)) *
      (K D.a d (((2 * (t / 2) : ℕ) : ℤ) • single i (1 : ℤ)) * FormalQuantumGroup.mk D.a d
        (evenCartanSeries (d i : k)
        ((d i : k) • freeH i + ((u t : k) * (d i : k)) • (1 : Free I k)) t)) =
      K D.a d (((2 * (t / 2) : ℕ) : ℤ) • single i (1 : ℤ)) * FormalQuantumGroup.mk D.a d
        (evenCartanSeries (d i : k)
        ((d i : k) • freeH i + ((u t : k) * (d i : k)) • (1 : Free I k)) t) *
      K D.a d (((s - t : ℕ) : ℤ) • single i (1 : ℤ)) := by
    rw [← cartanHom_even, ← cartanHom_cartanPower, ← map_mul, ← map_mul, mul_comm]
  rw [show (s : ℤ) • single i (1 : ℤ) =
      (t : ℤ) • single i (1 : ℤ) + ((s - t : ℕ) : ℤ) • single i (1 : ℤ) by
    rw [← add_smul, Nat.cast_sub hts, add_sub_cancel], ← K_mul_K]
  rw [map_mul (toLaurent D.a d) (K D.a d ((t : ℤ) • _)), mul_assoc, ← mul_assoc (genericHom hd _),
    ← mul_assoc (genericHom hd _), hKt, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
    q_eq_vParam_pow (hd i), ← zpow_natCast, ← zpow_mul, ← map_mul (algebraMap _ _),
    ← Units.val_mul, ← zpow_add, mul_assoc (dividedF D.a d i (s - t)), hcomm]
  simp only [map_mul, mul_assoc]

/-- Divided powers of different indices commute up to a power of `v`. -/
theorem IsStandardData.dividedE_mul_dividedF_K_of_ne (h : IsStandardData D d w) {i j : I}
    (hij : i ≠ j) (r s : ℕ) :
    ∃ z : ℤ, dividedE D.a d i r *
        (dividedF D.a d j s * K D.a d ((s : ℤ) • single j (1 : ℤ))) =
      ((vParam k ^ z : (PowerSeries k)ˣ) : PowerSeries k) •
        (dividedF D.a d j s * K D.a d ((s : ℤ) • single j (1 : ℤ)) * dividedE D.a d i r) := by
  have hd := h.coe_scaling
  have hc : dividedE D.a d i r * dividedF D.a d j s =
      dividedF D.a d j s * dividedE D.a d i r := by
    refine h.toLaurent_injective ?_
    rw [map_mul, map_mul, ← genericHom_dividedE hd, ← genericHom_dividedF hd, ← map_mul,
      ← map_mul, QuantumGroup.dividedE_mul_dividedF_of_ne hij]
  refine ⟨-(r : ℤ) * D.form ((s : ℤ) • single j (1 : ℤ)) (single i 1), ?_⟩
  rw [← mul_assoc, hc, mul_assoc, dividedE_mul_K hd, mul_smul_comm, mul_assoc]

end Canon.FormalQuantumGroup

end
