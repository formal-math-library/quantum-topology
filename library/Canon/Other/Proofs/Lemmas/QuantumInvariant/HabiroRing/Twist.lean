import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp

/-!
# Habiro's twist element paired with the odd-dimensional representations

For a unit `v` write `{i} = v ^ i - v ^ (-i)` and `{a}_n = {a} {a - 1} ⋯ {a - n + 1}`. Habiro's
`Pₙ = ∏_{p < n} (V₁ - v ^ (2p+1) - v ^ (-2p-1))` takes the value `{k + n}_(2n)` at
`V₁ = v ^ (2k+1) + v ^ (-2k-1)`, that is, paired with the normalised representation of dimension
`2k + 1`, and his twist element `∑ v ^ (n(n+3)/2) Pₙ / {n}!` takes the value of the twist
`v ^ (2k(k+1))` there (Habiro's Propositions 6.6 and 9.1). Multiplied by `[2k+1]` the terms of
this sum are Laurent polynomials in `v`; the identity then holds in every commutative ring.
-/

noncomputable section

open Finset

namespace Canon

section Ring

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- `{i} = v ^ i - v ^ (-i)`. -/
def qBrace (i : ℤ) : R := ((v ^ i : Rˣ) : R) - ((v ^ (-i) : Rˣ) : R)

/-- The falling product `{a}_n = {a} {a - 1} ⋯ {a - n + 1}`. -/
def qBraceProd (a : ℤ) (n : ℕ) : R := ∏ j ∈ range n, qBrace v (a - j)

/-- Habiro's polynomial `Pₙ = ∏_{p < n} (X - v ^ (2p+1) - v ^ (-2p-1))`, with `X` for `V₁`. -/
def habiroP (n : ℕ) : Polynomial R :=
  ∏ p ∈ range n, (Polynomial.X -
    Polynomial.C (((v ^ (2 * (p : ℤ) + 1) : Rˣ) : R) + ((v ^ (-(2 * (p : ℤ) + 1)) : Rˣ) : R)))

/-- The exponent `n (n + 3) / 2` of `v` in the twist element. -/
def twistExponent (n : ℕ) : ℕ := n * (n + 3) / 2

/-- The `n`-th term of the twist element paired with the representation of dimension `2k + 1`,
`v ^ (n(n+3)/2) [2k+1] {k+n}_(2n) / {n}!`, written without division. -/
def twistTerm (n k : ℕ) : R :=
  (v : R) ^ twistExponent n *
    (((v ^ ((k : ℤ) - n) : Rˣ) : R) * qBinom v (k + n + 1) (2 * n + 1) +
      ((v ^ (-((k : ℤ) + n + 1)) : Rˣ) : R) * qBinom v (k + n) (2 * n + 1)) *
    qNat v (2 * n + 1) * qBraceProd v (2 * n : ℕ) n

lemma twistExponent_succ (n : ℕ) : twistExponent (n + 1) = twistExponent n + (n + 2) := by
  simp only [twistExponent]
  have : (n + 1) * (n + 1 + 3) = n * (n + 3) + 2 * (n + 2) := by ring
  omega

@[simp] lemma qBrace_zero : qBrace v 0 = 0 := by simp [qBrace]

lemma qBrace_natCast (n : ℕ) :
    qBrace v n = ((v : R) - ((v⁻¹ : Rˣ) : R)) * qNat v n :=
  (sub_inv_mul_qNat v n).symm

lemma qBrace_inv (i : ℤ) : qBrace v⁻¹ i = -qBrace v i := by
  simp [qBrace]

/-- `{a + b} = v ^ b {a} + v ^ (-a) {b}`. -/
lemma qBrace_add (a b : ℤ) :
    qBrace v (a + b) = ((v ^ b : Rˣ) : R) * qBrace v a + ((v ^ (-a) : Rˣ) : R) * qBrace v b := by
  simp only [qBrace, mul_sub, ← Units.val_mul, ← zpow_add]
  rw [add_comm b a, add_comm b (-a), show -a + -b = -(a + b) by ring]
  ring

@[simp] lemma qBraceProd_zero (a : ℤ) : qBraceProd v a 0 = 1 := by simp [qBraceProd]

lemma qBraceProd_succ (a : ℤ) (n : ℕ) :
    qBraceProd v a (n + 1) = qBraceProd v a n * qBrace v (a - n) := by
  rw [qBraceProd, prod_range_succ, ← qBraceProd]

lemma qBraceProd_succ' (a : ℤ) (n : ℕ) :
    qBraceProd v a (n + 1) = qBrace v a * qBraceProd v (a - 1) n := by
  rw [qBraceProd, prod_range_succ', mul_comm, Nat.cast_zero, sub_zero, qBraceProd]
  exact congrArg _ (prod_congr rfl fun j _ => by congr 1; push_cast; ring)

lemma qBraceProd_add (a : ℤ) (m n : ℕ) :
    qBraceProd v a (m + n) = qBraceProd v a m * qBraceProd v (a - m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, qBraceProd_succ, ih, qBraceProd_succ, mul_assoc, Nat.cast_add, sub_sub]

lemma qBraceProd_eq_zero {a : ℤ} {n : ℕ} {j : ℕ} (hj : j < n) (h : qBrace v (a - j) = 0) :
    qBraceProd v a n = 0 :=
  prod_eq_zero (mem_range.2 hj) h

/-- `{a}_m = [a, m] {m}_m`. -/
lemma qBraceProd_eq_qBinom_mul (a m : ℕ) :
    qBraceProd v a m = qBinom v a m * qBraceProd v m m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [qBraceProd_succ, ih, qBraceProd_succ' v ((m + 1 : ℕ) : ℤ), Nat.cast_succ, add_sub_cancel_right]
    have h := qBinom_sub_mul v a m
    simp only [qBrace, neg_sub]
    linear_combination (-qBraceProd v (m : ℤ) m) * h

/-- Habiro's (6.10): `Pₙ` at `v ^ (2k+1) + v ^ (-2k-1)` is `{k + n}_(2n)`. -/
lemma eval_habiroP (k : ℤ) (n : ℕ) :
    (habiroP v n).eval (((v ^ (2 * k + 1) : Rˣ) : R) + ((v ^ (-(2 * k + 1)) : Rˣ) : R)) =
      qBraceProd v (k + n) (2 * n) := by
  induction n with
  | zero => simp [habiroP]
  | succ n ih =>
    rw [habiroP, prod_range_succ, ← habiroP, Polynomial.eval_mul, ih,
      show 2 * (n + 1) = 2 * n + 1 + 1 by ring, qBraceProd_succ, qBraceProd_succ']
    rw [show k + ((n + 1 : ℕ) : ℤ) - 1 = k + n by push_cast; ring]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, qBrace, sub_mul,
      mul_sub, mul_assoc, mul_add]
    push_cast
    have e : ∀ a b : ℤ, ((v ^ a : Rˣ) : R) * ((v ^ b : Rˣ) : R) = ((v ^ (a + b) : Rˣ) : R) :=
      fun a b => by rw [← Units.val_mul, ← zpow_add]
    ring_nf
    simp only [mul_assoc, e]
    ring_nf

lemma map_qBrace {S : Type*} [CommRing S] (φ : R →+* S) (i : ℤ) :
    φ (qBrace v i) = qBrace (Units.map (φ : R →* S) v) i := by
  simp [qBrace, ← map_zpow]

lemma map_qBraceProd {S : Type*} [CommRing S] (φ : R →+* S) (a : ℤ) (n : ℕ) :
    φ (qBraceProd v a n) = qBraceProd (Units.map (φ : R →* S) v) a n := by
  simp [qBraceProd, map_prod, map_qBrace]

lemma map_twistTerm {S : Type*} [CommRing S] (φ : R →+* S) (n k : ℕ) :
    φ (twistTerm v n k) = twistTerm (Units.map (φ : R →* S) v) n k := by
  simp only [twistTerm, map_mul, map_add, map_pow, map_qNat, map_qBinom, map_qBraceProd,
    ← map_zpow, Units.coe_map, MonoidHom.coe_coe]

/-- The terms beyond `k` vanish. -/
lemma twistTerm_eq_zero_of_lt {n k : ℕ} (h : k < n) : twistTerm v n k = 0 := by
  rw [twistTerm, qBinom_eq_zero_of_lt v (by omega), qBinom_eq_zero_of_lt v (by omega)]
  simp

/-- The defining property of `twistTerm`: times `{n}! (v - v⁻¹)` it is
`v ^ (n(n+3)/2) {2k+1} {k+n}_(2n)`. -/
lemma twistTerm_mul (n k : ℕ) :
    twistTerm v n k * qBraceProd v n n * ((v : R) - ((v⁻¹ : Rˣ) : R)) =
      (v : R) ^ twistExponent n * qBrace v (2 * k + 1) * qBraceProd v (k + n) (2 * n) := by
  have h2n : qBraceProd v (2 * n : ℕ) n * qBraceProd v n n =
      qBraceProd v (2 * n : ℕ) (2 * n) := by
    rw [show qBraceProd v (2 * n : ℕ) (2 * n) = qBraceProd v (2 * n : ℕ) (n + n) by rw [two_mul],
      qBraceProd_add, show ((2 * n : ℕ) : ℤ) - n = n by push_cast; ring]
  have hodd : qBraceProd v (2 * n : ℕ) (2 * n) * qBrace v ((2 * n + 1 : ℕ) : ℤ) =
      qBraceProd v (2 * n + 1 : ℕ) (2 * n + 1) := by
    rw [qBraceProd_succ', mul_comm, Nat.cast_succ, add_sub_cancel_right]
  have b₁ := qBraceProd_eq_qBinom_mul v (k + n + 1) (2 * n + 1)
  have b₂ := qBraceProd_eq_qBinom_mul v (k + n) (2 * n + 1)
  rw [qBraceProd_succ', Nat.cast_succ, add_sub_cancel_right] at b₁
  rw [qBraceProd_succ] at b₂
  have hb := qBrace_add v ((k : ℤ) + n + 1) ((k : ℤ) - n)
  rw [show (k : ℤ) + n + 1 + ((k : ℤ) - n) = 2 * k + 1 by ring] at hb
  have hbr := qBrace_natCast v (2 * n + 1)
  simp only [twistTerm]
  push_cast at *
  rw [show ((k : ℤ) + n - 2 * (n : ℤ)) = (k : ℤ) - n by ring] at b₂
  linear_combination
    (-((v : R) ^ twistExponent n *
        (((v ^ ((k : ℤ) - n) : Rˣ) : R) * qBinom v (k + n + 1) (2 * n + 1) +
          ((v ^ (-((k : ℤ) + n + 1)) : Rˣ) : R) * qBinom v (k + n) (2 * n + 1)) *
        qBraceProd v (2 * (n : ℤ)) n * qBraceProd v n n)) * hbr +
    ((v : R) ^ twistExponent n *
        (((v ^ ((k : ℤ) - n) : Rˣ) : R) * qBinom v (k + n + 1) (2 * n + 1) +
          ((v ^ (-((k : ℤ) + n + 1)) : Rˣ) : R) * qBinom v (k + n) (2 * n + 1)) *
        qBrace v (2 * (n : ℤ) + 1)) * h2n +
    ((v : R) ^ twistExponent n *
        (((v ^ ((k : ℤ) - n) : Rˣ) : R) * qBinom v (k + n + 1) (2 * n + 1) +
          ((v ^ (-((k : ℤ) + n + 1)) : Rˣ) : R) * qBinom v (k + n) (2 * n + 1))) * hodd -
    ((v : R) ^ twistExponent n * ((v ^ ((k : ℤ) - n) : Rˣ) : R)) * b₁ -
    ((v : R) ^ twistExponent n * ((v ^ (-((k : ℤ) + n + 1)) : Rˣ) : R)) * b₂ -
    ((v : R) ^ twistExponent n * qBraceProd v ((k : ℤ) + n) (2 * n)) * hb

end Ring

section Field

variable {K : Type*} [Field K] (v : Kˣ)

lemma qBraceProd_self_ne_zero {n : ℕ} (hv : ∀ i : ℕ, 0 < i → i ≤ n → qBrace v i ≠ 0) :
    qBraceProd v n n ≠ 0 := by
  refine prod_ne_zero_iff.2 fun j hj => ?_
  have := mem_range.1 hj
  rw [← Nat.cast_sub this.le]
  exact hv _ (by omega) (by omega)

/-- Habiro's Proposition 9.1 on the representation of dimension `2k + 1`. -/
theorem sum_twist (k : ℕ) (hv : ∀ i : ℕ, 0 < i → i ≤ k → qBrace v i ≠ 0) :
    ∑ n ∈ range (k + 1), (v : K) ^ twistExponent n * qBraceProd v (k + n) (2 * n) /
      qBraceProd v n n = (v : K) ^ (2 * k * (k + 1)) := by
  induction k with
  | zero => simp [twistExponent]
  | succ k ih =>
    have hv0 : (v : K) ≠ 0 := v.ne_zero
    let c : ℕ → K := fun n => (v : K) ^ twistExponent n / qBraceProd v n n
    let α : K := -((v : K) ^ ((k : ℤ) + 1) + (v : K) ^ (3 * ((k : ℤ) + 1)))
    let G : ℕ → K := fun n => match n with
      | 0 => 0
      | m + 1 => c (m + 1) * qBrace v (m + 1 : ℕ) * α * (v : K) ^ (-2 * ((m : ℤ) + 1)) *
          qBraceProd v (k + (m + 1 : ℕ)) (2 * m + 1)
    have hc : ∀ n, n ≤ k → c (n + 1) * qBrace v (n + 1 : ℕ) = c n * (v : K) ^ (n + 2) := by
      intro n hn
      have h1 := hv (n + 1) (by omega) (by omega)
      have h2 := qBraceProd_self_ne_zero v (n := n) fun i hi hi' => hv i hi (by omega)
      simp only [c, twistExponent_succ, pow_add]
      rw [qBraceProd_succ', Nat.cast_succ, add_sub_cancel_right]
      rw [Nat.cast_succ] at h1
      field_simp
    have hstep : ∀ n, n ≤ k + 1 →
        c n * qBraceProd v ((k + 1 : ℕ) + n) (2 * n) -
          (v : K) ^ (4 * (k + 1)) * (c n * qBraceProd v (k + n) (2 * n)) = G (n + 1) - G n := by
      intro n hn
      rcases n with _ | m
      · have h1 : c 1 * qBrace v 1 = (v : K) ^ (2 : ℤ) := by
          have h := hc 0 (by omega)
          simp only [c, twistExponent, qBraceProd_zero] at h ⊢
          simpa [zpow_two, pow_two] using h
        have h0 : c 0 = 1 := by simp [c, twistExponent]
        simp only [G, Nat.mul_zero, qBraceProd_zero, zero_add, qBraceProd_succ, one_mul, mul_one,
          Nat.cast_zero, Nat.cast_one, sub_zero, h0]
        rw [h1]
        simp only [α, qBrace, Units.val_zpow_eq_zpow_val]
        rw [← zpow_natCast (v : K)]
        simp only [mul_neg, neg_mul, mul_one, mul_sub, add_mul, mul_add, ← zpow_add₀ hv0]
        push_cast
        ring_nf
        simp
        ring
      · have hlt : m ≤ k := by omega
        have hG : G (m + 1 + 1) = c (m + 1) * α * (v : K) ^ (-((m : ℤ) + 1)) *
            (qBrace v ((k : ℤ) + 1 + (m + 1)) * qBraceProd v ((k : ℤ) + (m + 1)) (2 * m + 1) *
              qBrace v ((k : ℤ) + 1 - (m + 1))) := by
          rcases hlt.eq_or_lt with rfl | hlt'
          · have h0 : qBrace v ((m : ℤ) + 1 - (m + 1)) = 0 := by simp
            rw [h0]
            simp only [G, mul_zero]
            rw [qBraceProd_eq_zero v (j := 2 * m + 2) (by omega)
              (by convert qBrace_zero v using 2; push_cast; ring), mul_zero]
          · simp only [G]
            rw [hc (m + 1) (by omega), show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring,
              qBraceProd_succ, qBraceProd_succ']
            rw [← zpow_natCast (v : K) (m + 1 + 2)]
            push_cast
            rw [show (v : K) ^ (-((m : ℤ) + 1)) =
              (v : K) ^ ((m : ℤ) + 1 + 2) * (v : K) ^ (-2 * ((m : ℤ) + 1 + 1)) by
                rw [← zpow_add₀ hv0]; congr 1; ring]
            rw [show (k : ℤ) + ((m : ℤ) + 1 + 1) - 1 = (k : ℤ) + (m + 1) by ring,
              show (k : ℤ) + ((m : ℤ) + 1 + 1) = (k : ℤ) + 1 + (m + 1) by ring,
              show (k : ℤ) + 1 + ((m : ℤ) + 1) - (2 * (m : ℤ) + 2) = (k : ℤ) + 1 - (m + 1) by
                ring]
            ring
        rw [hG, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, qBraceProd_succ' v (_ + _) (2 * m + 1),
          qBraceProd_succ v ((k : ℤ) + _) (2 * m + 1)]
        simp only [G]
        push_cast
        rw [show (k : ℤ) + 1 + ((m : ℤ) + 1) - 1 = k + (m + 1) by ring,
          show (k : ℤ) + ((m : ℤ) + 1) - (2 * (m : ℤ) + 1) = (k : ℤ) + 1 - (m + 1) by ring]
        have key : qBrace v ((k : ℤ) + 1 + (m + 1)) -
            (v : K) ^ (4 * (k + 1)) * qBrace v ((k : ℤ) + 1 - (m + 1)) =
            α * (v : K) ^ (-((m : ℤ) + 1)) *
              (qBrace v ((k : ℤ) + 1 + (m + 1)) * qBrace v ((k : ℤ) + 1 - (m + 1))) -
            α * (v : K) ^ (-2 * ((m : ℤ) + 1)) * qBrace v ((m : ℤ) + 1) := by
          rw [← zpow_natCast (v : K)]
          simp only [α, qBrace, Units.val_zpow_eq_zpow_val, neg_mul, sub_mul, mul_sub, add_mul,
            mul_add, neg_add, ← zpow_add₀ hv0]
          push_cast
          ring_nf
        linear_combination (c (m + 1) * qBraceProd v ((k : ℤ) + (m + 1)) (2 * m + 1)) * key
    have htel := sum_range_sub G (k + 2)
    rw [← sum_congr rfl fun n hn => hstep n (by have := mem_range.1 hn; omega)] at htel
    have htop : G (k + 2) = 0 := by
      simp only [G]
      rw [qBraceProd_eq_zero v (j := 2 * (k + 1)) (by omega)
        (by convert qBrace_zero v using 2; push_cast; ring), mul_zero]
    rw [htop, show G 0 = 0 from rfl, sub_zero, sum_sub_distrib, ← mul_sum, sub_eq_zero] at htel
    have hlast : c (k + 1) * qBraceProd v (k + (k + 1 : ℕ)) (2 * (k + 1)) = 0 := by
      rw [qBraceProd_eq_zero v (j := 2 * k + 1) (by omega)
        (by convert qBrace_zero v using 2; push_cast; ring), mul_zero]
    rw [sum_range_succ (fun n => c n * qBraceProd v (k + n) (2 * n)) (k + 1), hlast, add_zero]
      at htel
    have hk := ih fun i hi hi' => hv i hi (by omega)
    simp only [c, div_mul_eq_mul_div] at htel
    rw [show k + 1 + 1 = k + 2 from rfl, htel, hk, ← pow_add]
    congr 1
    ring

/-- `sum_twist` times `[2k + 1]`. -/
lemma sum_twistTerm_field (k : ℕ) (hv : ∀ i : ℕ, 0 < i → i ≤ k + 1 → qBrace v i ≠ 0) :
    ∑ n ∈ range (k + 1), twistTerm v n k = (v : K) ^ (2 * k * (k + 1)) * qNat v (2 * k + 1) := by
  have h1 : (v : K) - ((v⁻¹ : Kˣ) : K) ≠ 0 := by
    simpa [qBrace] using hv 1 one_pos (by omega)
  rw [← sum_twist v k fun i hi hi' => hv i hi (by omega), sum_mul]
  refine sum_congr rfl fun n hn => mul_right_cancel₀ h1 ?_
  have hn' := qBraceProd_self_ne_zero v (n := n) fun i hi hi' =>
    hv i hi (by have := mem_range.1 hn; omega)
  have ht := twistTerm_mul v n k
  rw [show (2 * (k : ℤ) + 1) = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring, qBrace_natCast] at ht
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hn']
  linear_combination ht

end Field

/-- The twist identity in the Laurent polynomials in `v`, and hence in every commutative ring. -/
theorem sum_twistTerm {R : Type*} [CommRing R] (v : Rˣ) (k : ℕ) :
    ∑ n ∈ range (k + 1), twistTerm v n k = (v : R) ^ (2 * k * (k + 1)) * qNat v (2 * k + 1) := by
  let L := LaurentPolynomial ℤ
  let t : Lˣ := (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit
  have htz : ∀ j : ℤ, ((t ^ j : Lˣ) : L) = LaurentPolynomial.T j := by
    have hnat : ∀ j : ℕ, ((t ^ j : Lˣ) : L) = LaurentPolynomial.T j := fun j => by
      rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, LaurentPolynomial.T_pow, mul_one]
    intro j
    obtain ⟨j, rfl | rfl⟩ := j.eq_nat_or_neg
    · simpa using hnat j
    · rw [zpow_neg, zpow_natCast]
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [hnat, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have huniv : ∑ n ∈ range (k + 1), twistTerm t n k =
      (t : L) ^ (2 * k * (k + 1)) * qNat t (2 * k + 1) := by
    apply IsFractionRing.injective L (FractionRing L)
    simp only [map_sum, map_mul, map_pow, map_twistTerm, map_qNat]
    refine (sum_twistTerm_field _ k fun i hi _ => ?_).trans rfl
    rw [← map_qBrace, map_ne_zero_iff _ (IsFractionRing.injective L (FractionRing L)), qBrace,
      htz, htz, sub_ne_zero]
    intro h
    have := congrArg (fun f : LaurentPolynomial ℤ => f.coeff (i : ℤ)) h
    simp [LaurentPolynomial.T_apply, show -(i : ℤ) ≠ i by omega] at this
  let φ : L →+* R := LaurentPolynomial.eval₂ (Int.castRingHom R) v
  have hφ : φ (t : L) = v := by
    rw [IsUnit.unit_spec]
    exact (LaurentPolynomial.eval₂_T _ _ _).trans (by rw [zpow_one])
  have hv : Units.map (φ : L →* R) t = v := Units.ext hφ
  have h := congrArg φ huniv
  simp only [map_sum, map_mul, map_pow, map_twistTerm, map_qNat, hv, hφ] at h
  exact h

end Canon
