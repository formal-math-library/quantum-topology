/-
Tests for the operator of a coloured loop and the twist expansion of the Hopf link.
-/
import Canon.Lemmas.Checks.TuraevViro.AdmissibleWeights
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Published3.TuraevViro.LoopOperator
import Canon.TuraevViro.Coefficient.Sanity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Tests of the loop operator

* A loop of colour `0` does nothing.
* On a circle of colour `b` a parallel loop of colour `p` acts by the fusion rule: the sum of the
  circles whose colours are admissible with `b` and `p`.
* On the theta graph with the colours `1, 1, 0` a loop of colour `1` gives two terms, with the
  coefficients `1` and `-1/[2]`; evaluated in the plane, such a loop is the factor `-[2]`.
* With the twist `(-1)^e A^(e(e+2))` the twist expansion of the Hopf link is `±[(a+1)(p+1)]`.
-/

namespace Published3.LoopOperatorSanity

open QuantumGroup TuraevViro Checks.TuraevViroWeights CoefficientSanity

variable {K : Type*} [Field K]

/-- An admissible triple with a colour `0`. -/
theorem admissible_zero {r b c : ℕ} : Admissible r b 0 c ↔ b = c ∧ b + 2 ≤ r := by
  unfold Admissible
  constructor
  · rintro ⟨h1, -, -, h4, h5, -, -, -⟩
    omega
  · rintro ⟨rfl, h⟩
    exact ⟨h, by omega, h, by omega, by omega, by omega, ⟨b, by omega⟩, by omega⟩

theorem admissible_zero_left {r b c : ℕ} : Admissible r 0 b c ↔ b = c ∧ b + 2 ≤ r := by
  unfold Admissible
  constructor
  · rintro ⟨-, h2, -, h4, -, h6, -, -⟩
    omega
  · rintro ⟨rfl, h⟩
    exact ⟨by omega, h, h, by omega, by omega, by omega, ⟨b, by omega⟩, by omega⟩

theorem admissible_rotate {r a b c : ℕ} (h : Admissible r a b c) : Admissible r b c a := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h2, h3, h1, by omega, by omega, by omega, by rwa [show b + c + a = a + b + c by omega],
    by omega⟩

/-- The quantum dimension as a trihedral coefficient. -/
theorem theta_zero_left {A : Kˣ} {r d : ℕ} (hA : QIntNeZero (K := K) (A ^ 2) r) (hd : d + 2 ≤ r) :
    theta A 0 d d = (-1) ^ d * qInt (A ^ 2) (d + 1) := by
  rw [theta_rotate, theta_loop A d (hA.qFactorial_ne_zero (by omega))]

/-- A loop of colour `0` does nothing. -/
theorem loopOperator_zero :
    ∀ {r : ℕ} {A : Kˣ}, (∀ n : ℕ, 0 < n → n < r → qInt (A ^ 2) (n : ℤ) ≠ (0 : K)) →
      ∀ (j : Fin 3) (f : (Fin 3 → ℕ) → K) (x : Fin 3 → ℕ),
        Admissible r (x j) (x (j + 1)) (x (j + 2)) → loopOperator r A j 0 f x = f x := by
  intro r A hA j f x hx
  have hA' : QIntNeZero (K := K) (A ^ 2) r := hA
  have h1 : x (j + 1) + 2 ≤ r := hx.2.1
  have h2 : x (j + 2) + 2 ≤ r := hx.2.2.1
  rw [loopOperator, Finset.sum_eq_single (x (j + 1)), Finset.sum_eq_single (x (j + 2)),
    if_pos ⟨hx, admissible_zero.2 ⟨rfl, h1⟩, admissible_zero.2 ⟨rfl, h2⟩⟩,
    Function.update_eq_self, Function.update_eq_self]
  · have e1 := theta_zero_left hA' h1
    have e2 := theta_zero_left hA' h2
    have n1 := theta_ne_zero hA' (admissible_zero_left.2 ⟨rfl, h1⟩)
    have n2 := theta_ne_zero hA' (admissible_zero_left.2 ⟨rfl, h2⟩)
    rw [tet_zero_colour hA hx, div_self (theta_ne_zero hA' hx), ← e1, ← e2, theta_comm A _ 0,
      theta_comm A _ 0, div_self (mul_ne_zero n1 n2)]
    simp
  · intro c _ hc
    exact if_neg fun h => hc (admissible_zero.1 h.2.2).1.symm
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h
  · intro b _ hb
    exact Finset.sum_eq_zero fun c _ => if_neg fun h => hb (admissible_zero.1 h.2.1).1.symm
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

/-- If the edge `j` has the colour `0`, the graph is a circle, and a parallel loop acts on it by the
fusion rule. -/
theorem loopOperator_circle :
    ∀ {r : ℕ} {A : Kˣ}, (∀ n : ℕ, 0 < n → n < r → qInt (A ^ 2) (n : ℤ) ≠ (0 : K)) →
      ∀ (j : Fin 3) (p b : ℕ) (f : (Fin 3 → ℕ) → K),
        loopOperator r A j p f (Function.update (fun _ => b) j 0) =
          ∑ d ∈ Finset.range r with Admissible r b p d, f (Function.update (fun _ => d) j 0) := by
  intro r A hA j p b f
  have hA' : QIntNeZero (K := K) (A ^ 2) r := hA
  have hj1 : j + 1 ≠ j := by revert j; decide
  have hj2 : j + 2 ≠ j := by revert j; decide
  have hcover : ∀ k : Fin 3, k = j ∨ k = j + 1 ∨ k = j + 2 := by revert j; decide
  have hj12 : j + 1 ≠ j + 2 := by revert j; decide
  rw [loopOperator, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Function.update_self, Function.update_of_ne hj1, Function.update_of_ne hj2]
  rw [Finset.sum_eq_single d]
  · by_cases h : Admissible r b p d
    · have hd' : d + 2 ≤ r := h.2.2.1
      rw [if_pos ⟨admissible_zero_left.2 ⟨rfl, hd'⟩, h, h⟩, if_pos h]
      have e1 := theta_zero_left hA' hd'
      have n1 := theta_ne_zero hA' (admissible_zero_left.2 ⟨rfl, hd'⟩)
      have n2 := theta_ne_zero hA' h
      have e2 : tet A 0 b b p d d = theta A b p d := by
        rw [tet_flip, tet_zero_colour hA (i := p) (j := d) (k := b)
          (admissible_rotate h), theta_rotate, theta_rotate]
      have e3 : Function.update (Function.update (Function.update (fun _ => b) j 0) (j + 1) d)
          (j + 2) d = Function.update (fun _ => d) j 0 := by
        funext k
        rcases hcover k with rfl | rfl | rfl
        · rw [Function.update_of_ne hj2.symm, Function.update_of_ne hj1.symm, Function.update_self,
            Function.update_self]
        · rw [Function.update_of_ne hj12, Function.update_self, Function.update_of_ne hj1]
        · rw [Function.update_self, Function.update_of_ne hj2]
      rw [e2, e3, ← e1]
      field_simp
    · rw [if_neg fun h' => h h'.2.1, if_neg h]
  · intro c _ hc
    exact if_neg fun h => hc (admissible_zero_left.1 h.1).1.symm
  · intro h
    exact absurd hd h

/-- On the theta graph with the colours `1, 1, 0`, a loop of colour `1` between the last two edges
gives two terms, here at the level `4` and `A = 2`, where `[2] = 17/4`. -/
theorem loopOperator_one : ∀ f : (Fin 3 → ℕ) → ℚ,
    loopOperator 4 (Units.mk0 (2 : ℚ) two_ne_zero) 0 1 f ![1, 1, 0] =
      f ![1, 2, 1] - 4 / 17 * f ![1, 0, 1] := by
  intro f
  have u1 : Function.update (Function.update ![1, 1, 0] (1 : Fin 3) 0) 2 1 = ![1, 0, 1] := by
    decide
  have u2 : Function.update (Function.update ![1, 1, 0] (1 : Fin 3) 2) 2 1 = ![1, 2, 1] := by
    decide
  have h : ∀ b ∈ Finset.range 4, ∀ c ∈ Finset.range 4, Admissible 4 1 b c ∧ Admissible 4 1 1 b ∧
      Admissible 4 0 1 c ↔ (b = 0 ∨ b = 2) ∧ c = 1 := by decide
  simp only [loopOperator, Matrix.cons_val, Fin.isValue, zero_add]
  rw [Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc =>
    if_congr (h b hb c hc) rfl rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [u1, u2]
  simp [theta, tet, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
    Units.val_zpow_eq_zpow_val, Fin.prod_univ_succ]
  norm_num [show Int.sign 2 = 1 from rfl, show Int.sign 3 = 1 from rfl]
  ring

/-- The loop bounds a disc in the plane: if the graphs are evaluated there, a loop of colour `1`
multiplies by its value `-[2]`, here on the graph with the colours `1, 2, 1`. -/
theorem loopOperator_theta :
    loopOperator 6 (Units.mk0 (2 : ℚ) two_ne_zero) 0 1
        (fun x => theta (Units.mk0 (2 : ℚ) two_ne_zero) (x 0) (x 1) (x 2)) ![1, 2, 1] =
      -17 / 4 * theta (Units.mk0 (2 : ℚ) two_ne_zero) 1 2 1 := by
  have h : ∀ b ∈ Finset.range 6, ∀ c ∈ Finset.range 6, Admissible 6 1 b c ∧ Admissible 6 2 1 b ∧
      Admissible 6 1 1 c ↔ (b = 1 ∧ c = 0 ∨ b = 1 ∧ c = 2 ∨ b = 3 ∧ c = 2) := by decide
  simp only [loopOperator, Matrix.cons_val, Fin.isValue, zero_add]
  rw [Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc =>
    if_congr (h b hb c hc) rfl rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have u1 : ∀ b c : ℕ, Function.update (Function.update ![1, 2, 1] (1 : Fin 3) b) 2 c =
      ![1, b, c] := fun b c => by
    funext k; fin_cases k <;> rfl
  norm_num [u1]
  simp [theta, tet, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
    Units.val_zpow_eq_zpow_val, Fin.prod_univ_succ]
  norm_num [show Int.sign 2 = 1 from rfl, show Int.sign 3 = 1 from rfl,
    show Int.sign 4 = 1 from rfl]

/-- The Hopf link with an uncoloured component is a loop. -/
theorem hopfTwistSum_zero : ∀ {r a : ℕ} (A : Kˣ) (t : ℕ → K), t 0 = 1 → t a ≠ 0 → a + 2 ≤ r →
    hopfTwistSum r A t a 0 = (-1) ^ a * qInt (A ^ 2) (a + 1) := by
  intro r a A t h0 ha har
  rw [hopfTwistSum, Finset.sum_filter, Finset.sum_eq_single a,
    if_pos (admissible_zero.2 ⟨rfl, har⟩), h0, mul_one, div_self ha, mul_one]
  · intro c _ hc
    exact if_neg fun h => hc (admissible_zero.1 h).1.symm
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

/-- The two components of the Hopf link may be exchanged. -/
theorem hopfTwistSum_comm (r : ℕ) (A : Kˣ) (t : ℕ → K) (a p : ℕ) :
    hopfTwistSum r A t a p = hopfTwistSum r A t p a := by
  unfold hopfTwistSum
  refine Finset.sum_congr (Finset.filter_congr fun e _ => ?_) fun e _ => by rw [mul_comm (t a)]
  unfold Admissible
  rw [add_comm a p]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ <;>
    exact ⟨h2, h1, h3, h4, by omega, by omega, h7, h8⟩

/-- The signs of one term cancel. -/
theorem sign_term {s t u q x y z w : K} (hs : s * s = 1) (ht : t * t = 1)
    (hu : u * u = 1) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) :
    s * q * (s * x / (t * y * (u * z))) = q * x * w * (t * u / (y * z * w)) := by
  have ht0 : t ≠ 0 := left_ne_zero_of_mul_eq_one ht
  have hu0 : u ≠ 0 := left_ne_zero_of_mul_eq_one hu
  field_simp
  linear_combination q * x * hs - q * x * ht - q * x * (t * t) * hu

/-- With the twists `(-1)^e A^(e(e+2))` the sum telescopes. -/
theorem sum_twist (A : Kˣ) (d m : ℕ) :
    ((A ^ 2 : Kˣ) - ((A ^ 2)⁻¹ : Kˣ) : K) *
        ∑ k ∈ Finset.range m, qInt (A ^ 2) ((d + 2 * k : ℕ) + 1) *
          (A : K) ^ ((d + 2 * k) * (d + 2 * k + 2)) * (A : K) ^ 2 =
      (A : K) ^ ((d + 2 * m) ^ 2) - (A : K) ^ (d ^ 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, ← mul_assoc, ← mul_assoc, sub_inv_mul_qInt]
    have h1 : (((A ^ 2) ^ (((d + 2 * m : ℕ) : ℤ) + 1) : Kˣ) : K) =
        (A : K) ^ (2 * (d + 2 * m) + 2) := by
      rw [← Units.val_pow_eq_pow_val]
      refine congrArg Units.val ?_
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul]
      exact congrArg _ (by push_cast; ring)
    have h2 : (((A ^ 2) ^ (-(((d + 2 * m : ℕ) : ℤ) + 1)) : Kˣ) : K) *
        (A : K) ^ (2 * (d + 2 * m) + 2) = 1 := by
      rw [← h1, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
    have e1 : (A : K) ^ ((d + 2 * (m + 1)) ^ 2) =
        (A : K) ^ (2 * (d + 2 * m) + 2) * (A : K) ^ ((d + 2 * m) * (d + 2 * m + 2)) *
          (A : K) ^ 2 := by
      rw [← pow_add, ← pow_add]
      congr 1
      ring
    have e2 : (A : K) ^ ((d + 2 * m) * (d + 2 * m + 2)) * (A : K) ^ 2 =
        (A : K) ^ ((d + 2 * m) ^ 2) * (A : K) ^ (2 * (d + 2 * m) + 2) := by
      rw [← pow_add, ← pow_add]
      congr 1
      ring
    rw [h1, e1]
    linear_combination (- (A : K) ^ ((d + 2 * m) ^ 2)) * h2 -
      (((A ^ 2) ^ (-(((d + 2 * m : ℕ) : ℤ) + 1)) : Kˣ) : K) * e2

/-- For the twists of the category the sum is `±[(a+1)(p+1)]`, the entry of the `S`-matrix, also
where the level cuts the sum off. -/
theorem hopfTwistSum_twist : ∀ {r : ℕ} {A : Kˣ}, A ^ (4 * r) = 1 → A ^ 4 ≠ 1 →
    ∀ a p : ℕ, a + 2 ≤ r → p + 2 ≤ r →
      hopfTwistSum r A (fun e => (-1) ^ e * (A : K) ^ (e * (e + 2))) a p =
        (-1) ^ (a + p) * qInt (A ^ 2) ((a + 1) * (p + 1)) := by
  intro r A hr h4
  have key : ∀ a p : ℕ, a + 2 ≤ r → p ≤ a →
      hopfTwistSum r A (fun e => (-1) ^ e * (A : K) ^ (e * (e + 2))) a p =
        (-1) ^ (a + p) * qInt (A ^ 2) ((a + 1) * (p + 1)) := by
    intro a p ha hp
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ha
    have hne : ((A ^ 2 : Kˣ) - ((A ^ 2)⁻¹ : Kˣ) : K) ≠ 0 := by
      intro h
      refine h4 ?_
      have h' := sub_eq_zero.1 h
      have h'' : A ^ 2 = (A ^ 2)⁻¹ := Units.ext h'
      calc A ^ 4 = A ^ 2 * A ^ 2 := by rw [← pow_add]
        _ = 1 := by nth_rewrite 1 [h'']; exact inv_mul_cancel _
    have hsum : hopfTwistSum (p + d + 2 + s) A (fun e => (-1) ^ e * (A : K) ^ (e * (e + 2)))
          (p + d) p =
        ∑ k ∈ Finset.range (min p s + 1),
          (-1) ^ (d + 2 * k) * qInt (A ^ 2) ((d + 2 * k : ℕ) + 1) *
            ((-1) ^ (d + 2 * k) * (A : K) ^ ((d + 2 * k) * (d + 2 * k + 2)) /
              ((-1) ^ (p + d) * (A : K) ^ ((p + d) * (p + d + 2)) *
                ((-1) ^ p * (A : K) ^ (p * (p + 2))))) := by
      symm
      refine Finset.sum_bij (fun k _ => d + 2 * k) (fun k hk => ?_) (fun k _ l _ h => by omega)
        (fun e he => ?_) fun k _ => rfl
      · simp only [Finset.mem_range, Finset.mem_filter, Admissible, Nat.even_iff] at hk ⊢
        omega
      · simp only [Finset.mem_range, Finset.mem_filter, Admissible, Nat.even_iff] at he
        exact ⟨(e - d) / 2, Finset.mem_range.2 (by omega), by omega⟩
    have ha0 : (A : K) ≠ 0 := A.ne_zero
    have hs1 : ∀ n : ℕ, ((-1 : K) ^ n) * (-1) ^ n = 1 := fun n => by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have htel := sum_twist (K := K) A d (min p s + 1)
    have hend : (A : K) ^ ((d + 2 * (min p s + 1)) ^ 2) = (A : K) ^ ((d + 2 * p + 2) ^ 2) := by
      rcases le_total p s with h | h
      · rw [min_eq_left h]
        ring_nf
      · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [min_eq_right h, show (d + 2 * (s + u) + 2) ^ 2 =
          (d + 2 * (s + 1)) ^ 2 + 4 * (s + u + d + 2 + s) * u by ring, pow_add, pow_mul,
          ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val _ (4 * _), hr, Units.val_one,
          one_pow, mul_one]
    have hN : (((A ^ 2) ^ ((((p + d : ℕ) : ℤ) + 1) * ((p : ℤ) + 1)) : Kˣ) : K) =
        (A : K) ^ (2 * ((p + d + 1) * (p + 1))) := by
      rw [← Units.val_pow_eq_pow_val]
      refine congrArg Units.val ?_
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul]
      exact congrArg _ (by push_cast; ring)
    have hN' : (((A ^ 2) ^ (-((((p + d : ℕ) : ℤ) + 1) * ((p : ℤ) + 1))) : Kˣ) : K) *
        (A : K) ^ (2 * ((p + d + 1) * (p + 1))) = 1 := by
      rw [← hN, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
    have hterm : ∀ k ∈ Finset.range (min p s + 1),
        (-1) ^ (d + 2 * k) * qInt (A ^ 2) ((d + 2 * k : ℕ) + 1) *
          ((-1) ^ (d + 2 * k) * (A : K) ^ ((d + 2 * k) * (d + 2 * k + 2)) /
            ((-1) ^ (p + d) * (A : K) ^ ((p + d) * (p + d + 2)) *
              ((-1) ^ p * (A : K) ^ (p * (p + 2))))) =
        (qInt (A ^ 2) ((d + 2 * k : ℕ) + 1) * (A : K) ^ ((d + 2 * k) * (d + 2 * k + 2)) *
          (A : K) ^ 2) * ((-1) ^ (p + d) * (-1) ^ p /
            ((A : K) ^ ((p + d) * (p + d + 2)) * (A : K) ^ (p * (p + 2)) * (A : K) ^ 2)) :=
      fun k _ => sign_term (hs1 _) (hs1 _) (hs1 _) (pow_ne_zero _ ha0) (pow_ne_zero _ ha0)
        (pow_ne_zero _ ha0)
    have hE : (A : K) ^ ((p + d) * (p + d + 2)) * (A : K) ^ (p * (p + 2)) * (A : K) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ ha0)) (pow_ne_zero _ ha0)
    have hE1 : (A : K) ^ ((d + 2 * p + 2) ^ 2) = (A : K) ^ (2 * ((p + d + 1) * (p + 1))) *
        ((A : K) ^ ((p + d) * (p + d + 2)) * (A : K) ^ (p * (p + 2)) * (A : K) ^ 2) := by
      simp only [← pow_add]
      exact congrArg _ (by ring)
    have hE2 : (A : K) ^ (d ^ 2) * (A : K) ^ (2 * ((p + d + 1) * (p + 1))) =
        (A : K) ^ ((p + d) * (p + d + 2)) * (A : K) ^ (p * (p + 2)) * (A : K) ^ 2 := by
      simp only [← pow_add]
      exact congrArg _ (by ring)
    refine mul_left_cancel₀ hne ?_
    rw [hsum, Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← mul_assoc, htel, hend, hE1,
      mul_left_comm _ ((-1 : K) ^ (p + d + p)), sub_inv_mul_qInt, hN, pow_add (-1 : K) (p + d) p,
      mul_div_assoc', div_eq_iff hE]
    linear_combination (-1 : K) ^ (p + d) * (-1) ^ p * ((A : K) ^ (d ^ 2) * hN' -
      (((A ^ 2) ^ (-((((p + d : ℕ) : ℤ) + 1) * ((p : ℤ) + 1))) : Kˣ) : K) * hE2)
  intro a p ha hp
  rcases le_total p a with h | h
  · exact key a p ha h
  · rw [hopfTwistSum_comm, key p a hp h, add_comm p a, mul_comm ((p : ℤ) + 1)]

end Published3.LoopOperatorSanity
