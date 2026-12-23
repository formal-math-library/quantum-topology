import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidDecomposition
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.HabiroExpansion

/-!
# The parity in `v` of the state sum of a closed braid

In a closed state the falls of a component of highest weight `n` and the quadratic exponent have
together the parity of `n` times the total fall. As the exponent at a component plus its total
fall is odd, the state sum at the weights `n` changes by `(-1) ^ (∑ n_j)` when `v` becomes `-v`.

## Main results

* `Canon.BraidWord.negateVariable_sum_expansionCoeff`
-/

noncomputable section

open Finset LaurentPolynomial

namespace Canon

variable {R : Type*} [CommRing R]

/-- The sign `(-1) ^ z` in a ring. -/
private abbrev ringSign (R : Type*) [CommRing R] (z : ℤ) : R := ((Int.negOnePow z : ℤ) : R)

private lemma sign_add (a b : ℤ) : ringSign R (a + b) = ringSign R a * ringSign R b := by
  rw [ringSign, ringSign, ringSign, Int.negOnePow_add, Units.val_mul, Int.cast_mul]

private lemma sign_congr {a b : ℤ} (h : Even (a - b)) : ringSign R a = ringSign R b := by
  rw [ringSign, ringSign, (Int.negOnePow_eq_iff a b).2 h]

private lemma sign_natCast (a : ℕ) : ringSign R ((a : ℤ)) = (-1 : R) ^ a := by
  rw [ringSign, Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val]
  push_cast
  rfl

lemma val_neg_zpow (v : Rˣ) (e : ℤ) :
    (((-v) ^ e : Rˣ) : R) = ringSign R e * ((v ^ e : Rˣ) : R) := by
  rw [ringSign]
  rcases Int.even_or_odd e with h | h
  · rw [h.neg_zpow, Int.negOnePow_even e h]
    simp
  · rw [Odd.neg_zpow h, Int.negOnePow_odd e h]
    simp

lemma qBrace_neg_unit (v : Rˣ) (x : ℤ) : qBrace (-v) x = ringSign R x * qBrace v x := by
  rw [qBrace, qBrace, val_neg_zpow, val_neg_zpow, ringSign, ringSign, Int.negOnePow_neg]
  ring

lemma qBraceProd_neg_unit (v : Rˣ) (x : ℤ) (k : ℕ) :
    qBraceProd (-v) x k = ringSign R ((k : ℤ) * x - (k.choose 2 : ℕ)) * qBraceProd v x k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qBraceProd_succ, qBraceProd_succ, qBrace_neg_unit, ih, Nat.choose_succ_succ,
      Nat.choose_one_right]
    push_cast
    rw [show ((k : ℤ) + 1) * x - (k + (k.choose (Nat.succ 1) : ℕ)) =
      (k : ℤ) * x - (k.choose 2 : ℕ) + (x - k) by push_cast; ring, sign_add]
    ring

lemma qChoose_neg_unit (v : Rˣ) (x : ℤ) (k : ℕ) :
    qChoose (-v) x k = ringSign R ((k : ℤ) * (x + 1)) * qChoose v x k := by
  unfold qChoose
  split_ifs with h
  · lift x to ℕ using h
    have hsign : (-1 : R) ^ (k * (x + k)) = ringSign R ((k : ℤ) * ((x : ℤ) + 1)) := by
      rw [← sign_natCast]
      refine sign_congr ?_
      obtain ⟨r, hr⟩ := Int.even_mul_succ_self ((k : ℤ) - 1)
      exact ⟨r, by push_cast; linear_combination hr⟩
    rw [Int.toNat_natCast, qBinom_neg, hsign]
  · have hsign : (-1 : R) ^ (k * (((k : ℤ) - x - 1).toNat + k)) =
        ringSign R ((k : ℤ) * (x + 1)) := by
      rw [← sign_natCast]
      refine sign_congr ⟨(k : ℤ) * ((k : ℤ) - x - 1), ?_⟩
      rw [Nat.cast_mul, Nat.cast_add, Int.toNat_of_nonneg (by omega)]
      ring
    rw [qBinom_neg, hsign]
    ring

lemma fallFactor_neg_unit (v : Rˣ) (N a : ℤ) (k : ℕ) :
    fallFactor (-v) N a k =
      ringSign R ((k : ℤ) * (N - 1) + (k.choose 2 : ℕ)) * fallFactor v N a k := by
  rw [fallFactor, fallFactor, qChoose_neg_unit, qBraceProd_neg_unit,
    sign_congr (a := (k : ℤ) * (N - 1) + (k.choose 2 : ℕ))
      (b := (k : ℤ) * (a + 1) + ((k : ℤ) * (N - 1 - a + k) - (k.choose 2 : ℕ))), sign_add]
  · ring
  · obtain ⟨r, hr⟩ := Int.even_mul_succ_self (k : ℤ)
    exact ⟨(k.choose 2 : ℕ) - r, by linear_combination -hr⟩

namespace BraidWord

open BraidGroup Equiv

variable {m : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

/-- The quadratic exponent and the falls of all components at `-v`. -/
lemma constExp_mul_prod_fallProd_neg (v : Rˣ) (n : C → ℤ) :
    ∀ (w : BraidWord m) (k : Fin w.length → ℕ) (c : Fin m → C) (o x : Fin m → ℤ),
      (((-v) ^ constExp w k o : Rˣ) : R) * ∏ j, fallProd (-v) j (n j) w k c x =
        ringSign R (∑ j, (n j - 1) * (fallTotal j w k c : ℤ)) *
          (((v ^ constExp w k o : Rˣ) : R) * ∏ j, fallProd v j (n j) w k c x)
  | [], _, _, _, _ => by simp [constExp, fallProd, fallTotal]
  | l :: w, k, c, o, x => by
    have ih := constExp_mul_prod_fallProd_neg v n w (fun i => k i.succ) (c ∘ letterSwap l)
      (stepLabels l (k 0) o) (stepLabels l (k 0) x)
    have hfall : ∀ u : Rˣ, ∏ j, fallProd u j (n j) (l :: w) k c x =
        fallFactor u (n (c (upperPos l))) (x (upperPos l)) (k 0) *
          ∏ j, fallProd u j (n j) w (fun i => k i.succ) (c ∘ letterSwap l)
            (stepLabels l (k 0) x) := fun u => by
      simp only [fallProd, prod_mul_distrib, prod_ite_eq, mem_univ, if_true]
    have hsum : ∑ j, (n j - 1) * (fallTotal j (l :: w) k c : ℤ) =
        (n (c (upperPos l)) - 1) * (k 0 : ℤ) +
          ∑ j, (n j - 1) * (fallTotal j w (fun i => k i.succ) (c ∘ letterSwap l) : ℤ) := by
      simp only [fallTotal, Nat.cast_add, apply_ite (Nat.cast : ℕ → ℤ), Nat.cast_zero, mul_add,
        mul_ite, mul_zero, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
    rw [hfall, hfall, hsum, sign_add, fallFactor_neg_unit]
    simp only [constExp]
    set d := letterSign l *
      (2 * (upperOffset l (k 0) o * lowerOffset l (k 0) o) + ((k 0).choose 2 : ℕ))
    rw [zpow_add, zpow_add, Units.val_mul, Units.val_mul, val_neg_zpow v d]
    have hd : ringSign R d *
          ringSign R ((k 0 : ℤ) * (n (c (upperPos l)) - 1) + ((k 0).choose 2 : ℕ)) =
        ringSign R ((n (c (upperPos l)) - 1) * (k 0 : ℤ)) := by
      rw [← sign_add]
      refine sign_congr ?_
      obtain ⟨i, b⟩ := l
      cases b
      · exact ⟨-(upperOffset (i, false) (k 0) o * lowerOffset (i, false) (k 0) o),
          by simp only [d, letterSign, Bool.false_eq_true, if_false]; ring⟩
      · exact ⟨upperOffset (i, true) (k 0) o * lowerOffset (i, true) (k 0) o +
          ((k 0).choose 2 : ℕ), by simp only [d, letterSign, if_true]; ring⟩
    linear_combination
      (ringSign R d * ringSign R ((k 0 : ℤ) * (n (c (upperPos l)) - 1) + ((k 0).choose 2 : ℕ)) *
        ((v ^ d : Rˣ) : R) * fallFactor v (n (c (upperPos l))) (x (upperPos l)) (k 0)) * ih +
      (ringSign R (∑ j, (n j - 1) * (fallTotal j w (fun i => k i.succ) (c ∘ letterSwap l) : ℤ)) *
        ((v ^ d : Rˣ) : R) * fallFactor v (n (c (upperPos l))) (x (upperPos l)) (k 0) *
        (((v ^ constExp w (fun i => k i.succ) (stepLabels l (k 0) o) : Rˣ) : R) *
          ∏ j, fallProd v j (n j) w (fun i => k i.succ) (c ∘ letterSwap l)
            (stepLabels l (k 0) x))) * hd

variable {w : BraidWord m} {c : Fin m → C} {b : C → Fin m}
  (hc : ∀ p q, c p = c q ↔ (toPerm (ofWord w)).SameCycle p q)
  (hb : ∀ j, c (b j) = j) (hlink : ∀ X, linkForm w c X = 0)
include hc hb hlink

/-- The closed states with given steps at `-v`. -/
lemma stepCoeff_mul_prod_componentSum_neg (v : Rˣ) (k : Fin w.length → ℕ) (n : C → ℕ) :
    stepCoeff w b (-v) k * ∏ j, componentSum w c b (-v) j k (n j) =
      (-1) ^ (∑ j, n j) * (stepCoeff w b v k * ∏ j, componentSum w c b v j k (n j)) := by
  classical
  by_cases ho : afterLabels w k (closedOffset w b k) = closedOffset w b k
  swap
  · simp [stepCoeff, ho]
  simp only [componentSum_eq_sum, prod_univ_sum, mul_sum, componentTerm, add_zero,
    prod_mul_distrib, MelvinMorton.prod_val_zpow]
  refine sum_congr rfl fun a _ => ?_
  rw [stepCoeff, stepCoeff, if_pos ho, if_pos ho]
  set o := closedOffset w b k
  set E := ∑ j, (((n j + 1 : ℕ) : ℤ) - 1 - 2 * (a j : ℤ)) * componentExp w c b j k
  have hfall : ∀ (u : Rˣ),
      ∏ j, fallProd u j ((n j + 1 : ℕ) : ℤ) w k c (fun p => (a j : ℤ) + o p) =
        ∏ j, fallProd u j ((n j + 1 : ℕ) : ℤ) w k c ((fun j => (a j : ℤ)) ∘ c + o) := fun u =>
    prod_congr rfl fun j _ => by
      rw [fallProd_eq, ← fallProd_eq u j _ (fun _ => (a j : ℤ))]
      rfl
  have h := constExp_mul_prod_fallProd_neg v (fun j => ((n j + 1 : ℕ) : ℤ)) w k c o
    ((fun j => (a j : ℤ)) ∘ c + o)
  have hS : ringSign R (∑ j, (((n j + 1 : ℕ) : ℤ) - 1) * (fallTotal j w k c : ℤ)) *
      (ringSign R (2 * ∑ p, o p) * ringSign R E) = (-1) ^ (∑ j, n j) := by
    rw [← sign_add, ← sign_add, ← sign_natCast]
    refine sign_congr ?_
    have hodd : ∀ j, ∃ r, componentExp w c b j k + (fallTotal j w k c : ℤ) = 2 * r + 1 :=
        fun j => by
      obtain ⟨r, hr⟩ := odd_componentExp_add hc hb hlink ho j
      rw [card_bind_stepLevels_falls] at hr
      exact ⟨r, hr⟩
    choose r hr using hodd
    refine ⟨∑ p, o p + ∑ j, ((n j : ℤ) * r j - (a j : ℤ) * componentExp w c b j k), ?_⟩
    rw [Nat.cast_sum, show ∑ p, o p + ∑ j, ((n j : ℤ) * r j - (a j : ℤ) * componentExp w c b j k) +
      (∑ p, o p + ∑ j, ((n j : ℤ) * r j - (a j : ℤ) * componentExp w c b j k)) = 2 * ∑ p, o p +
        ∑ j, 2 * ((n j : ℤ) * r j - (a j : ℤ) * componentExp w c b j k) by rw [← mul_sum]; ring,
      show ∀ x y z t : ℤ, x + (y + z) - t = y + (x + z - t) by intros; ring]
    simp only [E, ← sum_add_distrib, ← sum_sub_distrib]
    refine congrArg (2 * ∑ p, o p + ·) (sum_congr rfl fun j _ => ?_)
    push_cast
    linear_combination (n j : ℤ) * hr j
  rw [hfall, hfall, zpow_add, zpow_add, Units.val_mul, Units.val_mul,
    val_neg_zpow v (2 * ∑ p, o p), val_neg_zpow v E]
  linear_combination ((-1 : R) ^ negSteps w k * ringSign R (2 * ∑ p, o p) * ringSign R E *
      ((v ^ (2 * ∑ p, o p) : Rˣ) : R) * ((v ^ E : Rˣ) : R)) * h +
    ((-1 : R) ^ negSteps w k * ((v ^ (2 * ∑ p, o p) : Rˣ) : R) * ((v ^ E : Rˣ) : R) *
      (((v ^ constExp w k o : Rˣ) : R) *
        ∏ j, fallProd v j ((n j + 1 : ℕ) : ℤ) w k c ((fun j => (a j : ℤ)) ∘ c + o))) * hS

/-- The expansion at the weights `n` has the parity of `∑ n_j` in `v`. -/
theorem negateVariable_sum_expansionCoeff (n : C → ℕ) :
    negateVariable (∑ p ∈ Fintype.piFinset fun j => range (n j + 1),
        expansionCoeff w c b (isUnit_T (R := ℤ) 1).unit p *
          ∏ j, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p j) (n j)) =
      (-1) ^ (∑ j, n j) * ∑ p ∈ Fintype.piFinset fun j => range (n j + 1),
        expansionCoeff w c b (isUnit_T (R := ℤ) 1).unit p *
          ∏ j, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p j) (n j) := by
  have hmap : ∀ p, negateVariable (expansionCoeff w c b (isUnit_T (R := ℤ) 1).unit p) =
      expansionCoeff w c b (-(isUnit_T (R := ℤ) 1).unit) p := by
    intro p
    have heval : ∀ f : ℤ[T;T⁻¹],
        negateVariable (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 1).unit f) =
          eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) 1).unit) f := fun f => by
      rw [eval_unit_T, negateVariable]
      induction f using LaurentPolynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | C_mul_T k a => simp
    simp only [expansionCoeff, map_sum, map_mul, map_prod, heval, stepCoeff,
      apply_ite negateVariable, map_zero, map_pow, map_neg, map_one]
    refine sum_congr rfl fun k _ => ?_
    rw [← MonoidHom.coe_coe negateVariable, ← Units.coe_map, map_zpow, map_negateVariable]
  rw [map_sum]
  simp only [map_mul, hmap, map_prod, map_cyclotomicBasis, map_negateVariable]
  rw [← sum_stepCoeff_mul_prod_componentSum _ hc hb hlink n,
    ← sum_stepCoeff_mul_prod_componentSum _ hc hb hlink n, mul_sum]
  exact sum_congr rfl fun k _ => stepCoeff_mul_prod_componentSum_neg hc hb hlink _ k n

end BraidWord

end Canon

end
