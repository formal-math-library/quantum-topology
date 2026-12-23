import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Iterated q-commutators

The quantum Serre element is the `r`-th iterate of a twisted commutator. The main result,
`qCommIter_add`, is that it is additive on sums of suitably q-commuting pairs; this is what makes
the comultiplication of a quantum group compatible with the quantum Serre relations.
-/

namespace Canon

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B] (p : kˣ) (a : ℤ)

/-- The iterated twisted commutator `u₀ = y`, `uₘ₊₁ = x uₘ - p ^ (a + 2 m) uₘ x`. -/
def qCommIter (x y : B) : ℕ → B
  | 0 => y
  | m + 1 => x * qCommIter x y m - ((p ^ (a + 2 * m) : kˣ) : k) • (qCommIter x y m * x)

@[simp] lemma qCommIter_zero (x y : B) : qCommIter p a x y 0 = y := rfl

lemma qCommIter_succ (x y : B) (m : ℕ) : qCommIter p a x y (m + 1) =
    x * qCommIter p a x y m - ((p ^ (a + 2 * m) : kˣ) : k) • (qCommIter p a x y m * x) := rfl

/-- The expansion of the iterated commutator. -/
lemma qCommIter_eq_sum (x y : B) : ∀ m : ℕ, qCommIter p a x y m =
    ∑ s ∈ Finset.range (m + 1),
      ((-1 : k) ^ s * ((p ^ ((s : ℤ) * (a + m - 1)) : kˣ) : k) * qBinom p m s) •
        (x ^ (m - s) * y * x ^ s)
  | 0 => by simp
  | m + 1 => by
    let c : ℕ → ℕ → k := fun m s =>
      (-1 : k) ^ s * ((p ^ ((s : ℤ) * (a + m - 1)) : kˣ) : k) * qBinom p m s
    let T : ℕ → B := fun s => x ^ (m + 1 - s) * y * x ^ s
    have hc : ∀ s, c (m + 1) (s + 1) =
        c m (s + 1) - ((p ^ (a + 2 * m) : kˣ) : k) * c m s := by
      intro s
      have e₁ : p ^ (((s + 1 : ℕ) : ℤ) * (a + ((m + 1 : ℕ) : ℤ) - 1)) * p ^ (-((s : ℤ) + 1)) =
          p ^ (((s + 1 : ℕ) : ℤ) * (a + m - 1)) := by
        rw [← zpow_add]; congr 1; push_cast; ring
      have e₂ : p ^ (((s + 1 : ℕ) : ℤ) * (a + ((m + 1 : ℕ) : ℤ) - 1)) * p ^ ((m : ℤ) - s) =
          p ^ (a + 2 * m) * p ^ ((s : ℤ) * (a + m - 1)) := by
        rw [← zpow_add, ← zpow_add]; congr 1; push_cast; ring
      replace e₁ := congrArg (Units.val : kˣ → k) e₁
      replace e₂ := congrArg (Units.val : kˣ → k) e₂
      rw [Units.val_mul] at e₁ e₂
      rw [Units.val_mul] at e₂
      simp only [c, qBinom_succ_succ', pow_succ]
      linear_combination ((-1 : k) ^ s * (-1) * qBinom p m (s + 1)) * e₁ +
        ((-1 : k) ^ s * (-1) * qBinom p m s) * e₂
    have ih : qCommIter p a x y m =
        ∑ s ∈ Finset.range (m + 1), c m s • (x ^ (m - s) * y * x ^ s) := qCommIter_eq_sum x y m
    have h₁ : x * qCommIter p a x y m = ∑ s ∈ Finset.range (m + 1), c m s • T s := by
      rw [ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have := Finset.mem_range.1 hs
      simp only [T, mul_smul_comm, show m + 1 - s = m - s + 1 by omega, pow_succ', mul_assoc]
    have h₂ : qCommIter p a x y m * x = ∑ s ∈ Finset.range (m + 1), c m s • T (s + 1) := by
      rw [ih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [T, smul_mul_assoc, Nat.succ_sub_succ, pow_succ, mul_assoc]
    have h₃ : ∑ s ∈ Finset.range (m + 1), c m s • T s =
        ∑ s ∈ Finset.range (m + 1 + 1), c m s • T s := by
      rw [Finset.sum_range_succ _ (m + 1)]
      simp [c, qBinom_eq_zero_of_lt p (Nat.lt_succ_self m)]
    change qCommIter p a x y (m + 1) = ∑ s ∈ Finset.range (m + 1 + 1), c (m + 1) s • T s
    rw [qCommIter_succ, h₁, h₂, h₃, Finset.sum_range_succ' _ (m + 1),
      Finset.sum_range_succ' _ (m + 1), Finset.smul_sum]
    simp only [hc, sub_smul, mul_smul, Finset.sum_sub_distrib]
    simp only [c, pow_zero, Nat.cast_zero, zero_mul, zpow_zero, Units.val_one, qBinom_zero_right,
      mul_one]
    abel

variable {p a} {x₁ x₂ y₁ y₂ : B}

private lemma mul_pow_comm {u : k} (h : x₁ * x₂ = u • (x₂ * x₁)) :
    ∀ n : ℕ, x₁ * x₂ ^ n = u ^ n • (x₂ ^ n * x₁)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ x₂, ← mul_assoc, mul_pow_comm h n, smul_mul_assoc, mul_assoc, h, mul_smul_comm,
      smul_smul, ← mul_assoc, pow_succ u]

private lemma qCommIter_mul_comm₁ (h₁ : x₁ * x₂ = ((p ^ (2 : ℤ) : kˣ) : k) • (x₂ * x₁))
    (h₃ : y₁ * x₂ = ((p ^ a : kˣ) : k) • (x₂ * y₁)) : ∀ m : ℕ,
    qCommIter p a x₁ y₁ m * x₂ =
      ((p ^ (a + 2 * m) : kˣ) : k) • (x₂ * qCommIter p a x₁ y₁ m)
  | 0 => by simpa using h₃
  | m + 1 => by
    have ih := qCommIter_mul_comm₁ h₁ h₃ m
    have e : ((p ^ (a + 2 * m) : kˣ) : k) * ((p ^ (2 : ℤ) : kˣ) : k) =
        ((p ^ (a + 2 * ((m + 1 : ℕ) : ℤ)) : kˣ) : k) := by
      rw [← Units.val_mul, ← zpow_add]; congr 2; push_cast; ring
    rw [qCommIter_succ, sub_mul, smul_mul_assoc, mul_assoc, ih, mul_smul_comm,
      mul_assoc _ x₁ x₂, h₁, mul_smul_comm, ← mul_assoc, h₁, smul_mul_assoc,
      ← mul_assoc (qCommIter p a x₁ y₁ m) x₂ x₁, ih, smul_mul_assoc, mul_sub, mul_smul_comm,
      ← e]
    simp only [smul_sub, smul_smul, mul_assoc]

private lemma mul_qCommIter_comm₂ (h₁ : x₁ * x₂ = ((p ^ (2 : ℤ) : kˣ) : k) • (x₂ * x₁))
    (h₂ : x₁ * y₂ = ((p ^ a : kˣ) : k) • (y₂ * x₁)) : ∀ m : ℕ,
    x₁ * qCommIter p a x₂ y₂ m =
      ((p ^ (a + 2 * m) : kˣ) : k) • (qCommIter p a x₂ y₂ m * x₁)
  | 0 => by simpa using h₂
  | m + 1 => by
    have ih := mul_qCommIter_comm₂ h₁ h₂ m
    have e : ((p ^ (a + 2 * m) : kˣ) : k) * ((p ^ (2 : ℤ) : kˣ) : k) =
        ((p ^ (a + 2 * ((m + 1 : ℕ) : ℤ)) : kˣ) : k) := by
      rw [← Units.val_mul, ← zpow_add]; congr 2; push_cast; ring
    rw [qCommIter_succ, mul_sub, mul_smul_comm, ← mul_assoc, h₁, smul_mul_assoc, mul_assoc x₂, ih,
      mul_smul_comm, ← mul_assoc x₁, ih, smul_mul_assoc, mul_assoc (qCommIter p a x₂ y₂ m) x₁, h₁,
      mul_smul_comm, sub_mul, smul_mul_assoc, ← e]
    simp only [smul_sub, smul_smul, mul_assoc]
    module

variable (p a) in
/-- The coefficient of the mixed term of degree `t` in the `m`-th iterate on a sum. -/
private def mixedCoeff (m t : ℕ) : k :=
  ((p ^ ((t : ℤ) * ((m : ℤ) - t)) : kˣ) : k) * qBinom p m t *
    ∏ l ∈ Finset.Ico t m, (1 - ((p ^ (2 * (a + l)) : kˣ) : k))

private lemma mixedCoeff_rec (m t : ℕ) (ht : t ≤ m) :
    mixedCoeff p a (m + 1) (t + 1) =
      ((p ^ (2 * ((m : ℤ) - t)) : kˣ) : k) * mixedCoeff p a m t +
        (1 - ((p ^ (2 * (a + m + t + 1)) : kˣ) : k)) * mixedCoeff p a m (t + 1) := by
  rcases ht.eq_or_lt with rfl | h
  · simp [mixedCoeff, qBinom_eq_zero_of_lt p (Nat.lt_succ_self t)]
  set Q : k := ∏ l ∈ Finset.Ico (t + 1) m, (1 - ((p ^ (2 * (a + l)) : kˣ) : k)) with hQ
  have hI : ∏ l ∈ Finset.Ico t m, (1 - ((p ^ (2 * (a + l)) : kˣ) : k)) =
      (1 - ((p ^ (2 * (a + t)) : kˣ) : k)) * Q := Finset.prod_eq_prod_Ico_succ_bot h _
  have hJ : ∏ l ∈ Finset.Ico (t + 1) (m + 1), (1 - ((p ^ (2 * (a + l)) : kˣ) : k)) =
      Q * (1 - ((p ^ (2 * (a + m)) : kˣ) : k)) :=
    Finset.prod_Ico_succ_top (by omega : t + 1 ≤ m) _
  have hB := qBinom_sub_mul p m t
  simp only [mixedCoeff, hI, hJ, ← hQ, qBinom_succ_succ' p m t]
  -- express all powers of `p` through four independent ones
  set e : kˣ := p ^ (((t : ℤ) + 1) * ((m : ℤ) - t - 1)) with he
  set P : kˣ := p ^ ((t : ℤ) + 1) with hPdef
  set N : kˣ := p ^ ((m : ℤ) - t) with hN
  set W : kˣ := p ^ a with hW
  have r₁ : p ^ (((t + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ))) = e * P := by
    rw [he, hPdef, ← zpow_add]; congr 1; push_cast; ring
  have r₂ : p ^ (-((t : ℤ) + 1)) = P⁻¹ := by rw [hPdef, ← zpow_neg]
  have r₃ : p ^ ((t : ℤ) - m) = N⁻¹ := by rw [hN, ← zpow_neg]; congr 1; ring
  have r₄ : p ^ (2 * ((m : ℤ) - t)) * p ^ ((t : ℤ) * ((m : ℤ) - t)) = e * P * N := by
    rw [he, hPdef, hN, ← zpow_add, ← zpow_add, ← zpow_add]; congr 1; ring
  have r₅ : p ^ (((t + 1 : ℕ) : ℤ) * ((m : ℤ) - ((t + 1 : ℕ) : ℤ))) = e := by
    rw [he]; congr 1; push_cast; ring
  have r₆ : p ^ (2 * (a + t)) = W * W * (P * P) * (p⁻¹ * p⁻¹) := by
    rw [hW, hPdef, show p⁻¹ = p ^ (-1 : ℤ) by simp]
    simp only [← zpow_add]
    congr 1; ring
  have r₇ : p ^ (2 * (a + m)) = W * W * (P * P) * (p⁻¹ * p⁻¹) * (N * N) := by
    rw [hW, hPdef, hN, show p⁻¹ = p ^ (-1 : ℤ) by simp]
    simp only [← zpow_add]
    congr 1; ring
  have r₈ : p ^ (2 * (a + m + t + 1)) =
      W * W * (P * P) * (p⁻¹ * p⁻¹) * (N * N) * (P * P) := by
    rw [hW, hPdef, hN, show p⁻¹ = p ^ (-1 : ℤ) by simp]
    simp only [← zpow_add]
    congr 1; ring
  have r₄' := congrArg (Units.val : kˣ → k) r₄
  rw [r₂, r₃] at hB
  rw [r₁, r₂, r₅, r₆, r₇, r₈]
  simp only [Units.val_mul] at r₄' hB ⊢
  have hPP : (P : k) * ((P⁻¹ : kˣ) : k) = 1 := P.mul_inv
  have hNN : (N : k) * ((N⁻¹ : kˣ) : k) = 1 := N.mul_inv
  set w : k := (W : k) * W * ((P : k) * P) * (((p⁻¹ : kˣ) : k) * ((p⁻¹ : kˣ) : k)) with hw
  linear_combination (-(qBinom p m t * (1 - w) * Q)) * r₄' +
    ((e : k) * w * (N : k) * (N : k) * (P : k) * Q) * hB +
    ((e : k) * (1 - w * N * N) * qBinom p m (t + 1) * Q +
      (e : k) * w * N * N * qBinom p m (t + 1) * Q) * hPP -
    ((e : k) * w * N * P * qBinom p m t * Q) * hNN

/-- On suitably q-commuting pairs the iterate of order `1 - a` is additive. -/
theorem qCommIter_add (n : ℕ) (ha : a = -(n : ℤ))
    (h₁ : x₁ * x₂ = ((p ^ (2 : ℤ) : kˣ) : k) • (x₂ * x₁))
    (h₂ : x₁ * y₂ = ((p ^ a : kˣ) : k) • (y₂ * x₁))
    (h₃ : y₁ * x₂ = ((p ^ a : kˣ) : k) • (x₂ * y₁)) :
    qCommIter p a (x₁ + x₂) (y₁ + y₂) (n + 1) =
      qCommIter p a x₁ y₁ (n + 1) + qCommIter p a x₂ y₂ (n + 1) := by
  suffices key : ∀ m, qCommIter p a (x₁ + x₂) (y₁ + y₂) m = qCommIter p a x₂ y₂ m +
      ∑ t ∈ Finset.range (m + 1), mixedCoeff p a m t • (x₂ ^ (m - t) * qCommIter p a x₁ y₁ t) by
    rw [key, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, add_comm]
    · simp [mixedCoeff]
    · intro t ht
      have : ∏ l ∈ Finset.Ico t (n + 1), (1 - ((p ^ (2 * (a + l)) : kˣ) : k)) = 0 :=
        Finset.prod_eq_zero (i := n) (by simpa using Finset.mem_range.1 ht) (by simp [ha])
      simp [mixedCoeff, this]
  intro m
  induction m with
  | zero => simp [mixedCoeff, add_comm]
  | succ m ih =>
    let C := mixedCoeff p a
    let T : ℕ → B := fun t => x₂ ^ (m + 1 - t) * qCommIter p a x₁ y₁ t
    let A : k := ((p ^ (a + 2 * m) : kˣ) : k)
    let D : ℕ → k := fun t => (1 - ((p ^ (2 * (a + m + t)) : kˣ) : k)) * C m t
    have hterm : ∀ t ∈ Finset.range (m + 1),
        (x₁ + x₂) * (C m t • (x₂ ^ (m - t) * qCommIter p a x₁ y₁ t)) -
          A • (C m t • (x₂ ^ (m - t) * qCommIter p a x₁ y₁ t) * (x₁ + x₂)) =
        (((p ^ (2 * ((m : ℤ) - t)) : kˣ) : k) * C m t) • T (t + 1) + D t • T t := by
      intro t ht
      have ht' : t ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
      have hu : ((p ^ (2 : ℤ) : kˣ) : k) ^ (m - t) = ((p ^ (2 * ((m : ℤ) - t)) : kˣ) : k) := by
        rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, Nat.cast_sub ht']
      have e₁ : ((p ^ (2 * ((m : ℤ) - t)) : kˣ) : k) * ((p ^ (a + 2 * t) : kˣ) : k) = A := by
        rw [← Units.val_mul, ← zpow_add]; congr 2; ring
      have e₂ : A * ((p ^ (a + 2 * t) : kˣ) : k) = ((p ^ (2 * (a + m + t)) : kˣ) : k) := by
        rw [← Units.val_mul, ← zpow_add]; congr 2; ring
      have hx : x₁ * (x₂ ^ (m - t) * qCommIter p a x₁ y₁ t) =
          ((p ^ (2 * ((m : ℤ) - t)) : kˣ) : k) • (x₂ ^ (m - t) * (x₁ * qCommIter p a x₁ y₁ t)) := by
        rw [← mul_assoc, mul_pow_comm h₁, hu, smul_mul_assoc, mul_assoc]
      simp only [T, D, qCommIter_succ, Nat.succ_sub_succ,
        show m + 1 - t = m - t + 1 by omega, pow_succ', ← e₂]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hx, mul_assoc,
        qCommIter_mul_comm₁ h₁ h₃ t, mul_sub, smul_sub, smul_add, smul_smul, ← e₁]
      rw [show x₂ ^ (m - t) * (x₂ * qCommIter p a x₁ y₁ t) =
        x₂ * (x₂ ^ (m - t) * qCommIter p a x₁ y₁ t) by
          rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_succ']]
      module
    have hv : (x₁ + x₂) * qCommIter p a x₂ y₂ m - A • (qCommIter p a x₂ y₂ m * (x₁ + x₂)) =
        qCommIter p a x₂ y₂ (m + 1) := by
      rw [add_mul, mul_qCommIter_comm₂ h₁ h₂ m, qCommIter_succ, mul_add, smul_add]
      abel
    have hD : ∑ t ∈ Finset.range (m + 1), D t • T t =
        ∑ t ∈ Finset.range (m + 1 + 1), D t • T t := by
      rw [Finset.sum_range_succ _ (m + 1)]
      simp [D, C, mixedCoeff, qBinom_eq_zero_of_lt p (Nat.lt_succ_self m)]
    have h0 : C (m + 1) 0 = D 0 := by
      simp only [C, D, mixedCoeff, Finset.prod_Ico_succ_top (Nat.zero_le m)]
      simp [mul_comm]
    have hrec : ∀ t ∈ Finset.range (m + 1), C (m + 1) (t + 1) • T (t + 1) =
        (((p ^ (2 * ((m : ℤ) - t)) : kˣ) : k) * C m t) • T (t + 1) +
          D (t + 1) • T (t + 1) := by
      intro t ht
      rw [← add_smul]
      congr 1
      refine (mixedCoeff_rec m t (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht))).trans ?_
      simp only [C, D, Nat.cast_succ, add_assoc]
    change _ = qCommIter p a x₂ y₂ (m + 1) +
      ∑ t ∈ Finset.range (m + 1 + 1), C (m + 1) t • T t
    rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_congr rfl hrec, Finset.sum_add_distrib,
      h0, add_assoc (∑ t ∈ _, _), ← Finset.sum_range_succ' (fun t => D t • T t) (m + 1),
      ← hD, ← Finset.sum_add_distrib, ← Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
      ← hv, qCommIter_succ, ih, mul_add (x₁ + x₂), add_mul (qCommIter p a x₂ y₂ m),
      Finset.mul_sum, Finset.sum_mul, smul_add,
      Finset.smul_sum]
    abel

end Canon
