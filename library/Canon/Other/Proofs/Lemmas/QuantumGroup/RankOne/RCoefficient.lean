import Canon.Other.Proofs.Lemmas.QuantumGroup.QChoose
import Canon.Other.Proofs.Lemmas.QuantumGroup.NaturalSpecialisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModule

/-!
# The coefficients of the R-matrix of rank one

The coefficient `q^(t(t+1)/2) (1 - q⁻²)^t [t]!` of `E^(t) ⊗ F^(t)` satisfies a q-binomial theorem
from which the commutation of the R-matrix with divided powers follows at every parameter.
-/

noncomputable section

namespace Canon

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- The coefficient `q^(t(t+1)/2) (1 - q⁻²)^t [t]!` of `E^(t) ⊗ F^(t)`. -/
def rankOneRCoeff (t : ℕ) : R :=
  (q : R) ^ (t * (t + 1) / 2) * (1 - ((q ^ 2)⁻¹ : Rˣ)) ^ t * qFactorial q t

@[simp] lemma rankOneRCoeff_zero : rankOneRCoeff q 0 = 1 := by
  simp [rankOneRCoeff, qFactorial_zero]

lemma rankOneRCoeff_succ (t : ℕ) : rankOneRCoeff q (t + 1) =
    rankOneRCoeff q t * ((q ^ (t : ℤ) : Rˣ) : R) *
      (((q ^ ((t : ℤ) + 1) : Rˣ) : R) - ((q ^ (-((t : ℤ) + 1)) : Rˣ) : R)) := by
  have h : (t + 1) * (t + 1 + 1) / 2 = t * (t + 1) / 2 + (t + 1) := by
    rw [show (t + 1) * (t + 1 + 1) = t * (t + 1) + (t + 1) * 2 by ring,
      Nat.add_mul_div_right _ _ two_pos]
  have e : (q : R) * (1 - ((q ^ 2)⁻¹ : Rˣ)) = (q : R) - ((q⁻¹ : Rˣ) : R) := by
    rw [mul_sub, mul_one, ← Units.val_mul]
    congr 2
    group
  have g := sub_inv_mul_qNat q (t + 1)
  push_cast at g
  rw [rankOneRCoeff, rankOneRCoeff, h, pow_add, pow_succ (q : R) t, pow_succ (1 - _) t,
    qFactorial_succ, zpow_natCast, Units.val_pow_eq_pow_val, ← g, ← e]
  ring

/-- The product `∏ (y q^(-2i) - 1)` over `i < t`. -/
def gapProduct (y : R) (t : ℕ) : R :=
  ∏ i ∈ Finset.range t, (y * ((q ^ (-2 * (i : ℤ)) : Rˣ) : R) - 1)

/-- The q-binomial theorem `∑ q^(t(M-1)) [M, t] ∏ (y q^(-2i) - 1) = y^M`. -/
lemma sum_qBinom_mul_gapProduct (y : R) : ∀ M : ℕ,
    ∑ t ∈ Finset.range (M + 1),
      ((q ^ ((t : ℤ) * ((M : ℤ) - 1)) : Rˣ) : R) * qBinom q M t * gapProduct q y t = y ^ M
  | 0 => by simp [gapProduct]
  | M + 1 => by
    let f : ℕ → R := fun t =>
      ((q ^ ((t : ℤ) * ((M : ℤ) + 1)) : Rˣ) : R) * qBinom q M t * gapProduct q y t
    have hstep : ∀ t : ℕ, ((q ^ (((t + 1 : ℕ) : ℤ) * (((M + 1 : ℕ) : ℤ) - 1)) : Rˣ) : R) *
        qBinom q (M + 1) (t + 1) * gapProduct q y (t + 1) =
        (f (t + 1) - f t) + y * (((q ^ ((t : ℤ) * ((M : ℤ) - 1)) : Rˣ) : R) * qBinom q M t *
          gapProduct q y t) := by
      intro t
      have e₁ : ((q ^ (((t + 1 : ℕ) : ℤ) * (((M + 1 : ℕ) : ℤ) - 1)) : Rˣ) : R) *
          ((q ^ ((t : ℤ) + 1) : Rˣ) : R) =
            ((q ^ (((t + 1 : ℕ) : ℤ) * ((M : ℤ) + 1)) : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_add]; congr 2; push_cast; ring
      have e₂ : ((q ^ (((t + 1 : ℕ) : ℤ) * (((M + 1 : ℕ) : ℤ) - 1)) : Rˣ) : R) *
          ((q ^ ((t : ℤ) - M) : Rˣ) : R) = ((q ^ ((t : ℤ) * ((M : ℤ) + 1)) : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_add]; congr 2; push_cast; ring
      have e₃ : ((q ^ ((t : ℤ) * ((M : ℤ) + 1)) : Rˣ) : R) * ((q ^ (-2 * (t : ℤ)) : Rˣ) : R) =
          ((q ^ ((t : ℤ) * ((M : ℤ) - 1)) : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_add]; congr 2; ring
      have g : gapProduct q y (t + 1) =
          gapProduct q y t * (y * ((q ^ (-2 * (t : ℤ)) : Rˣ) : R) - 1) :=
        Finset.prod_range_succ _ _
      simp only [f, qBinom_succ_succ]
      linear_combination (qBinom q M (t + 1) * gapProduct q y (t + 1)) * e₁ +
        (qBinom q M t * gapProduct q y (t + 1)) * e₂ +
        (y * qBinom q M t * gapProduct q y t) * e₃ +
        (((q ^ ((t : ℤ) * ((M : ℤ) + 1)) : Rˣ) : R) * qBinom q M t) * g
    rw [Finset.sum_range_succ', Finset.sum_congr rfl fun t _ => hstep t, Finset.sum_add_distrib,
      Finset.sum_range_sub, ← Finset.mul_sum, sum_qBinom_mul_gapProduct y M]
    simp [f, gapProduct, qBinom_eq_zero_of_lt q (Nat.lt_succ_self M)]
    ring

lemma rankOneRCoeff_mul_qChoose (x : ℤ) : ∀ t : ℕ,
    rankOneRCoeff q t * qChoose q x t * ((q ^ ((t : ℤ) * x - (t : ℤ) * ((t : ℤ) - 1)) : Rˣ) : R) =
      gapProduct q ((q ^ (2 * x) : Rˣ) : R) t
  | 0 => by simp [gapProduct]
  | t + 1 => by
    have h := rankOneRCoeff_mul_qChoose x t
    have g : gapProduct q ((q ^ (2 * x) : Rˣ) : R) (t + 1) =
        gapProduct q ((q ^ (2 * x) : Rˣ) : R) t *
          (((q ^ (2 * x) : Rˣ) : R) * ((q ^ (-2 * (t : ℤ)) : Rˣ) : R) - 1) :=
      Finset.prod_range_succ _ _
    have e₁ : ((q ^ (t : ℤ) : Rˣ) : R) * ((q ^ (((t + 1 : ℕ) : ℤ) * x -
        ((t + 1 : ℕ) : ℤ) * (((t + 1 : ℕ) : ℤ) - 1)) : Rˣ) : R) =
        ((q ^ ((t : ℤ) * x - (t : ℤ) * ((t : ℤ) - 1)) : Rˣ) : R) * ((q ^ (x - t) : Rˣ) : R) := by
      rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]; congr 2; push_cast; ring
    have e₂ : ((q ^ (x - t) : Rˣ) : R) * ((q ^ ((t : ℤ) - x) : Rˣ) : R) = 1 := by
      rw [← Units.val_mul, ← zpow_add]; simp
    have e₃ : ((q ^ (x - t) : Rˣ) : R) * ((q ^ (x - t) : Rˣ) : R) =
        ((q ^ (2 * x) : Rˣ) : R) * ((q ^ (-2 * (t : ℤ)) : Rˣ) : R) := by
      rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]; congr 2; ring
    rw [rankOneRCoeff_succ, g]
    linear_combination (rankOneRCoeff q t * ((q ^ (t : ℤ) : Rˣ) : R) *
        ((q ^ (((t + 1 : ℕ) : ℤ) * x -
          ((t + 1 : ℕ) : ℤ) * (((t + 1 : ℕ) : ℤ) - 1)) : Rˣ) : R)) * qChoose_succ_mul q x t +
      (rankOneRCoeff q t * qChoose q x t *
        (((q ^ (x - t) : Rˣ) : R) - ((q ^ ((t : ℤ) - x) : Rˣ) : R))) * e₁ +
      (((q ^ (x - t) : Rˣ) : R) * (((q ^ (x - t) : Rˣ) : R) - ((q ^ ((t : ℤ) - x) : Rˣ) : R))) * h +
      (gapProduct q ((q ^ (2 * x) : Rˣ) : R) t) * e₃ -
      (gapProduct q ((q ^ (2 * x) : Rˣ) : R) t) * e₂

/-- The identity behind the commutation of the R-matrix with divided powers. -/
theorem sum_rankOneRCoeff_mul (M : ℕ) (x : ℤ) :
    ∑ t ∈ Finset.range (M + 1), rankOneRCoeff q t * qBinom q M t * qChoose q x t *
        ((q ^ ((t : ℤ) * (x + M) - (t : ℤ) * t) : Rˣ) : R) =
      ((q ^ (2 * x * M) : Rˣ) : R) := by
  rw [zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val, ← sum_qBinom_mul_gapProduct q _ M]
  refine Finset.sum_congr rfl fun t _ => ?_
  have e : ((q ^ ((t : ℤ) * (x + M) - (t : ℤ) * t) : Rˣ) : R) =
      ((q ^ ((t : ℤ) * ((M : ℤ) - 1)) : Rˣ) : R) *
        ((q ^ ((t : ℤ) * x - (t : ℤ) * ((t : ℤ) - 1)) : Rˣ) : R) := by
    rw [← Units.val_mul, ← zpow_add]; congr 2; ring
  rw [e, ← rankOneRCoeff_mul_qChoose]
  ring

/-- The coefficient at a sum. -/
lemma rankOneRCoeff_add (a : ℕ) : ∀ b : ℕ, rankOneRCoeff q (a + b) =
    rankOneRCoeff q a * rankOneRCoeff q b * qBinom q (a + b) a *
      ((q ^ ((a : ℤ) * b) : Rˣ) : R) := fun b => by
  have h : (a + b) * (a + b + 1) / 2 = a * (a + 1) / 2 + b * (b + 1) / 2 + a * b := by
    have h₁ := Nat.div_mul_cancel (Nat.even_mul_succ_self a).two_dvd
    have h₂ := Nat.div_mul_cancel (Nat.even_mul_succ_self b).two_dvd
    rw [show (a + b) * (a + b + 1) = a * (a + 1) + b * (b + 1) + a * b * 2 by ring,
      Nat.add_mul_div_right _ _ two_pos]
    omega
  rw [rankOneRCoeff, rankOneRCoeff, rankOneRCoeff, h, ← qBinom_mul_qFactorial q a b, pow_add,
    pow_add, pow_add, ← Nat.cast_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  ring

/-- The coefficient of the inverse of the series. -/
def rankOneRCoeffInv (t : ℕ) : R :=
  (-1) ^ t * ((q ^ (-((t : ℤ) * ((t : ℤ) - 1))) : Rˣ) : R) * rankOneRCoeff q t

/-- The two series are inverse to one another. -/
theorem sum_rankOneRCoeff_mul_inv {n : ℕ} (hn : 1 ≤ n) :
    ∑ t ∈ Finset.range (n + 1), rankOneRCoeff q (n - t) * rankOneRCoeffInv q t *
      qBinom q n t * qBinom q n t = 0 := by
  have key : ∀ t ∈ Finset.range (n + 1), rankOneRCoeff q (n - t) * rankOneRCoeffInv q t *
      qBinom q n t * qBinom q n t = rankOneRCoeff q n *
        ((-1) ^ t * ((q ^ (-((t : ℤ) * ((n : ℤ) - 1))) : Rˣ) : R) * qBinom q n t) := by
    intro t ht
    have ht' := Finset.mem_range_succ_iff.1 ht
    have h := rankOneRCoeff_add q t (n - t)
    rw [Nat.add_sub_cancel' ht', Nat.cast_sub ht'] at h
    have e : ((q ^ ((t : ℤ) * ((n : ℤ) - t)) : Rˣ) : R) *
        ((q ^ (-((t : ℤ) * ((n : ℤ) - 1))) : Rˣ) : R) =
          ((q ^ (-((t : ℤ) * ((t : ℤ) - 1))) : Rˣ) : R) := by
      rw [← Units.val_mul, ← zpow_add]; congr 2; ring
    rw [rankOneRCoeffInv, h]
    linear_combination -(rankOneRCoeff q t * rankOneRCoeff q (n - t) * qBinom q n t *
      qBinom q n t * (-1) ^ t) * e
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, sum_neg_one_pow_mul_qBinom q hn, mul_zero]

variable {k : Type*} [Field k] [CharZero k] (ζ : kˣ)

/-- `[n+t, t] [M+n, n+t] = [M+n, n] [M, t]`. -/
lemma qBinom_mul_qBinom_add {M t : ℕ} (n : ℕ) (ht : t ≤ M) :
    qBinom ζ (n + t) t * qBinom ζ (M + n) (n + t) = qBinom ζ (M + n) n * qBinom ζ M t := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hgen : qBinom qVar (n + t) t * qBinom qVar (t + r + n) (n + t) =
      qBinom qVar (t + r + n) n * qBinom qVar (t + r) t := by
    have hne : ∀ a, qFactorial qVar a ≠ (0 : RatFunc ℚ) := fun a => by
      simpa [CartanDatum.typeA] using QuantumGroup.qFactorial_ne_zero
        (QuantumGroup.parameterIsGeneric_qVar (D := CartanDatum.typeA 1) (0 : Fin 1)) a
    have h₁ := qBinom_mul_qFactorial qVar t n
    have h₂ := qBinom_mul_qFactorial qVar (n + t) r
    have h₃ := qBinom_mul_qFactorial qVar n (t + r)
    have h₄ := qBinom_mul_qFactorial qVar t r
    rw [show t + n = n + t by ring] at h₁
    rw [show n + t + r = t + r + n by ring] at h₂
    rw [show n + (t + r) = t + r + n by ring] at h₃
    refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (hne t) (hne n)) (hne r)) ?_
    linear_combination qBinom qVar (t + r + n) (n + t) * qFactorial qVar r * h₁ + h₂ - h₃ -
      qBinom qVar (t + r + n) n * qFactorial qVar n * h₄
  have hL : qBinom lusztigForm.laurentQ (n + t) t *
      qBinom lusztigForm.laurentQ (t + r + n) (n + t) =
      qBinom lusztigForm.laurentQ (t + r + n) n * qBinom lusztigForm.laurentQ (t + r) t := by
    refine rationalLaurentHom_injective ?_
    simpa [map_qBinom, lusztigForm.map_laurentQ] using hgen
  simpa [map_qBinom, lusztigForm.evalLaurent_map_laurentQ] using congrArg (evalLaurent ζ) hL

end Canon
