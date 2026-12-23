import Canon.Other.Proofs.QuantumGroup.SpecialisationModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial
import Mathlib.Tactic.LinearCombination

/-!
# Gaussian binomials with an integer upper entry

Lusztig's binomial element `[K_i; c; t]` acts on a vector where `K_i` is `q_i ^ m` as the Gaussian
binomial `[m + c, t]` at `q_i`.
-/

noncomputable section

namespace Canon

variable {R S : Type*} [CommRing R] [CommRing S] (q : Rˣ)

lemma qChoose_natCast (m t : ℕ) : qChoose q (m : ℤ) t = qBinom q m t := by simp [qChoose]

@[simp] lemma qChoose_zero_right (m : ℤ) : qChoose q m 0 = 1 := by simp [qChoose]

lemma map_qChoose (φ : R →+* S) (m : ℤ) (t : ℕ) :
    φ (qChoose q m t) = qChoose (Units.map (φ : R →* S) q) m t := by
  unfold qChoose
  split_ifs <;> simp [map_qBinom]

/-- Absorption: `[t+1] [n+1, t+1] = [n+1] [n, t]`, with the denominators cleared. -/
lemma qBinom_absorb (n t : ℕ) :
    (((q ^ ((t : ℤ) + 1) : Rˣ) : R) - ((q ^ (-((t : ℤ) + 1)) : Rˣ) : R)) *
        qBinom q (n + 1) (t + 1) =
      (((q ^ ((n : ℤ) + 1) : Rˣ) : R) - ((q ^ (-((n : ℤ) + 1)) : Rˣ) : R)) * qBinom q n t := by
  have h₁ := qBinom_sub_mul q n t
  have h₂ := qBinom_succ_succ q n t
  have e₁ : ((q ^ ((n : ℤ) + 1) : Rˣ) : R) =
      ((q ^ ((t : ℤ) + 1) : Rˣ) : R) * ((q ^ ((n : ℤ) - t) : Rˣ) : R) := by
    rw [← Units.val_mul, ← zpow_add]; congr 2; ring
  have e₂ : ((q ^ (-((n : ℤ) + 1)) : Rˣ) : R) =
      ((q ^ (-((t : ℤ) + 1)) : Rˣ) : R) * ((q ^ ((t : ℤ) - n) : Rˣ) : R) := by
    rw [← Units.val_mul, ← zpow_add]; congr 2; ring
  linear_combination
    (((q ^ ((t : ℤ) + 1) : Rˣ) : R) - ((q ^ (-((t : ℤ) + 1)) : Rˣ) : R)) * h₂ +
      ((q ^ ((t : ℤ) + 1) : Rˣ) : R) * h₁ - qBinom q n t * e₁ + qBinom q n t * e₂

/-- The recursion in the lower entry, for every integer upper entry. -/
lemma qChoose_succ_mul (m : ℤ) (t : ℕ) :
    (((q ^ ((t : ℤ) + 1) : Rˣ) : R) - ((q ^ (-((t : ℤ) + 1)) : Rˣ) : R)) *
        qChoose q m (t + 1) =
      (((q ^ (m - t) : Rˣ) : R) - ((q ^ ((t : ℤ) - m) : Rˣ) : R)) * qChoose q m t := by
  rcases le_or_gt 0 m with hm | hm
  · lift m to ℕ using hm
    rw [qChoose_natCast, qChoose_natCast]
    exact qBinom_sub_mul q m t
  · obtain ⟨N, hN⟩ : ∃ N : ℕ, (t : ℤ) - m = N + 1 := ⟨(((t : ℤ) - m - 1).toNat), by omega⟩
    have h₁ : ((((t + 1 : ℕ) : ℤ) - m - 1)).toNat = N + 1 := by omega
    have h₂ : ((t : ℤ) - m - 1).toNat = N := by omega
    rw [qChoose, qChoose, if_neg (by omega), if_neg (by omega), h₁, h₂,
      show m - t = -((N : ℤ) + 1) by omega, hN, pow_succ]
    linear_combination (-1) ^ t * (-1) * qBinom_absorb q N t

/-- Pascal's rule for every integer upper entry. -/
lemma qChoose_add_one (m : ℤ) (t : ℕ) : qChoose q (m + 1) (t + 1) =
    ((q ^ ((t : ℤ) + 1) : Rˣ) : R) * qChoose q m (t + 1) +
      ((q ^ ((t : ℤ) - m) : Rˣ) : R) * qChoose q m t := by
  rcases le_or_gt 0 m with hm | hm
  · lift m to ℕ using hm
    rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring, qChoose_natCast, qChoose_natCast,
      qChoose_natCast, qBinom_succ_succ]
  · obtain ⟨N, hN⟩ : ∃ N : ℕ, (t : ℤ) - m = N + 1 := ⟨(((t : ℤ) - m - 1).toNat), by omega⟩
    have h₁ : ((((t + 1 : ℕ) : ℤ) - m - 1)).toNat = N + 1 := by omega
    have h₂ : ((t : ℤ) - m - 1).toNat = N := by omega
    simp only [qChoose, if_neg (show ¬ 0 ≤ m by omega), h₁, h₂, pow_succ]
    rw [hN]
    rcases eq_or_ne m (-1) with rfl | hm'
    · obtain rfl : N = t := by omega
      rw [if_pos (by omega)]
      simp [qBinom_zero_succ]
    · rw [if_neg (by omega), show ((((t + 1 : ℕ) : ℤ) - (m + 1) - 1)).toNat = N by omega,
        qBinom_succ_succ']
      have e₁ : ((q ^ ((t : ℤ) + 1) : Rˣ) : R) * ((q ^ (-((t : ℤ) + 1)) : Rˣ) : R) = 1 := by
        rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
      have e₂ : ((q ^ ((t : ℤ) + 1) : Rˣ) : R) * ((q ^ ((N : ℤ) - t) : Rˣ) : R) =
          ((q ^ ((N : ℤ) + 1) : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_add]; congr 2; ring
      linear_combination (-1 : R) ^ t * qBinom q N (t + 1) * e₁ +
        (-1 : R) ^ t * qBinom q N t * e₂

/-- The power of `q` and the binomials together determine the upper entry. -/
lemma eq_of_qChoose_eq [Nontrivial R] {m m' : ℤ} (hz : q ^ m = q ^ m')
    (h : ∀ t, qChoose q m t = qChoose q m' t) : m = m' := by
  have hp : ∀ z a : ℤ, q ^ (a - (m + z)) = q ^ (a - (m' + z)) := fun z a => by
    rw [zpow_sub, zpow_sub, zpow_add, zpow_add, hz]
  have key : ∀ (z : ℤ) (t : ℕ), qChoose q (m + z) t = qChoose q (m' + z) t := by
    intro z
    induction z using Int.induction_on with
    | zero => simpa using h
    | succ z ih =>
      rintro (_ | t)
      · simp
      · rw [← add_assoc, ← add_assoc, qChoose_add_one, qChoose_add_one, ih, ih, hp]
    | pred z ih =>
      intro t
      induction t with
      | zero => simp
      | succ t iht =>
        have e := qChoose_add_one q (m + (-(z : ℤ) - 1)) t
        rw [show m + (-(z : ℤ) - 1) + 1 = m + -(z : ℤ) by ring, ih, iht, hp,
          show m' + -(z : ℤ) = m' + (-(z : ℤ) - 1) + 1 by ring, qChoose_add_one] at e
        exact ((Units.mul_right_inj _).1 (add_right_cancel e)).symm
  wlog hle : m ≤ m' generalizing m m'
  · exact (this hz.symm (fun t => (h t).symm) (fun z a => (hp z a).symm)
      (fun z t => (key z t).symm) (by omega)).symm
  obtain ⟨d, hd⟩ : ∃ d : ℕ, m' = m + d := ⟨(m' - m).toNat, by omega⟩
  rcases d with _ | d
  · simp [hd]
  · exfalso
    have := key (-m) (d + 1)
    rw [add_neg_cancel, show m' + -m = ((d + 1 : ℕ) : ℤ) by omega, qChoose_natCast,
      qBinom_self, show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, qChoose_natCast, qBinom_zero_succ] at this
    exact zero_ne_one this

end Canon

namespace Canon.QuantumGroup

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] {R : RootDatum D X}
  {i : I} {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
  [Module (QuantumGroup R qVar) M] [IsScalarTower (RatFunc ℚ) (QuantumGroup R qVar) M]

/-- `[K_i; c; t]` on a vector where `K_i` is `q_i ^ m`. -/
lemma kBinom_smul_of_Ki_smul {m : ℤ} {v : M}
    (hv : (Ki i : QuantumGroup R qVar) • v = (((qVar ^ D.d i) ^ m : (RatFunc ℚ)ˣ) : RatFunc ℚ) • v)
    (c : ℤ) :
    ∀ t : ℕ, (kBinom i c t : QuantumGroup R qVar) • v = qChoose (qVar ^ D.d i) (m + c) t • v := by
  have hv' : (K (-R.root i) : QuantumGroup R qVar) • v =
      (((qVar ^ D.d i) ^ (-m) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • v := by
    have h := congrArg (fun w => (K (-R.root i) : QuantumGroup R qVar) • w) hv
    simp only [smul_smul, smul_comm _ (((qVar ^ D.d i) ^ m : (RatFunc ℚ)ˣ) : RatFunc ℚ), Ki_eq,
      K_neg_mul_K,
      one_smul] at h
    conv_rhs => rw [h, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one, one_smul]
  intro t
  induction t with
  | zero => simp [kBinom]
  | succ t ih =>
    rw [kBinom_succ, mul_smul, smul_assoc, sub_smul, smul_assoc, smul_assoc, hv, hv', smul_smul,
      smul_smul, ← sub_smul, smul_smul, smul_comm, ih, smul_smul, ← Units.val_mul,
      ← Units.val_mul, ← zpow_add, ← zpow_add]
    congr 1
    have hne := qGap_ne_zero (D := D) (parameterIsGeneric_qVar i) (n := (t : ℤ) + 1) (by omega)
    rw [mul_assoc, inv_mul_eq_iff_eq_mul₀ hne, qChoose_succ_mul]
    congr 4 <;> ring

end Canon.QuantumGroup
