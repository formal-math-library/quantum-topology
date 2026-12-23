/-
Scalars and weights of a state sum at a root of unity.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Exponent
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.QIdentities
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.StateSum

/-!
# The weights of a state sum in `q` alone

All scalars of a state sum are signs and powers of `v = exp (π i / N)`.  With them the weight of a
crossing, and the phase of a q-Pochhammer sum, are such a scalar times symbols `(q)_n`.

## Main definitions

* `VolumeConjecture.Expansion.phaseFactor`: the scalar `(-1) ^ a v ^ b`.

## Main results

* `VolumeConjecture.Expansion.crossingWeight_pos_eq`, `crossingWeight_neg_eq`: the weights in `q`
  alone.
* `VolumeConjecture.Expansion.exp_phase_eq_phaseFactor`: the phase of a q-Pochhammer sum.
-/

noncomputable section

open Finset
open Canon (qPochhammer)
open Canon.QuantumDilog (root isPrimitiveRoot_root)

namespace VolumeConjecture.Expansion

/-- The scalar `(-1) ^ a v ^ b`, `v = exp (π i / N)`. -/
def phaseFactor (N : ℕ) (a b : ℤ) : ℂ := (-1) ^ a * halfRoot N ^ b

variable {N : ℕ}

/-- Scalars multiply by adding their exponents. -/
theorem phaseFactor_mul (a b c d : ℤ) :
    phaseFactor N a b * phaseFactor N c d = phaseFactor N (a + c) (b + d) := by
  have hv : halfRoot N ≠ 0 := Complex.exp_ne_zero _
  rw [phaseFactor, phaseFactor, phaseFactor, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
    zpow_add₀ hv]
  ring

/-- Scalars combine in a product of weights. -/
theorem phaseFactor_mul_mul (a b c d : ℤ) (r s : ℂ) :
    phaseFactor N a b * r * (phaseFactor N c d * s) = phaseFactor N (a + c) (b + d) * (r * s) := by
  rw [← phaseFactor_mul]
  ring

/-- The empty symbol is one. -/
theorem rootPoch_zero : rootPoch N 0 = 1 := by simp [rootPoch, qPochhammer]

/-- Signs of equal parity agree. -/
theorem phaseFactor_congr {a a' b b' : ℤ} (ha : Even (a - a')) (hb : b = b') :
    phaseFactor N a b = phaseFactor N a' b' := by
  obtain ⟨c, hc⟩ := ha
  rw [phaseFactor, phaseFactor, hb, show a = a' + 2 * c by omega,
    zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
  norm_num

/-- A power of `q` as a scalar. -/
theorem root_zpow_eq_phaseFactor (x : ℤ) : root N ^ x = phaseFactor N 0 (2 * x) := by
  rw [phaseFactor, zpow_zero, one_mul, ← quarterUnit_zpow_two_mul,
    ← quarterUnit_zpow_four_mul, ← mul_assoc]
  norm_num

/-- The phase of a q-Pochhammer sum as a scalar. -/
theorem exp_phase_eq_phaseFactor (hN : N ≠ 0) {P : ℂ} {a b : ℤ}
    (hP : 2 * P = (N : ℂ) * a + b) :
    Complex.exp (2 * Real.pi * Complex.I / N * P) = phaseFactor N a b := by
  rw [phaseFactor, halfRoot, ← Complex.exp_pi_mul_I, ← Complex.exp_int_mul,
    ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  field_simp
  linear_combination hP

/-- Twice a triangular number. -/
theorem choose_two_succ_mul_two (n : ℕ) :
    (((n + 1).choose 2 : ℕ) : ℤ) * 2 = (n : ℤ) * ((n : ℤ) + 1) := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  exact_mod_cast (Nat.div_mul_cancel (mul_comm n (n + 1) ▸ n.even_mul_succ_self).two_dvd).trans
    (mul_comm _ _)

/-- The symbols in range do not vanish. -/
theorem rootPoch_ne_zero {x : ℤ} (hx : x < N) : rootPoch N x ≠ 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [rootPoch, Int.toNat_of_nonpos (by omega)]
    simp [qPochhammer]
  · exact Canon.Kashaev.qPochhammer_ne_zero (isPrimitiveRoot_root hN) (by omega)

/-- The symbol in `q⁻¹` in terms of that in `q`. -/
theorem rootPochBar_eq {x : ℤ} (hx : 0 ≤ x) :
    rootPochBar N x = phaseFactor N x (-(x * (x + 1))) * rootPoch N x := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, x = n := ⟨x.toNat, (Int.toNat_of_nonneg hx).symm⟩
  have h := choose_two_succ_mul_two n
  rw [rootPochBar, rootPoch, Int.toNat_natCast,
    Canon.Kashaev.qPochhammer_inv (show root N ≠ 0 from Complex.exp_ne_zero _),
    ← zpow_natCast (root N), ← zpow_neg,
    root_zpow_eq_phaseFactor, phaseFactor, phaseFactor, zpow_natCast, zpow_zero, one_mul,
    show 2 * -((((n + 1).choose 2 : ℕ) : ℤ)) = -((n : ℤ) * ((n : ℤ) + 1)) by linarith]

/-- The weight of a positive crossing in `q` alone. -/
theorem crossingWeight_pos_eq {a b c d : ℤ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    crossingWeight N true a b c d =
      phaseFactor N (a + c + a - d) ((c - a) * (1 - (c - b)) - 2 * b * (a + 1) - a * (a + 1) +
          d * (d + 1)) *
        (rootPoch N c / (rootPoch N b * rootPoch N (c - b)) *
          (rootPoch N a / rootPoch N d)) := by
  have hinv : ∀ x y : ℤ, phaseFactor N x y * phaseFactor N (-x) (-y) = 1 := fun x y => by
    rw [phaseFactor_mul, add_neg_cancel, add_neg_cancel]
    simp [phaseFactor]
  have e : phaseFactor N (a + c + a - d) ((c - a) * (1 - (c - b)) - 2 * b * (a + 1) -
      a * (a + 1) + d * (d + 1)) = phaseFactor N (a + c) ((c - a) * (1 - (c - b))) *
        phaseFactor N 0 (2 * -(b * (a + 1))) * phaseFactor N a (-(a * (a + 1))) *
        phaseFactor N (-d) (d * (d + 1)) := by
    rw [phaseFactor_mul, phaseFactor_mul, phaseFactor_mul]
    congr 1 <;> ring
  rw [crossingWeight, cond_true, rootPochBar_eq ha, rootPochBar_eq hd,
    root_zpow_eq_phaseFactor, e]
  have h1 := hinv d (-(d * (d + 1)))
  rw [neg_neg] at h1
  have h2 : phaseFactor N d (-(d * (d + 1))) = (phaseFactor N (-d) (d * (d + 1)))⁻¹ :=
    eq_inv_of_mul_eq_one_left h1
  rw [h2, show (-1 : ℂ) ^ (a + c) * halfRoot N ^ ((c - a) * (1 - (c - b))) =
    phaseFactor N (a + c) ((c - a) * (1 - (c - b))) from rfl]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- The weight of a negative crossing in `q` alone. -/
theorem crossingWeight_neg_eq (a b c d : ℤ) :
    crossingWeight N false a b c d =
      phaseFactor N (a + c) ((c - a) * (1 + (b - c)) + 2 * a * (c + 1)) *
        (rootPoch N d / (rootPoch N a * rootPoch N (b - c)) *
          (rootPoch N b / rootPoch N c)) := by
  rw [crossingWeight, cond_false, root_zpow_eq_phaseFactor, phaseFactor, phaseFactor, zpow_zero,
    one_mul, show 2 * a * (c + 1) = 2 * (a * (c + 1)) by ring,
    zpow_add₀ (show halfRoot N ≠ 0 from Complex.exp_ne_zero _)]
  ring

end VolumeConjecture.Expansion

end
