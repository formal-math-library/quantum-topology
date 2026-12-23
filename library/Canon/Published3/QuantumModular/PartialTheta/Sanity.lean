import Canon.Lemmas.EichlerIntegral.Series
import Canon.Lemmas.Disproofs.SkeinDeformation.Pentagonal
import Canon.Published3.QuantumModular.PartialTheta
import Canon.QuantumModular.PeriodicSign
import Mathlib.Analysis.SumOverResidueClass
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# Tests for the partial theta series

* Property: the series converges on the upper half-plane.
* Values: the constant function `1` gives half of Jacobi's theta series and half of its first term,
  and the sign of period `12` of the minimal model `M(2, 3)` gives the Dedekind eta function.
* Link: the sign of a Brieskorn sphere gives the Eichler integral of the sources.
-/

noncomputable section

namespace Published3.PartialThetaSanity

open Complex
open scoped Real UpperHalfPlane

/-- Property. The series converges at every point of the upper half-plane. -/
theorem summable_partialTheta {M : ℕ} [NeZero M] (ψ : ZMod M → ℂ) (j : ℕ) (τ : ℍ) :
    Summable fun n : ℕ => (n : ℂ) ^ j * ψ n * exp (π * I * n ^ 2 * τ / M) :=
  EichlerIntegral.summable_series j ψ τ.im_pos

/-- Value. For the constant function `1` the series is half of Jacobi's theta series, with all of
its first term. -/
theorem partialTheta_one (τ : ℍ) :
    partialTheta (1 : ZMod 1 → ℂ) 0 τ = (jacobiTheta τ + 1) / 2 := by
  have h := summable_partialTheta (1 : ZMod 1 → ℂ) 0 τ
  rw [partialTheta, h.tsum_eq_zero_add, jacobiTheta_eq_tsum_nat τ.im_pos]
  simp only [pow_zero, Pi.one_apply, one_mul, Nat.cast_zero, Nat.cast_one, Nat.cast_add, div_one]
  norm_num
  ring

/-- The values of the sign of period `12` on the classes modulo `6`. -/
theorem sign_twelve (m : ℕ) :
    (∀ r ∈ [0, 2, 3, 4],
      QuantumModular.minimalModelSign 2 3 1 1 (((r + 6 * m : ℕ) : ZMod 12)).val = 0) ∧
    QuantumModular.minimalModelSign 2 3 1 1 (((1 + 6 * m : ℕ) : ZMod 12)).val = (-1) ^ m ∧
    QuantumModular.minimalModelSign 2 3 1 1 (((5 + 6 * m : ℕ) : ZMod 12)).val = -(-1) ^ m := by
  obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' m
  · have h (r : ℕ) : ((r + 6 * (2 * a) : ℕ) : ZMod 12) = (r : ZMod 12) := by
      rw [show r + 6 * (2 * a) = r + 12 * a by ring, Nat.cast_add, Nat.cast_mul,
        show ((12 : ℕ) : ZMod 12) = 0 from rfl, zero_mul, add_zero]
    simp only [h, pow_mul, neg_one_sq, one_pow]
    decide +kernel
  · have h (r : ℕ) : ((r + 6 * (2 * a + 1) : ℕ) : ZMod 12) = ((r + 6 : ℕ) : ZMod 12) := by
      rw [show r + 6 * (2 * a + 1) = r + 6 + 12 * a by ring, Nat.cast_add, Nat.cast_mul,
        show ((12 : ℕ) : ZMod 12) = 0 from rfl, zero_mul, add_zero]
    have h1 : (-1 : ℤ) ^ (2 * a + 1) = -1 := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    simp only [h, h1]
    decide +kernel

/-- Euler's pentagonal number theorem, with the exponents as squares. -/
theorem partialTheta_eq_eta (χ : ZMod 12 → ℂ)
    (h0 : ∀ m : ℕ, ∀ r ∈ [0, 2, 3, 4], χ ((r + 6 * m : ℕ) : ZMod 12) = 0)
    (h1 : ∀ m : ℕ, χ ((1 + 6 * m : ℕ) : ZMod 12) = (-1) ^ m)
    (h5 : ∀ m : ℕ, χ ((5 + 6 * m : ℕ) : ZMod 12) = -(-1) ^ m) (τ : ℍ) :
    partialTheta χ 0 τ = ModularForm.eta τ := by
  have hs := summable_partialTheta χ 0 τ
  let f : ℕ → ℂ := fun n => (n : ℂ) ^ 0 * χ n * exp (π * I * n ^ 2 * τ / (12 : ℕ))
  let g : ℕ → ℂ := fun r => ∑' m : ℕ, f (r + 6 * m)
  have e1 (m : ℕ) : f (1 + 6 * m) = Function.Periodic.qParam 24 τ *
      ((-1) ^ m * exp (2 * π * I * τ) ^ pentagonal (-m)) := by
    have h := congrArg (Int.cast : ℤ → ℂ) (two_mul_natCast_pentagonal_neg m)
    push_cast at h
    simp only [f]
    rw [h1, pow_zero, one_mul, Function.Periodic.qParam, ← exp_nat_mul, mul_left_comm, ← exp_add]
    congr 2
    push_cast
    linear_combination (-(π * I * τ)) * h
  have e5 (m : ℕ) : f (5 + 6 * m) = -(Function.Periodic.qParam 24 τ *
      ((-1) ^ m * exp (2 * π * I * τ) ^ pentagonal (m + 1))) := by
    have h := congrArg (Int.cast : ℤ → ℂ) (two_mul_natCast_pentagonal (m + 1))
    push_cast at h
    simp only [f]
    rw [h5, pow_zero, one_mul, Function.Periodic.qParam, ← exp_nat_mul, mul_left_comm, ← exp_add,
      neg_mul]
    congr 3
    push_cast
    linear_combination (-(π * I * τ)) * h
  have hz (r : ℕ) (hr : r ∈ [0, 2, 3, 4]) : g r = 0 :=
    (tsum_congr fun m => by simp only [f, h0 m r hr, mul_zero, zero_mul]).trans tsum_zero
  have hinj (r : ℕ) : Function.Injective fun m : ℕ => r + 6 * m := fun a b h => by
    have h : r + 6 * a = r + 6 * b := h
    omega
  have hη : ModularForm.eta τ = Function.Periodic.qParam 24 τ * ∑' k : ℕ, (-1) ^ k *
      (exp (2 * π * I * τ) ^ pentagonal (-k) - exp (2 * π * I * τ) ^ pentagonal (k + 1)) := by
    rw [← Disproofs.tprod_one_sub_pow_eq_tsum (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ),
      ModularForm.eta]
    simp only [ModularForm.eta_q_eq_pow]
  refine (Nat.sumByResidueClasses hs 6).trans ((Fin.sum_univ_six fun j => g j).trans ?_)
  change g 0 + g 1 + g 2 + g 3 + g 4 + g 5 = _
  rw [hz 0 (by simp), hz 2 (by simp), hz 3 (by simp), hz 4 (by simp), zero_add, add_zero, add_zero,
    add_zero, hη, ← tsum_mul_left]
  refine ((hs.comp_injective (hinj 1)).tsum_add (hs.comp_injective (hinj 5))).symm.trans
    (tsum_congr fun m => (congrArg₂ (· + ·) (e1 m) (e5 m)).trans ?_)
  ring

/-- Value. The sign of period `12` of the minimal model `M(2, 3)` gives the Dedekind eta function.
-/
theorem partialTheta_eta (τ : ℍ) :
    partialTheta (fun r : ZMod 12 => (QuantumModular.minimalModelSign 2 3 1 1 r.val : ℂ)) 0 τ =
      ModularForm.eta τ :=
  partialTheta_eq_eta _ (fun m r hr => by rw [(sign_twelve m).1 r hr, Int.cast_zero])
    (fun m => by rw [(sign_twelve m).2.1]; push_cast; rfl)
    (fun m => by rw [(sign_twelve m).2.2]; push_cast; rfl) τ

/-- Link. For the sign of a Brieskorn sphere this is the Eichler integral of its modular form of
weight `3 / 2`. -/
theorem partialTheta_brieskornSign (p ℓ : Fin 3 → ℕ) (τ : ℍ) :
    partialTheta (fun r : ZMod (2 * (p 0 * p 1 * p 2)) =>
        (QuantumModular.brieskornSign p ℓ r.val : ℂ)) 0 τ =
      ∑' n : ℕ, (QuantumModular.brieskornSign p ℓ n : ℂ) *
        exp (2 * π * I * τ * (n ^ 2 / (4 * (p 0 * p 1 * p 2)))) := by
  refine tsum_congr fun n => ?_
  have h : QuantumModular.brieskornSign p ℓ ((n : ZMod (2 * (p 0 * p 1 * p 2))).val : ℤ) =
      QuantumModular.brieskornSign p ℓ n := by
    refine Finset.sum_congr rfl fun e _ => if_congr (iff_of_eq ?_) rfl rfl
    rw [ZMod.val_natCast, Int.natCast_mod, Int.ModEq, Int.ModEq]
    push_cast
    rw [Int.emod_emod]
  simp only [h, pow_zero, one_mul]
  congr 2
  push_cast
  field_simp
  ring

end Published3.PartialThetaSanity

end
