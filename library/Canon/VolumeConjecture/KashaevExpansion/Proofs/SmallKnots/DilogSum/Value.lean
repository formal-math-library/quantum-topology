/-
The rate of a q-Pochhammer sum at a critical point as a sum of Rogers values.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Rogers
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Dilogarithm.Classical
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Expansion

/-!
# The rate of a q-Pochhammer sum as a sum of Rogers values

At a critical point `2π i` times the rate of the sum is, modulo `π²`, the negative of the signed
sum of the Rogers values of flattenings at the exponentials of the arguments of the symbols: the
first integer of the flattening removes the branch of the logarithm and the part of the argument
at `N`, and any second integers that account for the linear phase may be taken.

## Main results

* `VolumeConjecture.Expansion.DilogData.exists_two_pi_I_mul_rate`
-/

noncomputable section

open Complex Finset
open scoped Real
open Canon.FiveTwo (logTerm)

namespace VolumeConjecture.Expansion.DilogData

variable {n : ℕ} (D : DilogData n)

/-- The sum of the equations of criticality, weighted by the coordinates. -/
theorem sum_gradient_mul (z : Fin n → ℂ) :
    ∑ i, D.gradient z i * z i =
      ∑ j, ((D.term j).sign : ℂ) * ((D.term j).arg z - (D.term j).atN) *
          logTerm ((D.term j).arg z) +
        2 * π * I * (2 * ∑ i, ∑ l, (D.quad i l : ℂ) * z i * z l +
          ∑ i, (D.linN i : ℂ) * z i) := by
  have hq : ∑ i, (∑ l, ((D.quad i l : ℂ) + (D.quad l i : ℂ)) * z l) * z i =
      2 * ∑ i, ∑ l, (D.quad i l : ℂ) * z i * z l := by
    simp only [sum_mul, add_mul, sum_add_distrib, two_mul]
    refine congrArg₂ (· + ·) ?_ (sum_comm.trans ?_) <;>
      exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
  rw [← hq]
  simp only [gradient, add_mul, sum_add_distrib, mul_add, mul_assoc _ (∑ _, _), sum_mul]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [DilogTerm.arg, add_sub_cancel_right, mul_sum, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  · simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring

/-- **The rate at a critical point as a sum of Rogers values**, modulo `π²`: the integer `m j` is
the branch of the logarithm of the `j`-th exponential and the `q j` account for the linear
phase. -/
theorem exists_two_pi_I_mul_rate {z : Fin n → ℂ} (hz : z ∈ D.domain)
    (hcrit : ∀ i, D.gradient z i = 0) {F : Fin D.numTerms → FlattenedBloch.Flattening}
    {m : Fin D.numTerms → ℤ}
    (hF : ∀ j, (F j).z.1 = exp (2 * π * I * (D.term j).arg z))
    (hm : ∀ j, |((D.term j).arg z).re - m j| < 1 / 2)
    (hp : ∀ j, (F j).p = 2 * (m j - (D.term j).atN))
    (hq : ∀ i, ((∑ j, (D.term j).sign * (F j).q * (D.term j).coeff i : ℤ) : ℚ) =
      -2 * D.linN i) :
    ∃ k : ℤ, 2 * π * I * D.rate z =
      -∑ j, ((D.term j).sign : ℂ) * rogersTerm (F j) + k * (π : ℂ) ^ 2 := by
  refine ⟨-∑ j, (D.term j).sign * (F j).q * ((D.term j).atN - m j), ?_⟩
  have hlog : ∀ j, log (F j).z.1 = 2 * π * I * ((D.term j).arg z - m j) := fun j => by
    have he : exp (2 * π * I * ((D.term j).arg z - m j)) = (F j).z.1 := by
      rw [hF, mul_sub, exp_sub, mul_comm _ (m j : ℂ), exp_int_mul_two_pi_mul_I, div_one]
    obtain ⟨h1, h2⟩ := abs_lt.1 (hm j)
    have hπ := Real.pi_pos
    rw [← he, log_exp (by simp; nlinarith) (by simp; nlinarith)]
  have hli : ∀ j, Complex.dilog (F j).z.1 =
      2 * π * I * Canon.QuantumDilog.dilog ((D.term j).arg z) := fun j => by
    rw [hF, two_pi_I_mul_dilog (hz j).1 (hz j).2]
  have hl1 : ∀ j, log (1 - (F j).z.1) = logTerm ((D.term j).arg z) := fun j => by
    rw [hF]
    rfl
  have hlin : ∑ j, ((D.term j).sign : ℂ) * (F j).q * (D.term j).arg z =
      -2 * ∑ i, (D.linN i : ℂ) * z i +
        ∑ j, ((D.term j).sign : ℂ) * (F j).q * (D.term j).atN := by
    simp only [DilogTerm.arg, mul_add, sum_add_distrib, mul_sum]
    rw [sum_comm]
    refine congrArg (· + _) (sum_congr rfl fun i _ => ?_)
    have h := congrArg (fun r : ℚ => (r : ℂ)) (hq i)
    push_cast at h
    rw [← mul_assoc (-2 : ℂ), ← h, sum_mul]
    exact sum_congr rfl fun j _ => by ring
  have hsum := D.sum_gradient_mul z
  simp only [hcrit, zero_mul, sum_const_zero] at hsum
  have hterm : ∀ j, ((D.term j).sign : ℂ) * rogersTerm (F j) =
      2 * π * I * (((D.term j).sign : ℂ) * Canon.QuantumDilog.dilog ((D.term j).arg z)) +
        π * I * (((D.term j).sign : ℂ) * ((D.term j).arg z - (D.term j).atN) *
          logTerm ((D.term j).arg z)) +
        -(π : ℂ) ^ 2 * (((D.term j).sign : ℂ) * (F j).q * (D.term j).arg z -
          ((D.term j).sign : ℂ) * (F j).q * m j) -
        ((D.term j).sign : ℂ) * ((π : ℂ) ^ 2 / 6) := fun j => by
    rw [rogersTerm, hlog, hl1, hli, hp]
    push_cast
    linear_combination ((D.term j).sign : ℂ) * (π : ℂ) ^ 2 * (F j).q *
      ((D.term j).arg z - m j) * I_sq
  simp only [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, hlin, rate, potential, signSum,
    dilog_half, mul_sub, ← sum_mul]
  push_cast
  simp only [mul_sub] at hsum
  linear_combination (-(π : ℂ) * I) * hsum +
    ((π : ℂ) ^ 2 * (2 * ∑ i, (D.linN i : ℂ) * z i) - (π : ℂ) ^ 2 / 6 *
      ∑ j, ((D.term j).sign : ℂ)) * I_sq

end VolumeConjecture.Expansion.DilogData

end
