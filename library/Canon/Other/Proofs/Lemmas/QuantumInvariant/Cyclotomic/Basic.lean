import Canon.Other.Proofs.Lemmas.QuantumGroup.QChoose
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing.Twist

/-!
# The cyclotomic basis in the colour

For a unit `v` and a colour `n` (a highest weight) put `s_p(n) = [n+p+1, 2p+1] {p}_p`. These are
the values of Habiro's elements `P'_p` on the representation of dimension `n + 1`, normalised to be
Laurent polynomials in `v`. They satisfy a three-term recursion in `n` and are triangular:
`s_p(n) = 0` for `n < p`, `s_p(p) = {p}_p`. So a function of the colour has at most one expansion in
them over a domain in which no `{i}`, `0 < i`, vanishes.
-/

noncomputable section

open Finset

namespace Canon

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- `v ^ i + v ^ (-i)`. -/
def qSymmPow (i : ℤ) : R := ((v ^ i : Rˣ) : R) + ((v ^ (-i) : Rˣ) : R)

/-- The function `s_p` of the colour `n`, Habiro's `P'_p` on the colour `n`. -/
def cyclotomicBasis (p n : ℕ) : R := qBinom v (n + p + 1) (2 * p + 1) * qBraceProd v p p

lemma qBrace_neg (i : ℤ) : qBrace v (-i) = -qBrace v i := by simp [qBrace]

/-- `{a} {b} = (v^(a+b) + v^(-a-b)) - (v^(a-b) + v^(b-a))`. -/
lemma qBrace_mul_qBrace (a b : ℤ) :
    qBrace v a * qBrace v b = qSymmPow v (a + b) - qSymmPow v (a - b) := by
  simp only [qBrace, qSymmPow, sub_mul, mul_sub, ← Units.val_mul, ← zpow_add]
  ring_nf

lemma map_cyclotomicBasis {S : Type*} [CommRing S] (φ : R →+* S) (p n : ℕ) :
    φ (cyclotomicBasis v p n) = cyclotomicBasis (Units.map (φ : R →* S) v) p n := by
  simp [cyclotomicBasis, map_qBinom, map_qBraceProd]

/-- Absorption for an integer upper entry: `{t+1} [m+1, t+1] = {m+1} [m, t]`. -/
lemma qBrace_mul_qChoose_succ (m : ℤ) (t : ℕ) :
    qBrace v ((t : ℤ) + 1) * qChoose v (m + 1) (t + 1) = qBrace v (m + 1) * qChoose v m t := by
  have h := qBrace_add v (m - t) ((t : ℤ) + 1)
  rw [show m - t + ((t : ℤ) + 1) = m + 1 by ring, neg_sub] at h
  have h₁ := qChoose_succ_mul v m t
  have h₂ := qChoose_add_one v m t
  rw [h, h₂]
  simp only [qBrace, neg_sub] at *
  linear_combination ((v ^ ((t : ℤ) + 1) : Rˣ) : R) * h₁

/-- `{m}_t = [m, t] {t}_t` for an integer `m`. -/
lemma qBraceProd_eq_qChoose_mul (m : ℤ) (t : ℕ) :
    qBraceProd v m t = qChoose v m t * qBraceProd v t t := by
  induction t generalizing m with
  | zero => simp
  | succ t ih =>
    have h := qBrace_mul_qChoose_succ v (m - 1) t
    rw [sub_add_cancel] at h
    rw [qBraceProd_succ', ih, qBraceProd_succ' v ((t + 1 : ℕ) : ℤ), Nat.cast_succ,
      add_sub_cancel_right]
    linear_combination -(qBraceProd v (t : ℤ) t) * h

lemma qBinom_add_two_one (N : ℕ) :
    qBinom v (N + 2) 1 + qBinom v N 1 = qSymmPow v 1 * qBinom v (N + 1) 1 := by
  rw [qBinom_succ_succ v (N + 1) 0, qBinom_succ_succ v N 0]
  simp only [qSymmPow, qBinom_zero_right, mul_one, Nat.cast_zero, zero_add, Nat.cast_succ, zero_sub]
  simp only [add_mul, mul_add, ← mul_assoc, ← Units.val_mul, ← zpow_add]
  ring_nf
  simp

/-- The three-term recursion of the Gaussian binomials along the colour. -/
lemma qBinom_add_two (N K : ℕ) :
    qBinom v (N + 2) (K + 2) + qBinom v N (K + 2) =
      qSymmPow v ((K : ℤ) + 2) * qBinom v (N + 1) (K + 2) + qBinom v N K := by
  rw [qBinom_succ_succ v (N + 1) (K + 1), qBinom_succ_succ' v N K, qBinom_succ_succ v N (K + 1)]
  simp only [qSymmPow, add_mul, mul_add, ← mul_assoc, ← Units.val_mul, ← zpow_add]
  push_cast
  ring_nf
  simp

lemma cyclotomicBasis_eq_zero_of_lt {p n : ℕ} (h : n < p) : cyclotomicBasis v p n = 0 := by
  rw [cyclotomicBasis, qBinom_eq_zero_of_lt v (by omega), zero_mul]

lemma cyclotomicBasis_self (p : ℕ) : cyclotomicBasis v p p = qBraceProd v p p := by
  rw [cyclotomicBasis, show p + p + 1 = 2 * p + 1 by ring, qBinom_self, one_mul]

@[simp] lemma cyclotomicBasis_zero_zero : cyclotomicBasis v 0 0 = 1 := by
  rw [cyclotomicBasis_self, Nat.cast_zero, qBraceProd_zero]

lemma cyclotomicBasis_zero_one : cyclotomicBasis v 0 1 = qSymmPow v 1 := by
  simp [cyclotomicBasis, qSymmPow, qBinom_succ_succ]

lemma cyclotomicBasis_zero_add_two (n : ℕ) :
    cyclotomicBasis v 0 (n + 2) + cyclotomicBasis v 0 n =
      qSymmPow v 1 * cyclotomicBasis v 0 (n + 1) := by
  simpa [cyclotomicBasis, add_assoc] using qBinom_add_two_one v (n + 1)

lemma cyclotomicBasis_succ_add_two (p n : ℕ) :
    cyclotomicBasis v (p + 1) (n + 2) + cyclotomicBasis v (p + 1) n =
      qSymmPow v (2 * (p : ℤ) + 3) * cyclotomicBasis v (p + 1) (n + 1) +
        qBrace v ((p : ℤ) + 1) * cyclotomicBasis v p (n + 1) := by
  have h := qBinom_add_two v (n + p + 2) (2 * p + 1)
  simp only [cyclotomicBasis, Nat.cast_succ]
  rw [qBraceProd_succ', add_sub_cancel_right]
  rw [show n + 2 + (p + 1) + 1 = n + p + 2 + 2 by ring,
    show n + (p + 1) + 1 = n + p + 2 by ring, show n + 1 + (p + 1) + 1 = n + p + 2 + 1 by ring,
    show n + 1 + p + 1 = n + p + 2 by ring, show 2 * (p + 1) + 1 = 2 * p + 1 + 2 by ring]
  rw [show ((2 * p + 1 : ℕ) : ℤ) + 2 = 2 * (p : ℤ) + 3 by push_cast; ring] at h
  linear_combination (qBrace v ((p : ℤ) + 1) * qBraceProd v (p : ℤ) p) * h

/-- If `∑ c_p s_p` vanishes at the colours `0, …, k - 1`, then `c_p = 0` for `p < k`. -/
lemma eq_zero_of_sum_cyclotomicBasis_eq_zero [IsDomain R]
    (hv : ∀ i : ℕ, 0 < i → qBrace v i ≠ 0) {c : ℕ → R} {k : ℕ}
    (h : ∀ n < k, ∑ p ∈ range (n + 1), c p * cyclotomicBasis v p n = 0) :
    ∀ p < k, c p = 0 := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp
    have hs : qBraceProd v p p ≠ 0 := by
      refine prod_ne_zero_iff.2 fun j hj => ?_
      rw [← Nat.cast_sub (mem_range.1 hj).le]
      exact hv _ (by have := mem_range.1 hj; omega)
    have h' := h p hp
    rw [sum_range_succ, sum_eq_zero fun i hi => by
      rw [ih i (mem_range.1 hi) ((mem_range.1 hi).trans hp), zero_mul], zero_add,
      cyclotomicBasis_self] at h'
    exact (mul_eq_zero.1 h').resolve_right hs

end Canon
