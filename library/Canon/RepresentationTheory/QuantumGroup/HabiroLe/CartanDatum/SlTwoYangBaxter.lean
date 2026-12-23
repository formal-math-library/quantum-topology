import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.SlTwoTrace
import Canon.RepresentationTheory.QuantumGroup.YangBaxter.RMatrixAction
import Mathlib.Algebra.BigOperators.NatAntidiagonal

noncomputable section

open TensorProduct

namespace QuantumGroup.SlTwoYangBaxter

open DrinfeldJimbo SlTwoRMatrix

section Cabling

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- The recursion of the coefficients `c_n` of the quasi-R-matrix, in product form.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem thetaCoeff_succ (x : K) (n : ℕ) :
    thetaCoeff x (n + 1) =
      thetaCoeff x n * ((x - x⁻¹) ^ 2 * x ^ n / (x ^ (n + 1) - (x ^ (n + 1))⁻¹)) := by
  rw [thetaCoeff]
  ring

/-- The `q`-Pascal rule of the coefficients `c_n`: with `r_n = c_{n+1} / c_n` and
`n = s + t + 1`, `c_{s+1} c_{t+1} = r_n (c_s c_{t+1} + w^{-2(s+1)} c_{s+1} c_t)`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem thetaCoeff_pascal (x : K) (hx : x ≠ 0)
    (hgen : ∀ n : ℕ, x ^ (n + 1) - (x ^ (n + 1))⁻¹ ≠ 0) (s t : ℕ) :
    thetaCoeff x (s + 1) * thetaCoeff x (t + 1) =
      (x - x⁻¹) ^ 2 * x ^ (s + t + 1) / (x ^ (s + t + 1 + 1) - (x ^ (s + t + 1 + 1))⁻¹) *
        (thetaCoeff x s * thetaCoeff x (t + 1) +
          ((x ^ 2)⁻¹) ^ (s + 1) * (thetaCoeff x (s + 1) * thetaCoeff x t)) := by
  have hDs := hgen s
  have hDt := hgen t
  have hDn := hgen (s + t + 1)
  have hq : ((x ^ 2)⁻¹) ^ (s + 1) = ((x ^ s) ^ 2)⁻¹ * (x ^ 2)⁻¹ := by
    rw [pow_succ, inv_pow, ← pow_mul, mul_comm 2 s, pow_mul]
  have hrel : x ^ (s + t + 1 + 1) - (x ^ (s + t + 1 + 1))⁻¹ =
      x ^ (t + 1) * (x ^ (s + 1) - (x ^ (s + 1))⁻¹) +
        ((x ^ 2)⁻¹) ^ (s + 1) * x ^ (s + 1) * (x ^ (t + 1) - (x ^ (t + 1))⁻¹) := by
    rw [hq, show x ^ (s + t + 1 + 1) = x ^ s * x ^ t * x * x by ring,
      show x ^ (s + 1) = x ^ s * x by ring, show x ^ (t + 1) = x ^ t * x by ring]
    have ha : x ^ s ≠ 0 := pow_ne_zero s hx
    have hb : x ^ t ≠ 0 := pow_ne_zero t hx
    generalize x ^ s = a at ha ⊢
    generalize x ^ t = b at hb ⊢
    field_simp
    ring
  rw [thetaCoeff_succ x s, thetaCoeff_succ x t]
  rw [div_mul_eq_mul_div, eq_div_iff hDn]
  generalize x ^ (s + t + 1 + 1) - (x ^ (s + t + 1 + 1))⁻¹ = Dn at hDn hrel ⊢
  generalize x ^ (s + 1) - (x ^ (s + 1))⁻¹ = Ds at hDs hrel ⊢
  generalize x ^ (t + 1) - (x ^ (t + 1))⁻¹ = Dt at hDt hrel ⊢
  subst hrel
  rw [hq, show x ^ (s + t + 1) = x ^ s * x ^ t * x by ring,
    show x ^ (s + 1) = x ^ s * x by ring, show x ^ (t + 1) = x ^ t * x by ring]
  have ha : x ^ s ≠ 0 := pow_ne_zero s hx
  have hb : x ^ t ≠ 0 := pow_ne_zero t hx
  generalize x ^ s = a at ha ⊢
  generalize x ^ t = b at hb ⊢
  field_simp

/-- The `q`-binomial formula weighted by the coefficients of the quasi-R-matrix: if
`Y X = w^{-2} X Y` then `c_n (X + Y)^n = Σ_{i + j = n} c_i c_j X^i Y^j`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem thetaCoeff_smul_add_pow (x : K) (hx : x ≠ 0)
    (hgen : ∀ n : ℕ, x ^ (n + 1) - (x ^ (n + 1))⁻¹ ≠ 0) (X Y : A)
    (hYX : Y * X = (x ^ 2)⁻¹ • (X * Y)) (n : ℕ) :
    thetaCoeff x n • (X + Y) ^ n =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (thetaCoeff x p.1 * thetaCoeff x p.2) • (X ^ p.1 * Y ^ p.2) := by
  induction n with
  | zero => simp [thetaCoeff]
  | succ n ih =>
    have hYXi : ∀ i : ℕ, Y * X ^ i = ((x ^ 2)⁻¹) ^ i • (X ^ i * Y) := mul_pow_of_mul hYX
    have expand : ∀ (i j : ℕ) (c : K), (X + Y) * (c • (X ^ i * Y ^ j)) =
        c • (X ^ (i + 1) * Y ^ j) + (c * ((x ^ 2)⁻¹) ^ i) • (X ^ i * Y ^ (j + 1)) := by
      intro i j c
      rw [add_mul, mul_smul_comm, mul_smul_comm, ← mul_assoc, ← pow_succ', ← mul_assoc, hYXi,
        smul_mul_assoc, mul_assoc, ← pow_succ', smul_smul]
    have step : thetaCoeff x (n + 1) • (X + Y) ^ (n + 1) =
        ((x - x⁻¹) ^ 2 * x ^ n / (x ^ (n + 1) - (x ^ (n + 1))⁻¹)) •
          ((X + Y) * (thetaCoeff x n • (X + Y) ^ n)) := by
      rw [thetaCoeff_succ, pow_succ' (X + Y) n, mul_smul_comm, smul_smul, mul_comm]
    rw [step, ih, Finset.mul_sum, Finset.smul_sum]
    simp only [expand, smul_add, smul_smul, Finset.sum_add_distrib]
    have hsplit : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
        (thetaCoeff x p.1 * thetaCoeff x p.2) • (X ^ p.1 * Y ^ p.2) =
          (if p.1 = 0 then 0 else
            (x - x⁻¹) ^ 2 * x ^ n / (x ^ (n + 1) - (x ^ (n + 1))⁻¹) *
              (thetaCoeff x (p.1 - 1) * thetaCoeff x p.2)) • (X ^ p.1 * Y ^ p.2) +
          (if p.2 = 0 then 0 else
            (x - x⁻¹) ^ 2 * x ^ n / (x ^ (n + 1) - (x ^ (n + 1))⁻¹) *
              (thetaCoeff x p.1 * thetaCoeff x (p.2 - 1) * ((x ^ 2)⁻¹) ^ p.1)) •
            (X ^ p.1 * Y ^ p.2) := by
      rintro ⟨i, j⟩ hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [← add_smul]
      congr 1
      rcases i with _ | s <;> rcases j with _ | t
      · simp at hp
      · obtain rfl : n = t := by simp at hp; omega
        simp [thetaCoeff_succ]
        ring
      · obtain rfl : n = s := by omega
        simp [thetaCoeff_succ]
        ring
      · obtain rfl : n = s + t + 1 := by omega
        simp only [Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
        rw [thetaCoeff_pascal x hx hgen s t]
        ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ' (f := fun p => (if p.2 = 0 then (0 : K) else _) • _)]
    simp only [if_true, zero_smul, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      if_false, Nat.add_sub_cancel]

/-- Regrouping a double sum over `i, j < N` by `p = i + j`, when the terms with `i + j ≥ N`
vanish.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem sum_range_sum_range_eq_sum_antidiagonal {M : Type*} [AddCommMonoid M] (N : ℕ)
    (g : ℕ → ℕ → M) (hg : ∀ i j, N ≤ i + j → g i j = 0) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, g i j =
      ∑ p ∈ Finset.range N, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p, g q.1 q.2 := by
  rw [Finset.sum_comm' (t' := (Finset.range N ×ˢ Finset.range N).filter
      (fun q : ℕ × ℕ => q.1 + q.2 < N)) (s' := fun q => {q.1 + q.2})
      (by
        intro p q
        simp only [Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal,
          Finset.mem_singleton, Finset.mem_filter, Finset.mem_product]
        constructor <;> intro h <;> omega)]
  simp only [Finset.sum_singleton]
  rw [← Finset.sum_product', Finset.sum_filter_of_ne]
  intro q _ hq
  by_contra h
  exact hq (hg _ _ (by omega))

end Cabling

section Braid

variable {k : Type*} [Field k]

open SlTwoModule

/-- With `X = F ⊗ K⁻¹` and `Y = 1 ⊗ F` (so `X + Y = Δ_V(F)`): `Y X = w^{-2} X Y`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem comulF_parts_comm (D : _root_.CartanDatum Unit) (N : ℕ) :
    TensorProduct.map 1 (rep k D N (F ())) *
        TensorProduct.map (rep k D N (F ())) (rep k D N (K (-(1 : Matrix Unit Unit ℤ) ()))) =
      (((param (k := k) D : RatFunc k)) ^ 2)⁻¹ •
        (TensorProduct.map (rep k D N (F ())) (rep k D N (K (-(1 : Matrix Unit Unit ℤ) ()))) *
          TensorProduct.map 1 (rep k D N (F ()))) := by
  rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, one_mul, mul_one, rep_Km_mul_F,
    TensorProduct.map_smul_right, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 (param (k := k) D).ne_zero), one_smul]

end Braid

end QuantumGroup.SlTwoYangBaxter
