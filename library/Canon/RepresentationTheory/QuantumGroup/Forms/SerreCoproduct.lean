import Canon.RepresentationTheory.QuantumGroup.Forms.UqAt
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

noncomputable section

namespace QBinomialFormula

open Finset

variable {R : Type*} [CommRing R]

/-- `[n choose 0]_q = 1`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.2, p. 36.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
@[simp] theorem qBinomialNat_zero_right (q : Rˣ) (n : ℕ) : qBinomialNat q n 0 = 1 := by
  cases n <;> rfl

/-- The q-Pascal rule `[n+1 choose i+1]_q = [n choose i]_q + q^{i+1} [n choose i+1]_q`, with the
power of `q` taken in `R`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.2, p. 36.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem qBinomialNat_succ_succ (q : Rˣ) (n i : ℕ) :
    qBinomialNat q (n + 1) (i + 1) =
      qBinomialNat q n i + (q : R) ^ (i + 1) * qBinomialNat q n (i + 1) := by
  rw [qBinomialNat, Units.val_pow_eq_pow_val]

/-- `[n choose i]_q = 0` for `n < i`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.2, p. 36.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem qBinomialNat_eq_zero_of_lt (q : Rˣ) {n i : ℕ} (h : n < i) : qBinomialNat q n i = 0 := by
  induction n generalizing i with
  | zero => obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0); rfl
  | succ n ih =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [qBinomialNat_succ_succ, ih (by omega), ih (by omega), mul_zero, add_zero]

/-- The second q-Pascal rule, multiplied out:
`q^k [n+1 choose k+1]_q = q^n [n choose k]_q + q^k [n choose k+1]_q`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.2, p. 36.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem qBinomialNat_succ_succ' (q : Rˣ) : ∀ n k : ℕ,
    (q : R) ^ k * qBinomialNat q (n + 1) (k + 1) =
      (q : R) ^ n * qBinomialNat q n k + (q : R) ^ k * qBinomialNat q n (k + 1) := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero =>
      rw [qBinomialNat_succ_succ, qBinomialNat_eq_zero_of_lt q (by norm_num : 0 < 1)]
      simp
    | succ j =>
      rw [qBinomialNat_eq_zero_of_lt q (by omega : 1 < j + 1 + 1),
        qBinomialNat_eq_zero_of_lt q (by omega : 0 < j + 1),
        qBinomialNat_eq_zero_of_lt q (by omega : 0 < j + 1 + 1)]
      simp
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      have e1 := qBinomialNat_succ_succ q (n + 1) 0
      have e2 := qBinomialNat_succ_succ q n 0
      have i0 := ih 0
      simp only [qBinomialNat_zero_right, pow_zero, one_mul, zero_add, pow_one, mul_one] at *
      linear_combination e1 + (q : R) * i0 - e2
    | succ j =>
      have e0 := qBinomialNat_succ_succ q (n + 1) (j + 1)
      have e1 := qBinomialNat_succ_succ q n j
      have e2 := qBinomialNat_succ_succ q n (j + 1)
      have ia := ih j
      have ib := ih (j + 1)
      linear_combination (q : R) ^ (j + 1) * e0 + (q : R) * ia + (q : R) ^ (j + 2) * ib -
        (q : R) ^ (n + 1) * e1 - (q : R) ^ (j + 1) * e2

/-- The Gaussian binomial at `q⁻¹`, multiplied out:
`q^{kn} [n choose k]_{q⁻¹} = q^{k²} [n choose k]_q`, that is
`[n choose k]_{q⁻¹} = q^{-k(n-k)} [n choose k]_q`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.2, p. 36.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem qBinomialNat_inv (q : Rˣ) : ∀ n k : ℕ,
    (q : R) ^ (k * n) * qBinomialNat q⁻¹ n k = (q : R) ^ (k * k) * qBinomialNat q n k := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => simp
    | succ j =>
      rw [qBinomialNat_eq_zero_of_lt _ (by omega : 0 < j + 1),
        qBinomialNat_eq_zero_of_lt _ (by omega : 0 < j + 1), mul_zero, mul_zero]
  | succ n ih =>
    intro k
    cases k with
    | zero => simp
    | succ j =>
      have f0 := qBinomialNat_succ_succ q⁻¹ n j
      have ia := ih j
      have ib := ih (j + 1)
      have p := qBinomialNat_succ_succ' q n j
      have hw : (q : R) ^ (j + 1) * ((q⁻¹ : Rˣ) : R) ^ (j + 1) = 1 := by
        rw [← mul_pow, Units.mul_inv, one_pow]
      linear_combination (q : R) ^ ((j + 1) * (n + 1)) * f0 +
        (q : R) ^ ((j + 1) * n) * qBinomialNat q⁻¹ n (j + 1) * hw +
        (q : R) ^ (n + j + 1) * ia + ib - (q : R) ^ (j * j + j + 1) * p

/-- The balanced binomial is symmetric under `v ↔ v⁻¹`:
`balancedBinomial v⁻¹ n r = balancedBinomial v n r`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.2, p. 36.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem balancedBinomial_inv (v : Rˣ) (n r : ℕ) :
    balancedBinomial v⁻¹ n r = balancedBinomial v n r := by
  rw [balancedBinomial, balancedBinomial,
    show qBinomial (v⁻¹ ^ 2) n r = qBinomialNat (v⁻¹ ^ 2) n r from rfl,
    show qBinomial (v ^ 2) n r = qBinomialNat (v ^ 2) n r from rfl, inv_pow]
  rcases Nat.lt_or_ge n r with h | h
  · rw [qBinomialNat_eq_zero_of_lt _ h, qBinomialNat_eq_zero_of_lt _ h, mul_zero, mul_zero]
  obtain ⟨m, rfl⟩ : ∃ m, n = r + m := ⟨n - r, by omega⟩
  have key := qBinomialNat_inv (v ^ 2) (r + m) r
  have e : ((r + m : ℕ) : ℤ) - r = (m : ℤ) := by push_cast; ring
  rw [e, show -((r : ℤ) * m) = -((r * m : ℕ) : ℤ) by push_cast; ring, inv_zpow', neg_neg,
    zpow_natCast, zpow_neg, zpow_natCast, Units.eq_inv_mul_iff_mul_eq, ← mul_assoc,
    ← Units.val_mul, ← pow_add]
  have hu : IsUnit ((((v ^ 2 : Rˣ) : R)) ^ (r * r)) := (Units.isUnit _).pow _
  apply hu.mul_left_cancel
  rw [← mul_assoc, ← key]
  simp only [Units.val_pow_eq_pow_val]
  ring

variable {A : Type*} [Ring A] [Algebra R A]

/-- If `y x = q • (x y)` then `y x^i = q^i • (x^i y)`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.4, p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem mul_pow_of_mul_eq_smul {q : R} {x y : A} (h : y * x = q • (x * y)) (i : ℕ) :
    y * x ^ i = q ^ i • (x ^ i * y) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
      ← mul_assoc, pow_succ]

/-- The q-binomial formula: for a unit `q` of a commutative ring `R` and `x y` in an `R`-algebra
with `y x = q • (x y)`, `(x + y)^n = ∑_{i ≤ n} [n choose i]_q • (x^i y^{n-i})`, the Gaussian
binomial being `qBinomialNat`. At `q = 1` it is the binomial theorem for commuting elements.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.4, p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem add_pow_of_mul_eq_smul (q : Rˣ) {x y : A} (h : y * x = (q : R) • (x * y)) (n : ℕ) :
    (x + y) ^ n =
      ∑ i ∈ Finset.range (n + 1), qBinomialNat q n i • (x ^ i * y ^ (n - i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, Finset.mul_sum, Finset.sum_range_succ' _ (n + 1)]
    simp only [qBinomialNat_succ_succ, add_smul, Finset.sum_add_distrib, add_mul,
      mul_smul_comm, ← mul_assoc, mul_pow_of_mul_eq_smul h, ← pow_succ', smul_mul_assoc]
    simp only [smul_add, Finset.sum_add_distrib, smul_smul, Nat.succ_sub_succ, mul_assoc,
      ← pow_succ']
    rw [add_assoc]
    congr 1
    rw [Finset.sum_range_succ' (fun i => (qBinomialNat q n i * (q : R) ^ i) • _),
      Finset.sum_range_succ (fun i => ((q : R) ^ (i + 1) * qBinomialNat q n (i + 1)) • _),
      qBinomialNat_eq_zero_of_lt q (Nat.lt_succ_self n), mul_zero, zero_smul, add_zero]
    simp only [qBinomialNat_zero_right, pow_zero, mul_one, one_smul, one_mul, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [mul_comm, show n - (i + 1) + 1 = n - i by omega]

/-- The q-binomial formula in balanced form: for a unit `v` of a commutative ring `R` and `x y` in
an `R`-algebra with `y x = v² • (x y)`,
`(x + y)^n = ∑_{i ≤ n} v^{i(n-i)} [n choose i] • (x^i y^{n-i})`, the binomial being
`balancedBinomial v n i = v^{-i(n-i)} [n choose i]_{v²}` (the passage's `[n choose i]_α` at
`v_α = v`).

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.2 and §3.1.4, pdf pp. 36–37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem add_pow_of_mul_eq_sq_smul (v : Rˣ) {x y : A}
    (h : y * x = ((v ^ 2 : Rˣ) : R) • (x * y)) (n : ℕ) :
    (x + y) ^ n = ∑ i ∈ Finset.range (n + 1),
      (((v ^ ((i : ℤ) * ((n : ℤ) - i)) : Rˣ) : R) * balancedBinomial v n i) •
        (x ^ i * y ^ (n - i)) := by
  rw [add_pow_of_mul_eq_smul (v ^ 2) h n]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [balancedBinomial, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
    Units.val_one, one_mul]
  rfl

/-- One step of the twisted adjoint action:
`∑_{r ≤ n+1} c_r(t) X^{n+1-r} Y X^r = ∑_{r ≤ n} c_r(w² t) X^{n-r} (X Y - t Y X) X^r`, where
`c_r(m,t) = (-1)^r w^{r(r-1)} t^r [m choose r]_{w²}`, taken as `c_r(n+1,t)` on the left and
`c_r(n,w² t)` on the right.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.3, p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem twistedSum_succ (w : Rˣ) (X Y : A) (t : R) (n : ℕ) :
    ∑ r ∈ range (n + 2), ((-1 : R) ^ r * (w : R) ^ (r * (r - 1)) * t ^ r *
        qBinomialNat (w ^ 2) (n + 1) r) • (X ^ (n + 1 - r) * Y * X ^ r) =
      ∑ r ∈ range (n + 1), ((-1 : R) ^ r * (w : R) ^ (r * (r - 1)) * ((w : R) ^ 2 * t) ^ r *
        qBinomialNat (w ^ 2) n r) • (X ^ (n - r) * (X * Y - t • (Y * X)) * X ^ r) := by
  set c : ℕ → R := fun r => (-1 : R) ^ r * (w : R) ^ (r * (r - 1)) * ((w : R) ^ 2 * t) ^ r *
    qBinomialNat (w ^ 2) n r with hc
  have hR : ∀ r ∈ range (n + 1), c r • (X ^ (n - r) * (X * Y - t • (Y * X)) * X ^ r) =
      c r • (X ^ (n + 1 - r) * Y * X ^ r) - (c r * t) • (X ^ (n - r) * Y * X ^ (r + 1)) := by
    intro r hr
    rw [mem_range] at hr
    rw [show n + 1 - r = n - r + 1 by omega, mul_sub, sub_mul, smul_sub, mul_smul_comm,
      smul_mul_assoc, smul_smul, pow_succ, pow_succ']
    simp only [mul_assoc]
  rw [sum_congr rfl hR, sum_sub_distrib, sum_range_succ' _ (n + 1),
    sum_range_succ' (fun r => c r • (X ^ (n + 1 - r) * Y * X ^ r))]
  simp only [qBinomialNat_succ_succ, mul_add, add_smul, sum_add_distrib]
  rw [sum_range_succ (fun s => ((-1 : R) ^ (s + 1) * (w : R) ^ ((s + 1) * (s + 1 - 1)) *
      t ^ (s + 1) * (((w ^ 2 : Rˣ) : R) ^ (s + 1) * qBinomialNat (w ^ 2) n (s + 1))) • _),
    qBinomialNat_eq_zero_of_lt _ (Nat.lt_succ_self n), mul_zero, mul_zero, zero_smul, add_zero]
  have hA : ∑ s ∈ range (n + 1), ((-1 : R) ^ (s + 1) * (w : R) ^ ((s + 1) * (s + 1 - 1)) *
      t ^ (s + 1) * qBinomialNat (w ^ 2) n s) • (X ^ (n + 1 - (s + 1)) * Y * X ^ (s + 1)) =
      -∑ r ∈ range (n + 1), (c r * t) • (X ^ (n - r) * Y * X ^ (r + 1)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [← neg_smul]
    congr 1
    · have e : (w : R) ^ ((s + 1) * (s + 1 - 1)) =
          (w : R) ^ (s * (s - 1)) * ((w : R) ^ 2) ^ s := by
        rw [← pow_mul, ← pow_add]
        congr 1
        cases s with
        | zero => simp
        | succ k => simp only [Nat.add_sub_cancel]; ring
      rw [e]
      simp only [hc]
      ring
    · rw [Nat.add_sub_add_right]
  have hB : ∑ s ∈ range n, ((-1 : R) ^ (s + 1) * (w : R) ^ ((s + 1) * (s + 1 - 1)) *
      t ^ (s + 1) * (((w ^ 2 : Rˣ) : R) ^ (s + 1) * qBinomialNat (w ^ 2) n (s + 1))) •
        (X ^ (n + 1 - (s + 1)) * Y * X ^ (s + 1)) =
      ∑ s ∈ range n, c (s + 1) • (X ^ (n + 1 - (s + 1)) * Y * X ^ (s + 1)) := by
    refine sum_congr rfl fun s _ => ?_
    congr 1
    simp only [hc, Units.val_pow_eq_pow_val]
    ring
  rw [hA, hB]
  simp only [hc, pow_zero, zero_mul, mul_one, qBinomialNat_zero_right, Nat.sub_zero]
  abel

/-- If `x' x = w² • (x x')` and `x' Y = t • (Y x')`, the twisted sum
`∑_{r ≤ n} (-1)^r w^{r(r-1)} t^r [n choose r]_{w²} X^{n-r} Y X^r` takes the same value at
`X = x + x'` as at `X = x`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.3 and §3.1.4, pdf p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem twistedSum_add (w : Rˣ) {x x' : A} (hxx : x' * x = ((w ^ 2 : Rˣ) : R) • (x * x')) :
    ∀ (n : ℕ) (t : R) (Y : A), x' * Y = t • (Y * x') →
      ∑ r ∈ range (n + 1), ((-1 : R) ^ r * (w : R) ^ (r * (r - 1)) * t ^ r *
          qBinomialNat (w ^ 2) n r) • ((x + x') ^ (n - r) * Y * (x + x') ^ r) =
        ∑ r ∈ range (n + 1), ((-1 : R) ^ r * (w : R) ^ (r * (r - 1)) * t ^ r *
          qBinomialNat (w ^ 2) n r) • (x ^ (n - r) * Y * x ^ r) := by
  intro n
  induction n with
  | zero => intro t Y _; simp
  | succ n ih =>
    intro t Y hY
    rw [twistedSum_succ, twistedSum_succ]
    have h1 : (x + x') * Y - t • (Y * (x + x')) = x * Y - t • (Y * x) := by
      rw [add_mul, mul_add, hY, smul_add]
      abel
    rw [h1]
    apply ih
    rw [Units.val_pow_eq_pow_val] at hxx
    simp only [mul_sub, sub_mul, ← mul_assoc, mul_smul_comm, smul_mul_assoc, hxx]
    simp only [mul_assoc, hY, mul_smul_comm, smul_mul_assoc, smul_smul, smul_sub]
    simp only [← mul_assoc, hxx, mul_smul_comm, smul_smul]
    module

/-- The quantum Serre element (52) with `r = N`, that is `a = 1 - N`, as a twisted sum:
`∑_{s ≤ N} (-1)^s [N choose s]_w X^{N-s} Y X^s` is the sum of `twistedSum_succ` at `t = w^{1-N}`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.3, p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem serreSum_eq_twistedSum (w : Rˣ) (X Y : A) (N : ℕ) :
    QuantumGroup.serreSum w (1 - N) X Y =
      ∑ r ∈ range (N + 1), ((-1 : R) ^ r * (w : R) ^ (r * (r - 1)) *
        ((w ^ (1 - (N : ℤ)) : Rˣ) : R) ^ r * qBinomialNat (w ^ 2) N r) •
          (X ^ (N - r) * Y * X ^ r) := by
  have hN : (1 - (1 - (N : ℤ))).toNat = N := by simp
  simp only [QuantumGroup.serreSum, hN]
  refine sum_congr rfl fun r _ => ?_
  congr 1
  rw [balancedBinomial, show qBinomial (w ^ 2) (N : ℤ) r = qBinomialNat (w ^ 2) N r from rfl]
  have e : (w ^ (-((r : ℤ) * ((N : ℤ) - r))) : Rˣ) =
      w ^ (r * (r - 1)) * (w ^ (1 - (N : ℤ))) ^ r := by
    rw [← zpow_natCast w, ← zpow_natCast (w ^ (1 - (N : ℤ))), ← zpow_mul, ← zpow_add]
    congr 1
    cases r with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; push_cast; ring
  rw [e, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  ring

/-- The quantum Serre element of a sum: for a unit `v` of a commutative ring `R`, `a : ℤ` and
elements `x, x', y, y'` of an `R`-algebra with `x' x = v² • (x x')`, `x' y = v^a • (y x')` and
`y' x = v^a • (x y')`,
`serreSum v a (x + x') (y + y') = serreSum v a x y + serreSum v a x' y'`.
With `x = E_α ⊗ 1`, `x' = K_α ⊗ E_α`, `y = E_β ⊗ 1`, `y' = K_β ⊗ E_β`, `v = v_α` and
`a = (β, α)/d_α`, the hypotheses are what (50) gives for `K_α = exp(hH_α/2)` (argued, not proved
here); the conclusion
computes the image under `Δ` of the left side of (52).

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.3 and §3.1.4, pdf p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem serreSum_add (v : Rˣ) (a : ℤ) {x x' y y' : A}
    (hxx : x' * x = ((v ^ 2 : Rˣ) : R) • (x * x'))
    (hxy : x' * y = ((v ^ a : Rˣ) : R) • (y * x'))
    (hyx : y' * x = ((v ^ a : Rˣ) : R) • (x * y')) :
    QuantumGroup.serreSum v a (x + x') (y + y') =
      QuantumGroup.serreSum v a x y + QuantumGroup.serreSum v a x' y' := by
  have hlin : ∀ X Y Y' : A, QuantumGroup.serreSum v a X (Y + Y') =
      QuantumGroup.serreSum v a X Y + QuantumGroup.serreSum v a X Y' := by
    intro X Y Y'
    simp only [QuantumGroup.serreSum, mul_add, add_mul, smul_add, sum_add_distrib]
  rw [hlin]
  rcases le_or_gt a 1 with ha | ha
  · obtain ⟨N, rfl⟩ : ∃ N : ℕ, a = 1 - N := ⟨(1 - a).toNat, by omega⟩
    have hinv : ∀ X Y : A, QuantumGroup.serreSum v (1 - N) X Y =
        QuantumGroup.serreSum v⁻¹ (1 - N) X Y := by
      intro X Y
      simp only [QuantumGroup.serreSum, balancedBinomial_inv]
    have hxx' : x * x' = (((v⁻¹) ^ 2 : Rˣ) : R) • (x' * x) := by
      rw [hxx, smul_smul, ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow, Units.val_one,
        one_smul]
    have hy' : x * y' = (((v⁻¹) ^ (1 - (N : ℤ)) : Rˣ) : R) • (y' * x) := by
      rw [hyx, smul_smul, ← Units.val_mul, inv_zpow', ← zpow_add, neg_add_cancel, zpow_zero,
        Units.val_one, one_smul]
    congr 1
    · rw [serreSum_eq_twistedSum, serreSum_eq_twistedSum]
      exact twistedSum_add v hxx N _ y hxy
    · rw [hinv, hinv, serreSum_eq_twistedSum, serreSum_eq_twistedSum, add_comm x x']
      exact twistedSum_add v⁻¹ hxx' N _ y' hy'
  · have h0 : (1 - a).toNat = 0 := by omega
    have hb : balancedBinomial v ((0 : ℕ) : ℤ) 0 = 1 := by
      rw [balancedBinomial, show qBinomial (v ^ 2) ((0 : ℕ) : ℤ) 0 = qBinomialNat (v ^ 2) 0 0
        from rfl]
      simp
    have h1 : ∀ X Y : A, QuantumGroup.serreSum v a X Y = Y := by
      intro X Y
      simp only [QuantumGroup.serreSum, h0, zero_add, sum_range_one, pow_zero, hb, mul_one,
        one_mul, one_smul, Nat.zero_sub]
    rw [h1, h1, h1, h1]

/-- The quantum Serre element commutes with algebra maps.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.3, p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem map_serreSum {B : Type*} [Ring B] [Algebra R B] (f : A →ₐ[R] B) (v : Rˣ) (a : ℤ)
    (x y : A) : f (QuantumGroup.serreSum v a x y) = QuantumGroup.serreSum v a (f x) (f y) := by
  simp only [QuantumGroup.serreSum, map_sum, map_smul, map_mul, map_pow]

open scoped TensorProduct in
/-- The quantum Serre element of `x_α ⊗ 1 + k_α ⊗ x_α` and `x_β ⊗ 1 + k_β ⊗ x_β` in `A ⊗ A`:
if `k_α x_α = v² • (x_α k_α)`, `k_α x_β = v^a • (x_β k_α)`, `k_β x_α = v^a • (x_α k_β)` and
`k_α k_β = k_β k_α`, then with `u = serreSum v a x_α x_β` and `N = 1 - a` (for `a ≤ 1`),
`serreSum v a (x_α ⊗ 1 + k_α ⊗ x_α) (x_β ⊗ 1 + k_β ⊗ x_β) = u ⊗ 1 + k_α^N k_β ⊗ u`.
This is the image of the left side of (52) under the comultiplication
`Δ(E_α) = E_α ⊗ 1 + K_α ⊗ E_α` of §3.1.4; which lies in the ideal of `A ⊗ A` generated by
`u ⊗ 1`, `1 ⊗ u`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.3 and §3.1.4, pdf p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem serreSum_tmul (v : Rˣ) (a : ℤ) {xi xj ki kj : A}
    (hii : ki * xi = ((v ^ 2 : Rˣ) : R) • (xi * ki))
    (hij : ki * xj = ((v ^ a : Rˣ) : R) • (xj * ki))
    (hji : kj * xi = ((v ^ a : Rˣ) : R) • (xi * kj)) (hk : ki * kj = kj * ki) :
    QuantumGroup.serreSum v a (xi ⊗ₜ[R] (1 : A) + ki ⊗ₜ[R] xi)
        (xj ⊗ₜ[R] (1 : A) + kj ⊗ₜ[R] xj) =
      QuantumGroup.serreSum v a xi xj ⊗ₜ[R] (1 : A) +
        (ki ^ (1 - a).toNat * kj) ⊗ₜ[R] QuantumGroup.serreSum v a xi xj := by
  have e1 : (ki ⊗ₜ[R] xi) * (xi ⊗ₜ[R] (1 : A)) =
      ((v ^ 2 : Rˣ) : R) • ((xi ⊗ₜ[R] (1 : A)) * (ki ⊗ₜ[R] xi)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hii, mul_one,
      one_mul, TensorProduct.smul_tmul']
  have e2 : (ki ⊗ₜ[R] xi) * (xj ⊗ₜ[R] (1 : A)) =
      ((v ^ a : Rˣ) : R) • ((xj ⊗ₜ[R] (1 : A)) * (ki ⊗ₜ[R] xi)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hij, mul_one,
      one_mul, TensorProduct.smul_tmul']
  have e3 : (kj ⊗ₜ[R] xj) * (xi ⊗ₜ[R] (1 : A)) =
      ((v ^ a : Rˣ) : R) • ((xi ⊗ₜ[R] (1 : A)) * (kj ⊗ₜ[R] xj)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hji, mul_one,
      one_mul, TensorProduct.smul_tmul']
  rw [serreSum_add v a e1 e2 e3]
  congr 1
  · have := map_serreSum (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := A))
      v a xi xj
    simpa only [Algebra.TensorProduct.includeLeft_apply] using this.symm
  · simp only [QuantumGroup.serreSum, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_sum, TensorProduct.tmul_smul]
    refine sum_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    congr 2
    have hc : Commute kj ki := hk.symm
    rw [mul_assoc, (hc.pow_right r).eq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]

open scoped TensorProduct in
/-- The mirror form, for `Δ(F_α) = F_α ⊗ K_α⁻¹ + 1 ⊗ F_α`: if `l_α f_α = v² • (f_α l_α)`,
`l_α f_β = v^a • (f_β l_α)`, `l_β f_α = v^a • (f_α l_β)` and `l_α l_β = l_β l_α`, then with
`u = serreSum v a f_α f_β` and `N = 1 - a` (for `a ≤ 1`),
`serreSum v a (f_α ⊗ l_α + 1 ⊗ f_α) (f_β ⊗ l_β + 1 ⊗ f_β) = u ⊗ l_α^N l_β + 1 ⊗ u`.
At `f = F`, `l = K⁻¹` the hypotheses are what (50) gives (`K_α⁻¹ F_β K_α = v^{(α,β)} F_β`; argued,
not proved here), and
the conclusion is the image of the left side of (53) under `Δ`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.3 and §3.1.4, pdf p. 37.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem serreSum_tmul_right (v : Rˣ) (a : ℤ) {fi fj li lj : A}
    (hii : li * fi = ((v ^ 2 : Rˣ) : R) • (fi * li))
    (hij : li * fj = ((v ^ a : Rˣ) : R) • (fj * li))
    (hji : lj * fi = ((v ^ a : Rˣ) : R) • (fi * lj)) (hk : li * lj = lj * li) :
    QuantumGroup.serreSum v a (fi ⊗ₜ[R] li + (1 : A) ⊗ₜ[R] fi)
        (fj ⊗ₜ[R] lj + (1 : A) ⊗ₜ[R] fj) =
      QuantumGroup.serreSum v a fi fj ⊗ₜ[R] (li ^ (1 - a).toNat * lj) +
        (1 : A) ⊗ₜ[R] QuantumGroup.serreSum v a fi fj := by
  have hm := map_serreSum (Algebra.TensorProduct.comm R A A).toAlgHom v a
    (fi ⊗ₜ[R] (1 : A) + li ⊗ₜ[R] fi) (fj ⊗ₜ[R] (1 : A) + lj ⊗ₜ[R] fj)
  rw [serreSum_tmul v a hii hij hji hk] at hm
  simp only [AlgEquiv.coe_toAlgHom, map_add, Algebra.TensorProduct.comm_tmul] at hm
  rw [add_comm (fi ⊗ₜ[R] li), add_comm (fj ⊗ₜ[R] lj), ← hm, add_comm]

end QBinomialFormula
