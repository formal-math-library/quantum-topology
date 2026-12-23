import Canon.Published3.ColoredJones.LargeColour
import Canon.BraidRep.Homological.GenericVerma.Sanity
import Canon.Lemmas.Tilting.RankOneDual
import Canon.Lemmas.QuantumGroup.Sl2RMatrix.Algebra

/-!
# Tests for the large colour R-matrix

The entries are computed for small labels and at numbers; for `q = 1` and labels with the sum `1`
they give the Burau matrix, and for `x = q^n` the vectors `v^0, …, v^(n-1)` split off.  Over any
ring the R-matrix has the inverse that the source's symmetry predicts, and with the weights of the
pivotal element it satisfies the first Reidemeister move.  Over a field it satisfies the
Yang–Baxter equation, and it is the braiding of the Verma module that the library has from another
source, in a rescaled basis.
-/

namespace Published3.LargeColour.Tests

open scoped TensorProduct

section Ring

variable {k : Type*} [CommRing k] (s z : kˣ)

/-- The monomial `x^(a/2) q^(b/2)`. -/
def mono (a b : ℤ) : k :=
  ((z ^ a * s ^ b : kˣ) : k)

theorem mono_mul (a b c d : ℤ) : mono s z a b * mono s z c d = mono s z (a + c) (b + d) := by
  rw [mono, mono, mono, ← Units.val_mul, mul_mul_mul_comm, ← zpow_add, ← zpow_add]

theorem mono_inv (a b : ℤ) : mono s⁻¹ z⁻¹ a b = mono s z (-a) (-b) := by
  rw [mono, mono, inv_zpow', inv_zpow']

theorem mono_zero : mono s z 0 0 = 1 := by
  simp [mono]

theorem coefficient_eq (i j m : ℕ) :
    coefficient s z i j m = QuantumGroup.qBinomial s i m *
      (∏ l ∈ Finset.Icc 1 m, (1 - mono s z (-2) (2 * ((j : ℤ) + l)))) *
      mono s z (-((i : ℤ) - m + j + 1))
        (2 * ((i : ℤ) - m) * j + ((i : ℤ) - m) * m + ((i : ℤ) - m + j + 1)) :=
  rfl

/-- No step: the coefficient is `x^(-(i+j+1)/2) q^(ij + (i+j+1)/2)`. -/
theorem coefficient_zero (i j : ℕ) :
    coefficient s z i j 0 =
      ((z ^ (-((i : ℤ) + j + 1)) * s ^ (2 * (i : ℤ) * j + (i + j + 1)) : kˣ) : k) := by
  simp [coefficient]

/-- No more than `i` steps can leave the label `i`. -/
theorem coefficient_eq_zero {i m : ℕ} (j : ℕ) (h : i < m) : coefficient s z i j m = 0 := by
  rw [coefficient, QuantumGroup.qBinomial_eq_zero_of_lt s h, zero_mul, zero_mul]

/-- The entries of the matrix. -/
theorem rMatrix_apply {i j m : ℕ} (h : m ≤ i) :
    rMatrix s z (j + m, i - m) (i, j) = coefficient s z i j m := by
  rw [rMatrix, if_pos ⟨Nat.le_add_right j m, by simp only; omega⟩]
  simp

/-- `Ř (v^0 ⊗ v^0) = x^(-1/2) q^(1/2) v^0 ⊗ v^0`. -/
theorem rMatrix_zero_zero : rMatrix s z (0, 0) (0, 0) = ((z⁻¹ * s : kˣ) : k) := by
  have h := rMatrix_apply s z (Nat.zero_le 0) (j := 0)
  rw [coefficient_zero] at h
  simpa using h

/-- The entry is zero unless the sum of the labels is kept. -/
theorem rMatrix_eq_zero {i j c d : ℕ} (h : c + d ≠ i + j) : rMatrix s z (c, d) (i, j) = 0 :=
  if_neg fun h' => h h'.2

/-- The second label cannot fall below its old value on its way to the first place. -/
theorem rMatrix_eq_zero_of_lt {i j c d : ℕ} (h : c < j) : rMatrix s z (c, d) (i, j) = 0 :=
  if_neg fun h' => absurd h'.1 (not_le.2 h)

/-- **The Burau matrix**: for `q = 1` and labels with the sum `1` the R-matrix is `x^(-1/2)` times
the matrix with the rows `(1 - t, t^(1/2))` and `(t^(1/2), 0)`, for `t = x⁻¹`. -/
theorem rMatrix_burau (a b : Fin 2) :
    rMatrix 1 z (a, 1 - (a : ℕ)) (b, 1 - (b : ℕ)) = ((z⁻¹ : kˣ) : k) *
      !![0, ((z⁻¹ : kˣ) : k); ((z⁻¹ : kˣ) : k), 1 - ((z⁻¹ ^ 2 : kˣ) : k)] a b := by
  fin_cases a <;> fin_cases b <;> simp [rMatrix, coefficient, pow_two, mul_comm]

/-- **The irreducible modules**: for `x = q^n` no step leads from a label below `n` to one that is
not, so that the vectors `v^0, …, v^(n-1)` span a submodule. -/
theorem coefficient_eq_zero_of_le (n i : ℕ) {j m : ℕ} (h : j < n) (h' : n ≤ j + m) :
    coefficient s (s ^ n) i j m = 0 := by
  have h0 : ∏ l ∈ Finset.Icc 1 m,
      (1 - ((((s ^ n) ^ (-2 : ℤ) * s ^ (2 * ((j : ℤ) + l))) : kˣ) : k)) = 0 := by
    refine Finset.prod_eq_zero (i := n - j) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) ?_
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add, Nat.cast_sub h.le,
      show (n : ℤ) * -2 + 2 * ((j : ℤ) + (n - j)) = 0 by ring, zpow_zero, Units.val_one, sub_self]
  rw [coefficient, h0, mul_zero, zero_mul]

/-- For `x = q^n` the weights of one clockwise turn are `q^((n-1-2a)/2)`. -/
theorem pivotalWeight_natPow (n a : ℕ) :
    pivotalWeight s (s ^ n) 1 a = ((s ^ ((n : ℤ) - 1 - 2 * a) : kˣ) : k) := by
  rw [pivotalWeight, zpow_one, ← zpow_natCast, ← zpow_add]
  congr 2
  ring

/-- **The quantum dimension**: for `x = q^n` the weights of one turn have the sum `[n]`. -/
theorem sum_pivotalWeight (n : ℕ) :
    ∑ a ∈ Finset.range n, pivotalWeight s (s ^ n) 1 a = QuantumGroup.qInt s n := by
  rw [QuantumGroup.qInt_natCast]
  exact Finset.sum_congr rfl fun a _ => pivotalWeight_natPow s n a

/-- The weights of successive turns multiply. -/
theorem pivotalWeight_add (r t : ℤ) (a : ℕ) :
    pivotalWeight s z (r + t) a = pivotalWeight s z r a * pivotalWeight s z t a := by
  rw [pivotalWeight, zpow_add, Units.val_mul, pivotalWeight, pivotalWeight]
/-- The factors `1 - x⁻¹ q^(j+l)` for `l ≤ m`, and those for `m < l ≤ m + n` at the inverse
parameters. -/
theorem prod_inv_mul_prod (j m n : ℕ) :
    (∏ l ∈ Finset.Icc 1 n, (1 - mono s⁻¹ z⁻¹ (-2) (2 * (((j + m : ℕ) : ℤ) + l)))) *
        (∏ l ∈ Finset.Icc 1 m, (1 - mono s z (-2) (2 * ((j : ℤ) + l)))) =
      (-1) ^ n * mono s z (2 * (n : ℤ)) (-((n : ℤ) * (2 * (j + m) + n + 1))) *
        ∏ l ∈ Finset.Icc 1 (m + n), (1 - mono s z (-2) (2 * ((j : ℤ) + l))) := by
  induction n with
  | zero => simp [mono_zero]
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 n), ← add_assoc m n 1,
      Finset.prod_Icc_succ_top (Nat.le_add_left 1 (m + n)), mul_right_comm, ih, mono_inv]
    have h1 : mono s z (2 * ((n + 1 : ℕ) : ℤ))
        (-(((n + 1 : ℕ) : ℤ) * (2 * (j + m) + ((n + 1 : ℕ) : ℤ) + 1))) =
        mono s z (2 * (n : ℤ)) (-((n : ℤ) * (2 * (j + m) + n + 1))) *
          mono s z (- -2) (-(2 * (((j + m : ℕ) : ℤ) + (n + 1 : ℕ)))) := by
      rw [mono_mul]
      congr 1
      push_cast
      ring
    have h2 : mono s z (- -2) (-(2 * (((j + m : ℕ) : ℤ) + (n + 1 : ℕ)))) *
        mono s z (-2) (2 * ((j : ℤ) + (m + n + 1 : ℕ))) = 1 := by
      rw [mono_mul, ← mono_zero s z]
      congr 1
      push_cast
      ring
    rw [h1, pow_succ]
    linear_combination (-(-1) ^ n *
      mono s z (2 * (n : ℤ)) (-((n : ℤ) * (2 * (j + m) + n + 1))) *
      ∏ l ∈ Finset.Icc 1 (m + n), (1 - mono s z (-2) (2 * ((j : ℤ) + l)))) * h2

/-- Two successive coefficients, the second one at the inverse parameters: the two products
combine to one that depends on the sum `m + n` of the steps only. -/
theorem coefficient_mul_coefficient_inv (r j m n : ℕ) :
    coefficient s⁻¹ z⁻¹ (r + n) (j + m) n * coefficient s z (r + n + m) j m =
      (-1) ^ n * mono s z 0 ((m : ℤ) * (m + n - 1)) * QuantumGroup.qBinomial s (m + n) m *
        (QuantumGroup.qBinomial s (r + n + m) r *
          (∏ l ∈ Finset.Icc 1 (m + n), (1 - mono s z (-2) (2 * ((j : ℤ) + l)))) *
          mono s z ((m : ℤ) + n) (-(((m : ℤ) + n) * (r + m + n)))) := by
  have hbin : QuantumGroup.qBinomial s (r + n) n * QuantumGroup.qBinomial s (r + n + m) m =
      QuantumGroup.qBinomial s (m + n) m * QuantumGroup.qBinomial s (r + n + m) r := by
    have h := QuantumGroup.qBinomial_mul_qBinomial_add s r n m
    have h1 := QuantumGroup.qBinomial_symm s (show m ≤ r + n + m by omega)
    have h2 := QuantumGroup.qBinomial_symm s (show m ≤ m + n by omega)
    rw [Nat.add_sub_cancel] at h1
    rw [Nat.add_sub_cancel_left] at h2
    rw [h1, add_comm n m, h2] at h
    exact h
  have hpow : mono s z (- -(((r + n : ℕ) : ℤ) - n + (j + m : ℕ) + 1))
      (-(2 * (((r + n : ℕ) : ℤ) - n) * (j + m : ℕ) + (((r + n : ℕ) : ℤ) - n) * n +
        (((r + n : ℕ) : ℤ) - n + (j + m : ℕ) + 1))) *
      mono s z (-(((r + n + m : ℕ) : ℤ) - m + j + 1))
        (2 * (((r + n + m : ℕ) : ℤ) - m) * j + (((r + n + m : ℕ) : ℤ) - m) * m +
          (((r + n + m : ℕ) : ℤ) - m + j + 1)) *
      mono s z (2 * (n : ℤ)) (-((n : ℤ) * (2 * (j + m) + n + 1))) =
      mono s z 0 ((m : ℤ) * (m + n - 1)) *
        mono s z ((m : ℤ) + n) (-(((m : ℤ) + n) * (r + m + n))) := by
    rw [mono_mul, mono_mul, mono_mul]
    congr 1 <;> push_cast <;> ring
  have hprod := prod_inv_mul_prod s z j m n
  rw [coefficient_eq, coefficient_eq, QuantumGroup.qBinomial_inv, mono_inv s z (-_)]
  generalize (∏ l ∈ Finset.Icc 1 n,
    (1 - mono s⁻¹ z⁻¹ (-2) (2 * (((j + m : ℕ) : ℤ) + l)))) = P₁ at hprod ⊢
  generalize (∏ l ∈ Finset.Icc 1 m, (1 - mono s z (-2) (2 * ((j : ℤ) + l)))) = P₂ at hprod ⊢
  generalize (∏ l ∈ Finset.Icc 1 (m + n), (1 - mono s z (-2) (2 * ((j : ℤ) + l)))) = P at hprod ⊢
  generalize mono s z (- -(((r + n : ℕ) : ℤ) - n + (j + m : ℕ) + 1)) _ = A at hpow ⊢
  generalize mono s z (-(((r + n + m : ℕ) : ℤ) - m + j + 1)) _ = B at hpow ⊢
  generalize mono s z (2 * (n : ℤ)) _ = E at hprod hpow
  linear_combination (P₁ * P₂ * A * B) * hbin +
    (QuantumGroup.qBinomial s (m + n) m * QuantumGroup.qBinomial s (r + n + m) r * A * B) * hprod +
    (QuantumGroup.qBinomial s (m + n) m * QuantumGroup.qBinomial s (r + n + m) r * (-1) ^ n * P) *
      hpow

/-- The alternating sum of Gauss. -/
theorem sum_alternating (M : ℕ) :
    ∑ m ∈ Finset.range (M + 1), (-1 : k) ^ (M - m) * mono s z 0 ((m : ℤ) * (M - 1)) *
      QuantumGroup.qBinomial s M m = if M = 0 then 1 else 0 := by
  rcases M with _ | M
  · simp [mono_zero]
  · have h := QuantumGroup.Sl2RMatrix.sum_neg_one_pow_mul_qBinomial (R := k) s⁻¹ M
    rw [if_neg M.succ_ne_zero, ← mul_zero ((-1 : k) ^ (M + 1)), ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ M + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    have h1 : mono s z 0 ((m : ℤ) * ((M + 1 : ℕ) - 1)) = ((s⁻¹⁻¹ : kˣ) : k) ^ (M * m) := by
      rw [mono, zpow_zero, one_mul, inv_inv, ← Units.val_pow_eq_pow_val, ← zpow_natCast]
      congr 2
      push_cast
      ring
    have h2 : (-1 : k) ^ (M + 1 - m) = (-1) ^ (M + 1) * (-1) ^ m := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hm'
      rw [hn, Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← pow_add, ← two_mul, pow_mul,
        neg_one_sq, one_pow, one_mul]
    rw [h1, h2, QuantumGroup.qBinomial_inv]
    ring

/-- **The inverse R-matrix** is the R-matrix at `q⁻¹` and `x⁻¹`, with the two tensor factors
exchanged before and after. -/
theorem sum_rMatrix_inv_mul_rMatrix (i j i' j' : ℕ) :
    ∑ c ∈ Finset.antidiagonal (i + j),
      rMatrix s⁻¹ z⁻¹ (j', i') (c.2, c.1) * rMatrix s z c (i, j) =
      if (i', j') = (i, j) then 1 else 0 := by
  by_cases h : j' + i' = i + j ∧ j ≤ j'
  · obtain ⟨hsum, hle⟩ := h
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hle
    obtain rfl : i = i' + M := by omega
    have hM : ((i', j + M) = (i' + M, j)) = (M = 0) := by
      simp [Prod.ext_iff]
    rw [← Finset.sum_of_injOn (s := Finset.range (M + 1))
      (f := fun m => coefficient s⁻¹ z⁻¹ (i' + (M - m)) (j + m) (M - m) *
        coefficient s z (i' + M) j m) fun m => (j + m, i' + (M - m))]
    · have hterm : ∀ m ∈ Finset.range (M + 1),
          coefficient s⁻¹ z⁻¹ (i' + (M - m)) (j + m) (M - m) * coefficient s z (i' + M) j m =
          ((-1 : k) ^ (M - m) * mono s z 0 ((m : ℤ) * (M - 1)) * QuantumGroup.qBinomial s M m) *
            (QuantumGroup.qBinomial s (i' + M) i' *
              (∏ l ∈ Finset.Icc 1 M, (1 - mono s z (-2) (2 * ((j : ℤ) + l)))) *
              mono s z (M : ℤ) (-((M : ℤ) * (i' + M)))) := by
        intro m hm
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
        have h := coefficient_mul_coefficient_inv s z i' j m n
        rw [Nat.add_sub_cancel_left]
        rw [show i' + n + m = i' + (m + n) by omega] at h
        rw [h]
        push_cast
        ring_nf
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_alternating]
      simp only [hM]
      split_ifs with h0
      · subst h0
        simp [mono_zero, QuantumGroup.qBinomial_self]
      · rw [zero_mul]
    · intro a _ b _ hab
      simpa using congrArg Prod.fst hab
    · intro m hm
      have := Finset.mem_range.1 hm
      simp only [Finset.mem_coe, Finset.mem_antidiagonal]
      omega
    · rintro ⟨c, d⟩ hc hnot
      have hcd : c + d = i' + M + j := Finset.mem_antidiagonal.1 hc
      by_contra hne
      have h1 := left_ne_zero_of_mul hne
      have h2 := right_ne_zero_of_mul hne
      simp only [rMatrix, ne_eq, ite_eq_right_iff, not_forall] at h1 h2
      obtain ⟨⟨h1, -⟩, -⟩ := h1
      obtain ⟨⟨h2, -⟩, -⟩ := h2
      refine hnot ⟨c - j, by simp; omega, ?_⟩
      simp only [Prod.mk.injEq]
      omega
    · intro m hm
      have hm' := Finset.mem_range.1 hm
      simp only
      congr 1
      · rw [rMatrix, if_pos]
        · congr 1
          simp only
          omega
        · simp only
          omega
      · rw [rMatrix, if_pos]
        · simp
        · simp only
          omega
  · rw [if_neg fun h' => h (by simp only [Prod.mk.injEq] at h'; omega)]
    refine Finset.sum_eq_zero fun c hc => ?_
    have hcd := Finset.mem_antidiagonal.1 hc
    by_contra hne
    have h1 := left_ne_zero_of_mul hne
    have h2 := right_ne_zero_of_mul hne
    simp only [rMatrix, ne_eq, ite_eq_right_iff, not_forall] at h1 h2
    obtain ⟨⟨h1, h1'⟩, -⟩ := h1
    obtain ⟨⟨h2, -⟩, -⟩ := h2
    exact h ⟨by omega, by omega⟩

/-- The weight of a strand that turns `r` times: `x^(r/2) q^(-r(2a+1)/2)`. -/
theorem pivotalWeight_eq (r : ℤ) (a : ℕ) :
    pivotalWeight s z r a = mono s z r (-(r * (2 * a + 1))) := by
  rw [pivotalWeight, mono, mul_zpow, ← zpow_mul, neg_mul, mul_comm r]

/-- A diagonal entry times the weight of the second label. -/
theorem coefficient_mul_pivotalWeight (b n : ℕ) :
    coefficient s z (b + n) b n * pivotalWeight s z 1 b =
      QuantumGroup.qBinomial s (b + n) b * mono s z (-(2 * (b : ℤ))) (b * (2 * b + n)) *
        ∏ l ∈ Finset.Icc 1 n, (1 - mono s z (-2) (2 * ((b : ℤ) + l))) := by
  have hsymm := QuantumGroup.qBinomial_symm s (Nat.le_add_right b n)
  rw [Nat.add_sub_cancel_left] at hsymm
  rw [coefficient_eq, pivotalWeight_eq, mul_assoc, mono_mul, hsymm, mul_right_comm]
  congr 3 <;> push_cast <;> ring

/-- The terms of the closure of a crossing at the label `a + 1`, by the `q`-Pascal rule. -/
theorem closure_succ (a b : ℕ) (h : b ≤ a) :
    QuantumGroup.qBinomial s (a + 1) (b + 1) *
        mono s z (-(2 * ((b + 1 : ℕ) : ℤ))) ((b + 1 : ℕ) * ((b + 1 : ℕ) + (a + 1 : ℕ))) *
        ∏ l ∈ Finset.Icc 1 (a + 1 - (b + 1)), (1 - mono s z (-2) (2 * (((b + 1 : ℕ) : ℤ) + l))) =
      (1 - mono s z (-2) (2 * ((a : ℤ) + 1))) *
        (QuantumGroup.qBinomial s a (b + 1) *
          mono s z (-(2 * ((b + 1 : ℕ) : ℤ))) ((b + 1 : ℕ) * ((b + 1 : ℕ) + a)) *
          ∏ l ∈ Finset.Icc 1 (a - (b + 1)), (1 - mono s z (-2) (2 * (((b + 1 : ℕ) : ℤ) + l)))) +
      mono s z (-2) (2 * ((a : ℤ) + 1)) *
        (QuantumGroup.qBinomial s a b * mono s (z * s⁻¹) (-(2 * (b : ℤ))) (b * (b + a)) *
          ∏ l ∈ Finset.Icc 1 (a - b), (1 - mono s (z * s⁻¹) (-2) (2 * ((b : ℤ) + l)))) := by
  have hz : ∀ c d : ℤ, mono s (z * s⁻¹) c d = mono s z c (d - c) := fun c d => by
    rw [mono, mono, mul_zpow, inv_zpow', mul_assoc, ← zpow_add, neg_add_eq_sub]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  have hprod : (∏ l ∈ Finset.Icc 1 n, (1 - mono s (z * s⁻¹) (-2) (2 * ((b : ℤ) + l)))) =
      ∏ l ∈ Finset.Icc 1 n, (1 - mono s z (-2) (2 * (((b + 1 : ℕ) : ℤ) + l))) :=
    Finset.prod_congr rfl fun l _ => by
      rw [hz]
      congr 2
      push_cast
      ring
  rw [Nat.add_sub_add_right, Nat.add_sub_cancel_left, hprod, hz, QuantumGroup.qBinomial]
  have hs : ∀ e : ℤ, ((s ^ e : kˣ) : k) = mono s z 0 e := fun e => by rw [mono, zpow_zero, one_mul]
  rw [hs, hs]
  have e1 : mono s z 0 (-((b : ℤ) + 1)) * mono s z (-(2 * ((b + 1 : ℕ) : ℤ)))
      ((b + 1 : ℕ) * ((b + 1 : ℕ) + (b + n + 1 : ℕ))) =
      mono s z (-(2 * ((b + 1 : ℕ) : ℤ))) ((b + 1 : ℕ) * ((b + 1 : ℕ) + (b + n : ℕ))) := by
    rw [mono_mul]
    congr 1
    push_cast
    ring
  have e2 : mono s z 0 (((b + n : ℕ) : ℤ) - b) * mono s z (-(2 * ((b + 1 : ℕ) : ℤ)))
      ((b + 1 : ℕ) * ((b + 1 : ℕ) + (b + n + 1 : ℕ))) =
      mono s z (-2) (2 * (((b + n : ℕ) : ℤ) + 1)) *
        mono s z (-(2 * (b : ℤ))) (b * (b + (b + n : ℕ)) - -(2 * (b : ℤ))) := by
    rw [mono_mul, mono_mul]
    congr 1 <;> push_cast <;> ring
  rw [add_mul, add_mul, mul_right_comm _ (QuantumGroup.qBinomial s (b + n) (b + 1)), e1,
    mul_right_comm _ (QuantumGroup.qBinomial s (b + n) b), e2]
  rcases n with _ | n
  · rw [QuantumGroup.qBinomial_eq_zero_of_lt s (Nat.lt_succ_of_le (Nat.add_zero b).le)]
    ring
  · have h2 := Finset.prod_Icc_succ_top (M := k) (Nat.le_add_left 1 n) fun l =>
        (1 - mono s z (-2) (2 * (((b + 1 : ℕ) : ℤ) + l)))
    rw [show b + (n + 1) - (b + 1) = n by omega, h2, show (2 * (((b + 1 : ℕ) : ℤ) + (n + 1 : ℕ))) =
      (2 * (((b + (n + 1) : ℕ) : ℤ) + 1)) by push_cast; ring]
    ring

/-- **The first Reidemeister move**: closing the second strand of a crossing, with the weight of a
strand that turns once clockwise, gives the identity of the first strand. -/
theorem sum_rMatrix_mul_pivotalWeight (a : ℕ) :
    ∑ b ∈ Finset.range (a + 1), rMatrix s z (a, b) (a, b) * pivotalWeight s z 1 b = 1 := by
  have hterm : ∀ (z : kˣ) (a : ℕ), ∑ b ∈ Finset.range (a + 1),
      QuantumGroup.qBinomial s a b * mono s z (-(2 * (b : ℤ))) (b * (b + a)) *
        ∏ l ∈ Finset.Icc 1 (a - b), (1 - mono s z (-2) (2 * ((b : ℤ) + l))) = 1 := by
    intro z a
    induction a generalizing z with
    | zero => simp [mono_zero]
    | succ a ih =>
      have h0 := ih z
      have h1 := ih (z * s⁻¹)
      rw [Finset.sum_range_succ', Finset.sum_congr rfl fun b hb => closure_succ s z a b
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)), Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, h1, Finset.sum_range_succ,
        QuantumGroup.qBinomial_eq_zero_of_lt s a.lt_succ_self]
      rw [Finset.sum_range_succ'] at h0
      have h2 := Finset.prod_Icc_succ_top (M := k) (Nat.le_add_left 1 a) fun l =>
        (1 - mono s z (-2) (2 * (((0 : ℕ) : ℤ) + l)))
      simp only [Nat.sub_zero, QuantumGroup.qBinomial_zero_right] at h0 h2 ⊢
      have e0 : ∀ c : ℤ, mono s z (-(2 * ((0 : ℕ) : ℤ))) ((0 : ℕ) * c) = 1 := fun c => by
        simp [mono]
      rw [e0] at h0
      rw [h2, e0, show (2 * (((0 : ℕ) : ℤ) + (a + 1 : ℕ))) = 2 * ((a : ℤ) + 1) by push_cast; ring]
      linear_combination (1 - mono s z (-2) (2 * ((a : ℤ) + 1))) * h0
  rw [← hterm z a]
  refine Finset.sum_congr rfl fun b hb => ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb))
  have h := rMatrix_apply s z (i := b + n) (j := b) (m := n) (Nat.le_add_left n b)
  rw [Nat.add_sub_cancel] at h
  rw [h, coefficient_mul_pivotalWeight, Nat.add_sub_cancel_left]
  congr 3
  push_cast
  ring
end Ring

/-- At `q^(1/2) = 2` and `x^(1/2) = 3` the coefficient of `v² ⊗ v¹` in `Ř (v² ⊗ v¹)` is
`-1120 / 243`. -/
theorem rMatrix_value : rMatrix (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero)
    (2, 1) (2, 1) = -1120 / 243 := by
  rw [rMatrix, if_pos (by simp), coefficient]
  simp [QuantumGroup.qBinomial]
  norm_num

/-- At `q^(1/2) = 2` and `x^(1/2) = 3` the coefficient of `v³ ⊗ v⁰` in `Ř (v² ⊗ v¹)`. -/
theorem rMatrix_value' : rMatrix (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero)
    (3, 0) (2, 1) = 1540 / 729 := by
  rw [rMatrix, if_pos (by simp), coefficient]
  simp [Finset.prod_Icc_succ_top]
  norm_num

theorem pivotalWeight_value : pivotalWeight (Units.mk0 (2 : ℚ) two_ne_zero)
    (Units.mk0 (3 : ℚ) three_ne_zero) 2 1 = 9 / 64 := by
  simp [pivotalWeight]
  norm_num
section Field

variable {k : Type*} [Field k] {s z : kˣ}

/-- The product `∏_{1 ≤ l ≤ j} (1 - x⁻¹ q^l)`. -/
def poch (s z : kˣ) (j : ℕ) : k :=
  ∏ l ∈ Finset.Icc 1 j, (1 - mono s z (-2) (2 * (l : ℤ)))

theorem poch_mul (j m : ℕ) : poch s z j *
    (∏ l ∈ Finset.Icc 1 m, (1 - mono s z (-2) (2 * ((j : ℤ) + l)))) = poch s z (j + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 m), ← mul_assoc, ih, ← add_assoc, poch, poch,
      Finset.prod_Icc_succ_top (Nat.le_add_left 1 (j + m))]
    push_cast
    rw [add_assoc]

/-- **The Yang–Baxter equation** of the large colour R-matrix, over a field, for `q` not a root of
unity and `x` not a positive power of `q`. -/
theorem yangBaxter (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1) (hz : ∀ m : ℕ, z ^ 2 ≠ s ^ (2 * (m + 1)))
    (B : Module.End k ((ℕ →₀ k) ⊗[k] (ℕ →₀ k)))
    (hB : ∀ i j : ℕ, B (Finsupp.single i 1 ⊗ₜ[k] Finsupp.single j 1) =
      ∑ m ∈ Finset.range (i + 1), rMatrix s z (j + m, i - m) (i, j) •
        (Finsupp.single (j + m) 1 ⊗ₜ[k] Finsupp.single (i - m) 1)) :
    (TensorProduct.assoc k (ℕ →₀ k) (ℕ →₀ k) (ℕ →₀ k)).conj (B.rTensor (ℕ →₀ k)) *
          B.lTensor (ℕ →₀ k) *
        (TensorProduct.assoc k (ℕ →₀ k) (ℕ →₀ k) (ℕ →₀ k)).conj (B.rTensor (ℕ →₀ k)) =
      B.lTensor (ℕ →₀ k) *
          (TensorProduct.assoc k (ℕ →₀ k) (ℕ →₀ k) (ℕ →₀ k)).conj (B.rTensor (ℕ →₀ k)) *
        B.lTensor (ℕ →₀ k) := by
  have hP : ∀ j, poch s z j ≠ 0 := by
    intro j
    refine Finset.prod_ne_zero_iff.2 fun l hl h => ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.1 hl).1
    rw [sub_eq_zero, eq_comm, mono, Units.val_eq_one, zpow_neg, inv_mul_eq_one] at h
    exact hz m (by exact_mod_cast h)
  let b : Module.Basis ℕ k (ℕ →₀ k) :=
    Finsupp.basisSingleOne.unitsSMul fun j => Units.mk0 (poch s z j) (hP j)
  have hb : ∀ j, b j = poch s z j • Finsupp.single j 1 := fun j => by
    simp [b, Module.Basis.unitsSMul_apply, Units.smul_def]
  let γ : ℕ → ℕ → k := fun a n => QuantumGroup.qBinomial s a n *
    (poch s z a / poch s z (a - n)) * mono s z (n : ℤ) (-((n : ℤ) * ((a - n : ℕ) + 1)))
  have hγ₀ : ∀ a, γ a 0 = 1 := fun a => by
    simp [γ, div_self (hP a), mono_zero, QuantumGroup.qBinomial_zero_right]
  have hγ : ∀ a n, γ a (n + 1) *
      (((s ^ ((n : ℤ) + 1) : kˣ) : k) - ((s ^ (-((n : ℤ) + 1)) : kˣ) : k)) =
      γ a n * (s : k) ^ n * YangBaxter.raiseScalar s (z * s⁻¹) (a - n) := by
    intro a n
    rcases Nat.lt_or_ge n a with hna | hna
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hna
      have h1 : n + r + 1 - n = r + 1 := by omega
      have h2 : n + r + 1 - (n + 1) = r := by omega
      have h3 : poch s z (r + 1) = poch s z r * (1 - mono s z (-2) (2 * ((r + 1 : ℕ) : ℤ))) := by
        rw [poch, poch, Finset.prod_Icc_succ_top (Nat.le_add_left 1 r)]
      have habs : QuantumGroup.qBinomial s (n + r + 1) (n + 1) *
          (((s ^ ((n : ℤ) + 1) : kˣ) : k) - ((s ^ (-((n : ℤ) + 1)) : kˣ) : k)) =
          QuantumGroup.qBinomial s (n + r + 1) n *
            (((s ^ (((r + 1 : ℕ)) : ℤ) : kˣ) : k) - ((s ^ (-((r + 1 : ℕ) : ℤ)) : kˣ) : k)) := by
        have h4 := QuantumGroup.qInt_mul_qBinomial_succ s (n + r + 1) n
        rw [← QuantumGroup.sub_inv_mul_qInt, ← QuantumGroup.sub_inv_mul_qInt,
          show ((r + 1 : ℕ) : ℤ) = ((n + r + 1 : ℕ) : ℤ) - n by push_cast; ring]
        linear_combination ((s : k) - ((s⁻¹ : kˣ) : k)) * h4
      have hraise : YangBaxter.raiseScalar s (z * s⁻¹) (r + 1) =
          (((s ^ (((r + 1 : ℕ)) : ℤ) : kˣ) : k) - ((s ^ (-((r + 1 : ℕ) : ℤ)) : kˣ) : k)) *
            (mono s z 1 (-((r : ℤ) + 1)) * (1 - mono s z (-2) (2 * ((r + 1 : ℕ) : ℤ)))) := by
        have e1 : mono s z 1 (-((r : ℤ) + 1)) * (1 - mono s z (-2) (2 * ((r + 1 : ℕ) : ℤ))) =
            mono s z 1 (-((r : ℤ) + 1)) - mono s z (-1) ((r : ℤ) + 1) := by
          rw [mul_sub, mul_one, mono_mul]
          congr 2
          push_cast
          ring
        rw [YangBaxter.raiseScalar, e1]
        congr 2
        · rw [mono, ← Units.val_mul, zpow_one, mul_assoc, ← zpow_neg_one s, ← zpow_add]
          congr 3
          push_cast
          ring
        · rw [mono, ← Units.val_mul, mul_inv, inv_inv, mul_assoc, ← zpow_one_add,
            zpow_neg_one z]
          congr 3
          push_cast
          ring
      have hs1 : mono s z (n : ℤ) (-((n : ℤ) * ((r + 1 : ℕ) + 1))) * (s : k) ^ n *
          mono s z 1 (-((r : ℤ) + 1)) =
          mono s z ((n + 1 : ℕ) : ℤ) (-(((n + 1 : ℕ) : ℤ) * ((r : ℕ) + 1))) := by
        have : (s : k) ^ n = mono s z 0 n := by simp [mono]
        rw [this, mono_mul, mono_mul]
        congr 1
        push_cast
        ring
      simp only [γ, h1, h2]
      rw [hraise, h3, ← hs1]
      have hr := hP r
      have hr1 : (1 - mono s z (-2) (2 * ((r + 1 : ℕ) : ℤ))) ≠ 0 := fun h => hP (r + 1) (by
        rw [h3, h, mul_zero])
      generalize (1 - mono s z (-2) (2 * ((r + 1 : ℕ) : ℤ))) = D at hr1 ⊢
      generalize mono s z (n : ℤ) (-((n : ℤ) * ((r + 1 : ℕ) + 1))) = A
      generalize mono s z 1 (-((r : ℤ) + 1)) = M
      generalize (s : k) ^ n = S
      generalize poch s z (n + r + 1) = P
      generalize poch s z r = P' at hr ⊢
      generalize ((s ^ ((n : ℤ) + 1) : kˣ) : k) - ((s ^ (-((n : ℤ) + 1)) : kˣ) : k) = X at habs ⊢
      generalize ((s ^ (((r + 1 : ℕ)) : ℤ) : kˣ) : k) - ((s ^ (-((r + 1 : ℕ) : ℤ)) : kˣ) : k) = Y
        at habs ⊢
      field_simp
      linear_combination (P * A * M * S) * habs
    · rw [Nat.sub_eq_zero_of_le hna]
      have h1 : γ a (n + 1) = 0 := by
        simp only [γ]
        rw [QuantumGroup.qBinomial_eq_zero_of_lt s (Nat.lt_succ_of_le hna), zero_mul, zero_mul]
      rw [h1]
      simp [YangBaxter.raiseScalar]
  have hyb := YangBaxter.yangBaxter_genericVerma hγ₀ hγ hs b (((z * s⁻¹ : kˣ) : k) • B)
    (fun a c => by
      rw [LinearMap.smul_apply, hb, hb, TensorProduct.smul_tmul_smul, map_smul, hB,
        Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hna : n ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
      rw [hb, hb, TensorProduct.smul_tmul_smul, smul_smul, smul_smul, smul_smul,
        rMatrix_apply _ _ hna]
      congr 1
      have hmono : ((z * s⁻¹ : kˣ) : k) * mono s z (-((a : ℤ) - n + c + 1))
          (2 * ((a : ℤ) - n) * c + ((a : ℤ) - n) * n + ((a : ℤ) - n + c + 1)) =
          (((z * s⁻¹ : kˣ)⁻¹ : kˣ) : k) ^ (a + c) * (s : k) ^ (2 * (a - n) * (c + n)) *
            mono s z (n : ℤ) (-((n : ℤ) * ((a - n : ℕ) + 1))) := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hna
        have h1 : ((z * s⁻¹ : kˣ) : k) = mono s z 1 (-1) := by simp [mono]
        have h2 : (((z * s⁻¹ : kˣ)⁻¹ : kˣ) : k) ^ (n + r + c) =
            mono s z (-((n + r + c : ℕ) : ℤ)) ((n + r + c : ℕ) : ℤ) := by
          rw [mono, ← Units.val_pow_eq_pow_val, mul_inv, inv_inv, mul_pow, zpow_neg, zpow_natCast,
            zpow_natCast, inv_pow]
        have h3 : (s : k) ^ (2 * r * (c + n)) = mono s z 0 ((2 * r * (c + n) : ℕ) : ℤ) := by
          rw [mono, zpow_zero, one_mul, zpow_natCast, Units.val_pow_eq_pow_val]
        rw [Nat.add_sub_cancel_left, h1, h2, h3, mono_mul, mono_mul, mono_mul]
        congr 1 <;> push_cast <;> ring
      have hdiv := div_mul_cancel₀ (poch s z a) (hP (a - n))
      rw [← poch_mul, coefficient_eq]
      simp only [γ]
      generalize (∏ l ∈ Finset.Icc 1 n, (1 - mono s z (-2) (2 * ((c : ℤ) + l)))) = D
      generalize mono s z (-((a : ℤ) - n + c + 1)) _ = M at hmono ⊢
      linear_combination
        (poch s z a * poch s z c * QuantumGroup.qBinomial s a n * D) * hmono -
          (QuantumGroup.qBinomial s a n * poch s z c * D * (((z * s⁻¹ : kˣ)⁻¹ : kˣ) : k) ^ (a + c) *
            (s : k) ^ (2 * (a - n) * (c + n)) * mono s z (n : ℤ) (-((n : ℤ) * ((a - n : ℕ) + 1)))) *
          hdiv)
  have hconj : ∀ (t : k), (TensorProduct.assoc k (ℕ →₀ k) (ℕ →₀ k) (ℕ →₀ k)).conj
      ((t • B).rTensor (ℕ →₀ k)) =
      t • (TensorProduct.assoc k (ℕ →₀ k) (ℕ →₀ k) (ℕ →₀ k)).conj (B.rTensor (ℕ →₀ k)) := by
    intro t
    rw [LinearMap.rTensor_smul, map_smul]
  rw [hconj, LinearMap.lTensor_smul] at hyb
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul] at hyb
  have h0 : ((z * s⁻¹ : kˣ) : k) ≠ 0 := (z * s⁻¹).ne_zero
  exact smul_right_injective _ (mul_ne_zero h0 (mul_ne_zero h0 h0)) hyb

/-- The basis vector `v^j` of the Verma module in the module of Jackson and Kerler, whose basis
vector with the index `j` is `v^j` divided by `[j]! q^(-j(j-1)/4)`. -/
noncomputable def vermaVector (s : kˣ) (j : ℕ) : ℕ →₀ k :=
  (QuantumGroup.qFactorial s j * ((s ^ (-((j * (j - 1) / 2 : ℕ) : ℤ)) : kˣ) : k)) •
    Finsupp.single j 1

theorem choose_two (j : ℕ) : 2 * (((j * (j - 1) / 2 : ℕ) : ℤ)) = j * (j - 1) := by
  have h := Nat.div_mul_cancel (Nat.even_mul_pred_self j).two_dvd
  rcases j with _ | j
  · simp
  · have h' : ((((j + 1) * (j + 1 - 1) / 2 * 2 : ℕ)) : ℤ) = (((j + 1) * (j + 1 - 1) : ℕ) : ℤ) := by
      rw [h]
    push_cast at h' ⊢
    linarith

/-- **The official Verma module**: the matrix `rMatrix` is the braiding of Jackson and Kerler on
the Verma module of highest weight `x^(1/2) q^(-1/2)`, in the basis `v^j`; that braiding is
normalised to fix `v^0 ⊗ v^0`. -/
theorem braiding_vermaVector (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1) (i j : ℕ) :
    QuantumGroup.GenericVerma.braiding s (z * s⁻¹) (vermaVector s i ⊗ₜ[k] vermaVector s j) =
      ((z * s⁻¹ : kˣ) : k) • ∑ m ∈ Finset.range (i + 1), rMatrix s z (j + m, i - m) (i, j) •
        (vermaVector s (j + m) ⊗ₜ[k] vermaVector s (i - m)) := by
  have hprod : ∀ n : ℕ, (∏ l ∈ Finset.range n, (((z * s⁻¹ : kˣ) : k) *
      ((s ^ (-((l : ℤ) + j)) : kˣ) : k) - (((z * s⁻¹)⁻¹ : kˣ) : k) *
        ((s ^ ((l : ℤ) + j) : kˣ) : k))) =
      mono s z n (-((n : ℤ) * (j + 1) + (n * (n - 1) / 2 : ℕ))) *
        ∏ l ∈ Finset.Icc 1 n, (1 - mono s z (-2) (2 * ((j : ℤ) + l))) := by
    intro n
    induction n with
    | zero => simp [mono_zero]
    | succ n ih =>
      have c1 := choose_two n
      have c2 := choose_two (n + 1)
      generalize ((n * (n - 1) / 2 : ℕ) : ℤ) = C₁ at c1 ih ⊢
      generalize (((n + 1) * (n + 1 - 1) / 2 : ℕ) : ℤ) = C₂ at c2 ⊢
      obtain rfl : C₂ = C₁ + n := by
        push_cast at c2
        linarith
      rw [Finset.prod_range_succ, ih, Finset.prod_Icc_succ_top (Nat.le_add_left 1 n)]
      have e1 : ((z * s⁻¹ : kˣ) : k) * ((s ^ (-((n : ℤ) + j)) : kˣ) : k) =
          mono s z 1 (-((n : ℤ) + j + 1)) := by
        rw [mono, ← Units.val_mul, zpow_one, mul_assoc, ← zpow_neg_one s, ← zpow_add]
        congr 3
        ring
      have e2 : (((z * s⁻¹)⁻¹ : kˣ) : k) * ((s ^ ((n : ℤ) + j) : kˣ) : k) =
          mono s z 1 (-((n : ℤ) + j + 1)) * mono s z (-2) (2 * ((j : ℤ) + (n + 1 : ℕ))) := by
        rw [mono_mul, mono, ← Units.val_mul, mul_inv, inv_inv, mul_assoc, ← zpow_one_add,
          ← zpow_neg_one z]
        congr 3
        push_cast
        ring
      have e3 : mono s z ((n + 1 : ℕ) : ℤ) (-(((n + 1 : ℕ) : ℤ) * (j + 1) + (C₁ + n))) =
          mono s z n (-((n : ℤ) * (j + 1) + C₁)) * mono s z 1 (-((n : ℤ) + j + 1)) := by
        rw [mono_mul]
        congr 1
        push_cast
        ring
      rw [e1, e2, e3]
      ring
  rw [vermaVector, vermaVector, TensorProduct.smul_tmul_smul, map_smul,
    QuantumGroup.GenericVerma.braiding_single hs, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  rw [rMatrix_apply _ _ hn', vermaVector, vermaVector, TensorProduct.smul_tmul_smul, smul_smul,
    smul_smul, smul_smul, hprod]
  congr 1
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn'
  have h1 := QuantumGroup.qBinomial_mul_qFactorial s (Nat.le_add_right n r)
  have h2 := QuantumGroup.qBinomial_mul_qFactorial s (Nat.le_add_left j n)
  rw [Nat.add_sub_cancel_left] at h1 ⊢
  rw [Nat.add_sub_cancel] at h2
  have hs' : ∀ e : ℤ, ((s ^ e : kˣ) : k) = mono s z 0 e := fun e => by
    rw [mono, zpow_zero, one_mul]
  have hs'' : ∀ e : ℕ, (s : k) ^ e = mono s z 0 e := fun e => by
    rw [← hs', zpow_natCast, Units.val_pow_eq_pow_val]
  have hz' : (((z * s⁻¹ : kˣ)⁻¹ : kˣ) : k) ^ (n + r + j) =
      mono s z (-((n + r + j : ℕ) : ℤ)) ((n + r + j : ℕ) : ℤ) := by
    rw [mono, ← Units.val_pow_eq_pow_val, mul_inv, inv_inv, mul_pow, zpow_neg, zpow_natCast,
      zpow_natCast, inv_pow]
  have hz'' : ((z * s⁻¹ : kˣ) : k) = mono s z 1 (-1) := by
    rw [mono, zpow_one, zpow_neg_one]
  rw [hs', hs', hs', hs', hs'', hs'', hz', hz'', coefficient_eq, add_comm j n, ← h1, ← h2]
  have hmono : mono s z 0 (-(((n + r) * (n + r - 1) / 2 : ℕ) : ℤ)) *
      mono s z 0 (-((j * (j - 1) / 2 : ℕ) : ℤ)) *
      mono s z (-((n + r + j : ℕ) : ℤ)) ((n + r + j : ℕ) : ℤ) *
      mono s z 0 ((2 * r * (n + j) : ℕ) : ℤ) * mono s z 0 ((n * (n - 1) / 2 : ℕ) : ℤ) *
      mono s z n (-((n : ℤ) * (j + 1) + (n * (n - 1) / 2 : ℕ))) =
      mono s z 1 (-1) * mono s z (-(((n + r : ℕ) : ℤ) - n + j + 1))
        (2 * (((n + r : ℕ) : ℤ) - n) * j + (((n + r : ℕ) : ℤ) - n) * n +
          (((n + r : ℕ) : ℤ) - n + j + 1)) *
      mono s z 0 (-(((n + j) * (n + j - 1) / 2 : ℕ) : ℤ)) *
      mono s z 0 (-((r * (r - 1) / 2 : ℕ) : ℤ)) := by
    have c1 := choose_two (n + r)
    have c2 := choose_two j
    have c3 := choose_two n
    have c4 := choose_two (n + j)
    have c5 := choose_two r
    generalize (((n + r) * (n + r - 1) / 2 : ℕ) : ℤ) = C₁ at c1 ⊢
    generalize ((j * (j - 1) / 2 : ℕ) : ℤ) = C₂ at c2 ⊢
    generalize ((n * (n - 1) / 2 : ℕ) : ℤ) = C₃ at c3 ⊢
    generalize (((n + j) * (n + j - 1) / 2 : ℕ) : ℤ) = C₄ at c4 ⊢
    generalize ((r * (r - 1) / 2 : ℕ) : ℤ) = C₅ at c5 ⊢
    simp only [mono_mul]
    congr 1 <;> push_cast at c1 c4 ⊢ <;> linarith
  linear_combination (QuantumGroup.qFactorial s n * QuantumGroup.qFactorial s r *
    QuantumGroup.qFactorial s j * QuantumGroup.qBinomial s (n + r) n *
    QuantumGroup.qBinomial s (n + j) j *
      ∏ l ∈ Finset.Icc 1 n, (1 - mono s z (-2) (2 * ((j : ℤ) + l)))) * hmono

/-- **The pivotal element** is the generator `K` of the official Verma module. -/
theorem rep_K (j : ℕ) :
    QuantumGroup.GenericVerma.rep s (z * s⁻¹) (QuantumGroup.Uq.K k s _ (Finsupp.single 0 1))
      (Finsupp.single j 1) = pivotalWeight s z 1 j • Finsupp.single j 1 := by
  rw [QuantumGroup.GenericVerma.Tests.rep_K, pivotalWeight, zpow_one, mul_assoc, ← zpow_neg_one s,
    ← zpow_add]
  congr 4
  ring

theorem rep_K_neg (j : ℕ) :
    QuantumGroup.GenericVerma.rep s (z * s⁻¹) (QuantumGroup.Uq.K k s _ (-Finsupp.single 0 1))
      (Finsupp.single j 1) = pivotalWeight s z (-1) j • Finsupp.single j 1 := by
  rw [QuantumGroup.GenericVerma.Tests.rep_K_neg, pivotalWeight, zpow_neg_one, mul_assoc,
    ← zpow_neg_one s, ← zpow_add]
  congr 5
  ring
end Field

end Published3.LargeColour.Tests
