import Canon.Other.Proofs.QuantumGroup.Serre
import Canon.Other.Proofs.Lemmas.QuantumGroup.QCommutator

/-!
# Stability of the quantum Serre relations

The quantum Serre element is additive on sums of q-commuting families, as needed for the
comultiplication, and changes by a scalar and a monomial when each argument is multiplied by a
group-like element, as needed for the antipode.
-/

namespace Canon.CartanDatum

variable {I : Type*} (D : CartanDatum I) {k : Type*} [CommRing k] (q : kˣ)
  {A : Type*} [Ring A] [Algebra k A]

/-- The quantum Serre element is homogeneous in the family. -/
lemma quantumSerre_smul_family (c : I → k) (x : I → A) (i j : I) :
    D.quantumSerre q (fun l => c l • x l) i j =
      (c i ^ (1 - D.a i j).toNat * c j) • D.quantumSerre q x i j := by
  simp only [quantumSerre, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_range] at hs
  simp only [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  conv_rhs => rw [← Nat.sub_add_cancel (show s ≤ (1 - D.a i j).toNat by omega), pow_add]
  rw [Nat.sub_add_cancel (show s ≤ (1 - D.a i j).toNat by omega)]
  ring

lemma exists_a_eq_neg {i j : I} (h : i ≠ j) :
    ∃ n : ℕ, D.a i j = -(n : ℤ) ∧ (1 - D.a i j).toNat = n + 1 :=
  ⟨(-D.a i j).toNat, by have := D.a_nonpos h; omega, by have := D.a_nonpos h; omega⟩

/-- The quantum Serre element is an iterated q-commutator. -/
lemma quantumSerre_eq_qCommIter (x : I → A) {i j : I} (h : i ≠ j) :
    D.quantumSerre q x i j =
      qCommIter (q ^ D.d i) (D.a i j) (x i) (x j) (1 - D.a i j).toNat := by
  obtain ⟨n, ha, hr⟩ := D.exists_a_eq_neg h
  rw [quantumSerre, qCommIter_eq_sum, hr]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ha, show -(n : ℤ) + ((n + 1 : ℕ) : ℤ) - 1 = 0 by push_cast; ring]
  simp

/-- The quantum Serre element is additive on q-commuting families. -/
lemma quantumSerre_add (x y : I → A) {i j : I} (h : i ≠ j)
    (hi : x i * y i = (((q ^ D.d i) ^ (2 : ℤ) : kˣ) : k) • (y i * x i))
    (hj : x i * y j = (((q ^ D.d i) ^ D.a i j : kˣ) : k) • (y j * x i))
    (hj' : x j * y i = (((q ^ D.d i) ^ D.a i j : kˣ) : k) • (y i * x j)) :
    D.quantumSerre q (fun l => x l + y l) i j =
      D.quantumSerre q x i j + D.quantumSerre q y i j := by
  obtain ⟨n, ha, hr⟩ := D.exists_a_eq_neg h
  rw [D.quantumSerre_eq_qCommIter q _ h, D.quantumSerre_eq_qCommIter q _ h,
    D.quantumSerre_eq_qCommIter q _ h, hr]
  exact qCommIter_add n ha hi hj hj'

/-- With the roles of the two factors exchanged, the quantum Serre element is unchanged up to
sign: this is the relation in the opposite algebra. -/
lemma quantumSerre_op (x : I → A) (i j : I) :
    D.quantumSerre q (fun l => MulOpposite.op (x l)) i j =
      MulOpposite.op ((-1 : k) ^ (1 - D.a i j).toNat • D.quantumSerre q x i j) := by
  simp only [quantumSerre, Finset.smul_sum, Finset.op_sum]
  conv_rhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s ≤ (1 - D.a i j).toNat := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
  generalize (1 - D.a i j).toNat = r at hs' ⊢
  rw [Nat.add_sub_cancel, qBinom_symm _ hs', Nat.sub_sub_self hs', smul_smul, ← mul_assoc,
    ← pow_add, show r + (r - s) = 2 * (r - s) + s by omega, pow_add, pow_mul,
    show ((-1 : k) ^ 2) = 1 by ring, one_pow, one_mul]
  simp [← MulOpposite.op_pow, ← MulOpposite.op_mul, mul_assoc]

private lemma mul_pow_twist {u : k} {x c : A} (h : c * x = u • (x * c)) :
    ∀ n : ℕ, c ^ n * x = u ^ n • (x * c ^ n)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ' c, mul_assoc, mul_pow_twist h n, mul_smul_comm, ← mul_assoc, h, smul_mul_assoc,
      smul_smul, mul_assoc, pow_succ u, mul_comm (u ^ n)]

private lemma mul_pow_twist' {u : k} {x c : A} (h : c * x = u • (x * c)) :
    ∀ n : ℕ, c * x ^ n = u ^ n • (x ^ n * c)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ x, ← mul_assoc, mul_pow_twist' h n, smul_mul_assoc, mul_assoc, h, mul_smul_comm,
      smul_smul, ← mul_assoc, pow_succ u]

private lemma pow_mul_pow_twist {u : k} {x c : A} (h : c * x = u • (x * c)) (m n : ℕ) :
    c ^ m * x ^ n = u ^ (m * n) • (x ^ n * c ^ m) := by
  rw [mul_pow_twist' (mul_pow_twist h m) n, ← pow_mul]

/-- The powers of a product of two elements that commute up to a scalar. -/
lemma mul_pow_eq {u : k} {x c : A} (h : c * x = u • (x * c)) :
    ∀ n : ℕ, (x * c) ^ n = u ^ n.choose 2 • (x ^ n * c ^ n)
  | 0 => by simp
  | n + 1 => by
    have e : x ^ n * c ^ n * (x * c) = u ^ n • (x ^ (n + 1) * c ^ (n + 1)) := by
      rw [mul_assoc, ← mul_assoc (c ^ n), mul_pow_twist h n, smul_mul_assoc, mul_smul_comm,
        pow_succ x, pow_succ c]
      simp only [mul_assoc]
    rw [pow_succ (x * c), mul_pow_eq h n, smul_mul_assoc, e, smul_smul, ← pow_add,
      Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm (n.choose 2)]

/-- Multiplying each argument on the right by an element that q-commutes with it multiplies the
quantum Serre element by a scalar and by a monomial in these elements. -/
lemma exists_quantumSerre_mul (x c : I → A) (i j : I) {u w : k}
    (hii : c i * x i = u • (x i * c i)) (hij : c i * x j = w • (x j * c i))
    (hji : c j * x i = w • (x i * c j)) (hcc : c i * c j = c j * c i) :
    ∃ (z : k) (m : A), D.quantumSerre q (fun l => x l * c l) i j =
      z • (D.quantumSerre q x i j * m) := by
  refine ⟨w ^ (1 - D.a i j).toNat * u ^ ((1 - D.a i j).toNat.choose 2),
    c i ^ (1 - D.a i j).toNat * c j, ?_⟩
  simp only [quantumSerre, Finset.sum_mul, Finset.smul_sum, smul_mul_assoc]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨t, ht⟩ : ∃ t, (1 - D.a i j).toNat = t + s :=
    ⟨(1 - D.a i j).toNat - s, by have := Finset.mem_range.1 hs; omega⟩
  rw [ht, Nat.add_sub_cancel, smul_comm (w ^ (t + s) * u ^ (t + s).choose 2)]
  congr 1
  have hcomm : c j * c i ^ s = c i ^ s * c j := (Commute.pow_left hcc s).symm
  have hch : (t + s).choose 2 = t.choose 2 + s.choose 2 + t * s := by
    clear hs ht hcomm
    induction s with
    | zero => simp
    | succ s ih => simp [← add_assoc, Nat.choose_succ_succ', ih, mul_add]; ring
  rw [mul_pow_eq hii t, mul_pow_eq hii s]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  rw [← mul_assoc (c i ^ t) (x j), mul_pow_twist hij t]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  rw [← mul_assoc (c j) (x i ^ s), mul_pow_twist' hji s]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, hcomm]
  rw [← mul_assoc (c i ^ t) (x i ^ s), pow_mul_pow_twist hii t s]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, smul_smul, pow_add, hch]
  congr 1
  ring

end Canon.CartanDatum
