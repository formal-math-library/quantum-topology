import Canon.Other.Proofs.QuantumGroup.Idempotented

/-!
# Commutation of powers of `E_i` and `F_i` in an idempotented quantum group

The rewriting rule that moves a power of `F_i` to the left of a power of `E_i`, with the divided
powers cleared.
-/

noncomputable section

namespace Canon

/-- `qVar ^ d` has infinite order for `d ≠ 0`. -/
lemma qVar_pow_zpow_ne_one {d : ℕ} (hd : d ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    (qVar ^ d) ^ n ≠ 1 := by
  rw [← zpow_natCast, ← zpow_mul]
  intro h
  have := qVar_zpow_injective (a₁ := (d : ℤ) * n) (a₂ := 0) (by simpa using h)
  rcases mul_eq_zero.1 this with h' | h'
  · exact hd (by exact_mod_cast h')
  · exact hn h'

lemma qNat_ne_zero {k : Type*} [Field k] (q : kˣ) (hq : ∀ n : ℤ, n ≠ 0 → q ^ n ≠ 1) {n : ℕ}
    (hn : n ≠ 0) : qNat q n ≠ 0 := by
  intro h
  have hs := sub_inv_mul_qNat q n
  rw [h, mul_zero, eq_comm, sub_eq_zero, Units.val_inj, zpow_neg, eq_inv_iff_mul_eq_one,
    ← zpow_add] at hs
  exact hq _ (by omega) hs

lemma sub_inv_mul_qInt {k : Type*} [CommRing k] (q : kˣ) (n : ℤ) :
    ((q : k) - ((q⁻¹ : kˣ) : k)) * qInt q n =
      ((q ^ n : kˣ) : k) - ((q ^ (-n) : kˣ) : k) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [qInt_natCast, sub_inv_mul_qNat]
  · rw [qInt_neg, qInt_natCast, mul_neg, sub_inv_mul_qNat, neg_sub, neg_neg]

/-- `[x + z] [y + z] = [x] [y] + [z] [x + y + z]` for a parameter of infinite order. -/
lemma qInt_add_mul_qInt_add {k : Type*} [Field k] (q : kˣ) (hq : ∀ n : ℤ, n ≠ 0 → q ^ n ≠ 1)
    (x y z : ℤ) :
    qInt q (x + z) * qInt q (y + z) = qInt q x * qInt q y + qInt q z * qInt q (x + y + z) := by
  have hd : ((q : k) - ((q⁻¹ : kˣ) : k)) ≠ 0 := fun h =>
    hq 2 (by norm_num) (by
      rw [sub_eq_zero, Units.val_inj, eq_inv_iff_mul_eq_one] at h
      rw [zpow_two]
      exact h)
  refine mul_left_cancel₀ (mul_ne_zero hd hd) ?_
  rw [mul_add, mul_mul_mul_comm, mul_mul_mul_comm _ _ (qInt q x), mul_mul_mul_comm _ _ (qInt q z)]
  simp only [sub_inv_mul_qInt, neg_add, zpow_add, Units.val_mul]
  have hx := (q ^ x).mul_inv
  have hy := (q ^ y).mul_inv
  have hz := (q ^ z).mul_inv
  simp only [← zpow_neg] at hx hy hz
  linear_combination (((q ^ x : kˣ) : k) * ((q ^ y : kˣ) : k) -
    ((q ^ x : kˣ) : k) * ((q ^ (-y) : kˣ) : k) - ((q ^ (-x) : kˣ) : k) * ((q ^ y : kˣ) : k) +
    ((q ^ (-x) : kˣ) : k) * ((q ^ (-y) : kˣ) : k)) * hz

namespace RootDatum

variable {I X : Type*} [AddCommGroup X] {D : CartanDatum I} (R : RootDatum D X)

lemma mul_mem_relationSpan {lam : X} (x : FreeWord I) {y : FreeWord I}
    (hy : y ∈ R.relationSpan lam) : x * y ∈ R.relationSpan lam := by
  induction x using MonoidAlgebra.induction_on with
  | of g => exact R.word_mul_mem_relationSpan (FreeMonoid.toList g) hy
  | add a b ha hb => simpa [add_mul] using add_mem ha hb
  | smul t a ha => simpa using Submodule.smul_mem _ t ha

/-- The class of a combination of words in `U̇ 1_λ`. -/
def residue (lam : X) : FreeWord I →ₗ[RatFunc ℚ] FreeWord I ⧸ R.relationSpan lam :=
  Submodule.mkQ _

lemma residue_eq_residue {lam : X} {x y : FreeWord I} :
    R.residue lam x = R.residue lam y ↔ x - y ∈ R.relationSpan lam :=
  Submodule.Quotient.eq _

lemma residue_mul_congr {lam : X} (z : FreeWord I) {x y : FreeWord I}
    (h : R.residue lam x = R.residue lam y) : R.residue lam (z * x) = R.residue lam (z * y) := by
  rw [residue_eq_residue] at h ⊢
  rw [← mul_sub]
  exact R.mul_mem_relationSpan z h

lemma word_replicate (n : ℕ) (s : SignedIndex I) :
    word (List.replicate n s) = word [s] ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ', word_append, ih, pow_succ]

lemma residue_mul_commutator (lam : X) (i : I) (x : FreeWord I) (w : SignedSequence I) :
    R.residue lam (x * word [.pos i] * word [.neg i] * word w) =
      R.residue lam (x * word [.neg i] * word [.pos i] * word w) +
        qInt (qVar ^ D.d i) (R.coroot i (lam + R.seqWeight w)) • R.residue lam (x * word w) := by
  rw [← map_smul, ← map_add, residue_eq_residue]
  have h : word [] * (word [.pos i, .neg i] - word [.neg i, .pos i]
      - qInt (qVar ^ D.d i) (R.coroot i (lam + R.seqWeight w)) • (1 : FreeWord I)) * word w ∈
      R.relationSpan lam :=
    Submodule.subset_span ⟨[], w, _, IsUdotRelation.commutator i, rfl⟩
  convert R.mul_mem_relationSpan x h using 1
  rw [word_nil, one_mul, show ([.pos i, .neg i] : SignedSequence I) = [.pos i] ++ [.neg i] from rfl,
    show ([.neg i, .pos i] : SignedSequence I) = [.neg i] ++ [.pos i] from rfl, word_append,
    word_append]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_assoc]
  abel

variable {lam : X}

/-- Moving one `E_i` to the right of a power of `F_i`. -/
lemma residue_pos_mul_neg_pow (i : I) : ∀ (b : ℕ) (w : SignedSequence I),
    R.residue lam (word [.pos i] * word [.neg i] ^ b * word w) =
      R.residue lam (word [.neg i] ^ b * word [.pos i] * word w) +
        (qInt (qVar ^ D.d i) b * qInt (qVar ^ D.d i) (R.coroot i (lam + R.seqWeight w) + 1 - b)) •
          R.residue lam (word [.neg i] ^ (b - 1) * word w)
  | 0, w => by simp [qInt, qNat]
  | b + 1, w => by
    set e := word [SignedIndex.pos i]
    set f := word [SignedIndex.neg i]
    set ν := R.coroot i (lam + R.seqWeight w) with hν
    have hq := fun n hn => qVar_pow_zpow_ne_one (D.d_pos i).ne' (n := n) hn
    have ih := residue_pos_mul_neg_pow i b (.neg i :: w)
    have hw : word (SignedIndex.neg i :: w) = f * word w := word_append [_] w
    have hν' : R.coroot i (lam + R.seqWeight (SignedIndex.neg i :: w)) = ν - 2 := by
      simp only [hν, seqWeight_cons, signedRoot_neg, map_add, map_neg, R.coroot_root, D.a_self]
      ring
    rw [hw, hν'] at ih
    have hc := R.residue_mul_commutator lam i (f ^ b) w
    rw [← hν] at hc
    have e1 : e * f ^ (b + 1) * word w = e * f ^ b * (f * word w) := by
      simp only [pow_succ, mul_assoc]
    rw [e1, ih, show f ^ b * e * (f * word w) = f ^ b * e * f * word w by simp only [mul_assoc],
      hc, show f ^ b * f * e * word w = f ^ (b + 1) * e * word w by rw [pow_succ]]
    have e2 : qInt (qVar ^ D.d i) b • R.residue lam (f ^ (b - 1) * (f * word w)) =
        qInt (qVar ^ D.d i) b • R.residue lam (f ^ b * word w) := by
      rcases b with _ | c
      · simp [qInt, qNat]
      · rw [Nat.add_sub_cancel, pow_succ]; simp only [mul_assoc]
    rw [mul_comm (qInt (qVar ^ D.d i) b), mul_smul, e2, smul_smul, add_assoc, ← add_smul,
      Nat.add_sub_cancel]
    congr 2
    have := qInt_add_mul_qInt_add _ hq (b : ℤ) (ν - b - 1) 1
    rw [show (b : ℤ) + (ν - b - 1) + 1 = ν by ring, show ν - b - 1 + 1 = ν - b by ring] at this
    have h1 : qInt (qVar ^ D.d i) 1 = 1 := by simp [qInt, qNat]
    rw [h1, one_mul] at this
    push_cast
    rw [show ν + 1 - ((b : ℤ) + 1) = ν - b by ring, this,
      show ν - 2 + 1 - (b : ℤ) = ν - b - 1 by ring]
    ring

/-- The product `[x] [x - 1] ⋯ [x - j + 1]`. -/
def qFalling {k : Type*} [CommRing k] (q : kˣ) (x : ℤ) (j : ℕ) : k :=
  ∏ s ∈ Finset.range j, qInt q (x - s)

/-- The cleared coefficient of `F^(b-j) E^(a-j)` in `E^a F^b`. -/
def commutationCoeff {k : Type*} [CommRing k] (q : kˣ) (a b : ℕ) (N : ℤ) (j : ℕ) : k :=
  qBinom q a j * qFalling q b j * qFalling q N j

lemma qFalling_natCast_eq_zero {k : Type*} [CommRing k] (q : kˣ) {b j : ℕ} (h : b < j) :
    qFalling q (b : ℤ) j = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.2 h) (by simp [qInt, qNat])

lemma qFalling_add_one {k : Type*} [CommRing k] (q : kˣ) (x : ℤ) (j : ℕ) :
    qFalling q (x + 1) (j + 1) = qInt q (x + 1) * qFalling q x j := by
  rw [qFalling, Finset.prod_range_succ', mul_comm]
  simp [qFalling]

lemma qFalling_succ {k : Type*} [CommRing k] (q : kˣ) (x : ℤ) (j : ℕ) :
    qFalling q x (j + 1) = qFalling q x j * qInt q (x - j) :=
  Finset.prod_range_succ _ _

/-- Moving a power of `F_i` to the left of a power of `E_i`; here `[a, j]` is the Gaussian
binomial. -/
lemma residue_pos_pow_mul_neg_pow (i : I) (a b : ℕ) (w : SignedSequence I) :
    R.residue lam (word [.pos i] ^ a * word [.neg i] ^ b * word w) =
      ∑ j ∈ Finset.range (a + 1),
        commutationCoeff (qVar ^ D.d i) a b ((a : ℤ) - b + R.coroot i (lam + R.seqWeight w)) j •
          R.residue lam (word [.neg i] ^ (b - j) * word [.pos i] ^ (a - j) * word w) := by
  induction a with
  | zero => simp [commutationCoeff, qFalling]
  | succ a ih =>
    set e := word [SignedIndex.pos i]
    set f := word [SignedIndex.neg i]
    set ν := R.coroot i (lam + R.seqWeight w) with hν
    set Q := qVar ^ D.d i with hQ
    set N := (a : ℤ) - b + ν
    have hq := fun n hn => qVar_pow_zpow_ne_one (D.d_pos i).ne' (n := n) hn
    have h1 : R.residue lam (e ^ (a + 1) * f ^ b * word w) =
        ∑ j ∈ Finset.range (a + 1), commutationCoeff Q a b N j •
          R.residue lam (e * f ^ (b - j) * (e ^ (a - j) * word w)) := by
      have h0 : R.residue lam (e ^ a * f ^ b * word w) = R.residue lam
          (∑ j ∈ Finset.range (a + 1),
            commutationCoeff Q a b N j • (f ^ (b - j) * e ^ (a - j) * word w)) := by
        rw [ih, map_sum]; simp only [map_smul, N]
      rw [pow_succ', mul_assoc e, mul_assoc e, R.residue_mul_congr e h0, Finset.mul_sum, map_sum]
      simp only [mul_smul_comm, map_smul, mul_assoc]
    have h2 : ∀ j ∈ Finset.range (a + 1),
        commutationCoeff Q a b N j • R.residue lam (e * f ^ (b - j) * (e ^ (a - j) * word w)) =
          commutationCoeff Q a b N j • R.residue lam (f ^ (b - j) * e ^ (a + 1 - j) * word w) +
          (qBinom Q a j * qInt Q (N + a - j + 1) * qFalling Q b (j + 1) * qFalling Q N j) •
            R.residue lam (f ^ (b - (j + 1)) * e ^ (a + 1 - (j + 1)) * word w) := by
      intro j hj
      have hja := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hw : e ^ (a - j) * word w = word (List.replicate (a - j) (.pos i) ++ w) := by
        rw [word_append, word_replicate]
      have hwt : R.coroot i (lam + R.seqWeight (List.replicate (a - j) (.pos i) ++ w)) =
          ν + 2 * (a - j : ℕ) := by
        simp only [hν, seqWeight_append, seqWeight_replicate, signedRoot_pos, map_add, map_nsmul,
          R.coroot_root, D.a_self, nsmul_eq_mul]
        ring
      rw [hw, R.residue_pos_mul_neg_pow i (b - j), hwt, ← hw, smul_add, smul_smul]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [Nat.sub_add_comm hja, pow_succ']
        simp only [e, f, mul_assoc]
      · rw [Nat.add_sub_add_right, Nat.sub_sub, ← mul_assoc (f ^ _)]
        congr 1
        rcases le_or_gt j b with hjb | hjb
        · rw [commutationCoeff, qFalling_succ _ (b : ℤ) j, Nat.cast_sub hjb, Nat.cast_sub hja,
            show ν + 2 * ((a : ℤ) - j) + 1 - ((b : ℤ) - j) = N + a - j + 1 by simp only [N]; ring]
          ring
        · rw [commutationCoeff, qFalling_natCast_eq_zero Q hjb,
            qFalling_natCast_eq_zero Q (hjb.trans (Nat.lt_succ_self j))]
          ring
    rw [show (((a + 1 : ℕ) : ℤ) - b + ν) = N + 1 by simp only [N]; push_cast; ring]
    have h3 : ∀ j, j ≤ a → commutationCoeff Q a b N (j + 1) +
        qBinom Q a j * qInt Q (N + a - j + 1) * qFalling Q b (j + 1) * qFalling Q N j =
          commutationCoeff Q (a + 1) b (N + 1) (j + 1) := by
      intro j hja
      have hj : qNat Q (j + 1) ≠ 0 := qNat_ne_zero Q hq (Nat.succ_ne_zero j)
      have key : qBinom Q a (j + 1) * qInt Q (N - j) + qBinom Q a j * qInt Q (N + a - j + 1) =
          qBinom Q (a + 1) (j + 1) * qInt Q (N + 1) := by
        refine mul_left_cancel₀ hj ?_
        have hA := qNat_mul_qBinom Q a j
        have hB : qNat Q (j + 1) * qBinom Q (a + 1) (j + 1) = qNat Q (a + 1) * qBinom Q a j := by
          have hP := qBinom_succ_succ Q a j
          have hT := qNat_add Q (a - j) (j + 1)
          rw [show a - j + (j + 1) = a + 1 by omega, Nat.cast_sub hja] at hT
          rw [Nat.cast_add, Nat.cast_one] at hT
          rw [hP, hT, show -((a : ℤ) - j) = (j : ℤ) - a by ring]
          linear_combination (((Q ^ ((j : ℤ) + 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) * hA
        have hI := qInt_add_mul_qInt_add Q hq ((a : ℤ) - j) (N - j) ((j : ℤ) + 1)
        rw [show (a : ℤ) - j + ((j : ℤ) + 1) = ((a + 1 : ℕ) : ℤ) by push_cast; ring,
          show N - j + ((j : ℤ) + 1) = N + 1 by ring,
          show (a : ℤ) - j + (N - j) + ((j : ℤ) + 1) = N + a - j + 1 by ring,
          show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
          ← Nat.cast_sub hja, qInt_natCast, qInt_natCast, qInt_natCast] at hI
        linear_combination qInt Q (N - j) * hA - qBinom Q a j * hI - qInt Q (N + 1) * hB
      rw [commutationCoeff, commutationCoeff, qFalling_succ _ N, qFalling_add_one]
      linear_combination qFalling Q (b : ℤ) (j + 1) * qFalling Q N j * key
    have h4 : commutationCoeff Q a b N (a + 1) = 0 := by
      simp [commutationCoeff, qBinom_eq_zero_of_lt Q (Nat.lt_succ_self a)]
    have h5 : ∑ j ∈ Finset.range (a + 1), commutationCoeff Q a b N j •
          R.residue lam (f ^ (b - j) * e ^ (a + 1 - j) * word w) =
        ∑ j ∈ Finset.range (a + 1), commutationCoeff Q a b N (j + 1) •
          R.residue lam (f ^ (b - (j + 1)) * e ^ (a + 1 - (j + 1)) * word w) +
        commutationCoeff Q a b N 0 • R.residue lam (f ^ (b - 0) * e ^ (a + 1 - 0) * word w) := by
      rw [← Finset.sum_range_succ' (fun j => commutationCoeff Q a b N j •
          R.residue lam (f ^ (b - j) * e ^ (a + 1 - j) * word w)),
        Finset.sum_range_succ _ (a + 1), h4, zero_smul, add_zero]
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib, h5,
      Finset.sum_range_succ' _ (a + 1), add_right_comm, ← Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj => ?_) ?_
    · rw [← h3 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), add_smul]
    · simp [commutationCoeff, qFalling]

/-- At weight `ν = b - a` the powers commute. -/
lemma residue_pos_pow_mul_neg_pow_comm (i : I) (a b : ℕ) (w : SignedSequence I)
    (h : R.coroot i (lam + R.seqWeight w) = (b : ℤ) - a) :
    R.residue lam (word [.pos i] ^ a * word [.neg i] ^ b * word w) =
      R.residue lam (word [.neg i] ^ b * word [.pos i] ^ a * word w) := by
  rw [residue_pos_pow_mul_neg_pow, h, show (a : ℤ) - b + ((b : ℤ) - a) = 0 by ring,
    Finset.sum_range_succ']
  simp [commutationCoeff, qFalling, Finset.prod_range_succ', qInt, qNat]

end RootDatum

end Canon
