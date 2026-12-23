import Canon.RepresentationTheory.QuantumGroup.ExtremalVector
import Mathlib.FieldTheory.RatFunc.Degree

noncomputable section

open QuantumGroup QuantumGroup.DrinfeldJimbo
open scoped Matrix

namespace ExtremalVectorSanity

section CaseTwo

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}
  (w : List ι) (R : Type*) [CommRing R] (ζ : Rˣ) (p : ℕ)

/-- `D⁻¹ (x a - y b) = x D⁻¹ (a - b) + D⁻¹ (x - y) b` in a vector space.
Catalogue: rt-def-elements-k-m-case-2. -/
theorem smul_sub_smul_eq {S V : Type*} [Field S] [AddCommGroup V] [Module S V] (D x y : S)
    (a b : V) : D⁻¹ • (x • a - y • b) = x • (D⁻¹ • (a - b)) + (D⁻¹ * (x - y)) • b := by
  simp only [smul_sub, smul_smul, mul_sub, sub_smul]
  rw [mul_comm x D⁻¹]
  abel

/-- `[K_α; c] = v_α^c [K_α; 0] + ((v_α^c - v_α^{-c})/(v_α - v_α⁻¹)) K_α⁻¹` in `U_q`.
Catalogue: rt-def-elements-k-m-case-2. -/
theorem cartanBracket_eq (ν : ι → ℤ) (c : ℤ) :
    (cartanBracket ν c : DrinfeldJimbo ℚ A P C) =
      ((ratParam ℚ ^ ((ν ⬝ᵥ A *ᵥ ν) / 2 * c) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • cartanBracket ν 0 +
      ((((ratParam ℚ ^ ((ν ⬝ᵥ A *ᵥ ν) / 2) : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
          ((ratParam ℚ ^ (-((ν ⬝ᵥ A *ᵥ ν) / 2)) : (RatFunc ℚ)ˣ) : RatFunc ℚ))⁻¹ *
        (((ratParam ℚ ^ ((ν ⬝ᵥ A *ᵥ ν) / 2 * c) : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
          ((ratParam ℚ ^ (-((ν ⬝ᵥ A *ᵥ ν) / 2 * c)) : (RatFunc ℚ)ˣ) : RatFunc ℚ))) •
        K (-∑ a, ν a • C a) := by
  simp only [cartanBracket, mul_zero, neg_zero, zpow_zero, Units.val_one, one_smul]
  exact smul_sub_smul_eq _ _ _ _ _

/-- `[K_{-α}; c] = -[K_α; -c]` (`d_{-α} = d_α`, `K_{-α} = K_α⁻¹`).
Catalogue: rt-def-elements-k-m-case-2. -/
theorem cartanBracket_neg (ν : ι → ℤ) (c : ℤ) :
    (cartanBracket (-ν) c : DrinfeldJimbo ℚ A P C) = -cartanBracket ν (-c) := by
  have hd : ((-ν) ⬝ᵥ A *ᵥ (-ν)) = ν ⬝ᵥ A *ᵥ ν := by simp [Matrix.mulVec_neg]
  have hs : (∑ a, (-ν) a • C a) = -∑ a, ν a • C a := by
    simp [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  simp only [cartanBracket, hd, hs, neg_neg, mul_neg]
  rw [eq_neg_iff_add_eq_zero, ← smul_add, sub_add_sub_cancel, sub_self, smul_zero]

end CaseTwo

section Reflection

variable {ι : Type*} (A : Matrix ι ι ℤ)

/-- `a_ii = 2` when `(α_i, α_i) ≠ 0`.
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
theorem cartanOfGram_self (i : ι) (hA : A i i ≠ 0) : cartanOfGram A i i = 2 := by
  simp [cartanOfGram, Int.mul_ediv_cancel _ hA]

/-- `⟨s_i λ, α_i^∨⟩ = -⟨λ, α_i^∨⟩`.
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
theorem simpleReflectionWeight_self (i : ι) (n : ι → ℤ) (hA : A i i ≠ 0) :
    simpleReflectionWeight A i n i = -n i := by
  simp only [simpleReflectionWeight, cartanOfGram_self A i hA]
  ring

/-- `s_i` is an involution on weights.
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
theorem simpleReflectionWeight_involutive (i : ι) (n : ι → ℤ) (hA : A i i ≠ 0) :
    simpleReflectionWeight A i (simpleReflectionWeight A i n) = n := by
  funext j
  simp only [simpleReflectionWeight, cartanOfGram_self A i hA]
  ring

/-- The Gram matrix of `B_2`: `(α_1, α_1) = 4`, `(α_2, α_2) = 2`, `(α_1, α_2) = -2`. -/
def gramB2 : Matrix (Fin 2) (Fin 2) ℤ := !![4, -2; -2, 2]

/-- In `B_2` (`α_1` long), `s_1 ϖ_1 = ϖ_1 - α_1 = -ϖ_1 + 2ϖ_2` (`a_12 = -2`, `a_21 = -1`).
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
theorem simpleReflectionWeight_B2 : simpleReflectionWeight gramB2 0 ![1, 0] = ![-1, 2] := by
  funext j
  fin_cases j <;> rfl

end Reflection

section Braid

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}
  {M : Type*} [AddCommGroup M] [Module (DrinfeldJimbo k A P C) M]

/-- `x^{(0)} = 1`.
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
theorem dp_zero {K B : Type*} [Field K] [Ring B] [Algebra K B] (v : Kˣ) (d : ℤ) (x : B) :
    balancedDividedPower v d x 0 = 1 := by
  simp [balancedDividedPower, balancedFactorial]

/-- `x^{(1)} = x`.
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
theorem dp_one {K B : Type*} [Field K] [Ring B] [Algebra K B] (v : Kˣ) (d : ℤ) (x : B) :
    balancedDividedPower v d x 1 = x := by
  simp [balancedDividedPower, balancedFactorial, balancedInt]

/-- `x^n m = 0` implies `x^{(n)} m = 0`.
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
theorem dp_smul_eq_zero (v : (RatFunc k)ˣ) (d : ℤ) (X : DrinfeldJimbo k A P C) (n : ℕ) (m : M)
    (h : X ^ n • m = 0) : balancedDividedPower v d X n • m = 0 := by
  rw [balancedDividedPower, Algebra.smul_def, mul_smul, h, smul_zero]

/-- [Lu10, 5.2.2] on `L(1)`: `E x = 0`, `E F x = x`, `F² x = 0` give `P(s_i) x = F x`.
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
theorem braid_highest (i : ι) (x : M) (hE : (E i : DrinfeldJimbo k A P C) • x = 0)
    (hEF : (E i : DrinfeldJimbo k A P C) • (F i : DrinfeldJimbo k A P C) • x = x)
    (hFF : (F i : DrinfeldJimbo k A P C) • (F i : DrinfeldJimbo k A P C) • x = 0) :
    lusztigBraidOperator k A P C i 1 x = (F i : DrinfeldJimbo k A P C) • x := by
  have hF : ∀ c, 2 ≤ c → (F i : DrinfeldJimbo k A P C) ^ c • x = 0 := by
    intro c hc
    obtain ⟨m, rfl⟩ : ∃ m, c = m + 2 := ⟨c - 2, by omega⟩
    rw [pow_add, mul_smul, pow_two, mul_smul, hFF, smul_zero]
  have hEx : ∀ b, 1 ≤ b → (E i : DrinfeldJimbo k A P C) ^ b • x = 0 := by
    intro b hb
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
    rw [pow_succ, mul_smul, hE, smul_zero]
  have hEFx : ∀ b, 2 ≤ b →
      (E i : DrinfeldJimbo k A P C) ^ b • (F i : DrinfeldJimbo k A P C) • x = 0 := by
    intro b hb
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 2 := ⟨b - 2, by omega⟩
    rw [pow_add, mul_smul, pow_two, mul_smul, hEF, hE, smul_zero]
  rw [lusztigBraidOperator, finsum_eq_sum_of_support_subset _
    (s := {(1, 0, 0), (0, 0, 1), (1, 1, 1)}) ?_]
  · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    simp [dp_zero, dp_one, mul_smul, hEF]
  · rintro ⟨a, b, c⟩ ht
    rw [Function.mem_support] at ht
    by_contra hn
    apply ht
    dsimp only
    split_ifs with hcond
    · rw [mul_smul, mul_smul, mul_smul]
      by_cases hc : 2 ≤ c
      · rw [dp_smul_eq_zero _ _ _ _ _ (hF c hc), smul_zero, smul_zero, smul_zero]
      · have hc2 : c < 2 := by omega
        interval_cases c
        · rw [dp_zero, one_smul]
          by_cases hb : 1 ≤ b
          · rw [dp_smul_eq_zero _ _ _ _ _ (hEx b hb), smul_zero, smul_zero]
          · obtain rfl : b = 0 := by omega
            obtain rfl : a = 1 := by push_cast at hcond; omega
            exact absurd (by simp) hn
        · rw [dp_one]
          by_cases hb : 2 ≤ b
          · rw [dp_smul_eq_zero _ _ _ _ _ (hEFx b hb), smul_zero, smul_zero]
          · have hb2 : b < 2 := by omega
            interval_cases b
            · obtain rfl : a = 0 := by push_cast at hcond; omega
              exact absurd (by simp) hn
            · obtain rfl : a = 1 := by push_cast at hcond; omega
              exact absurd (by simp) hn
    · rfl

/-- [Lu10, 5.2.2] at `n = 0`: `P(s_i) x = x` when `E x = F x = 0`.
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
theorem braid_trivial (i : ι) (x : M)
    (hE : (E i : DrinfeldJimbo k A P C) • x = 0) (hF : (F i : DrinfeldJimbo k A P C) • x = 0) :
    lusztigBraidOperator k A P C i 0 x = x := by
  have hFc : ∀ c, 1 ≤ c → (F i : DrinfeldJimbo k A P C) ^ c • x = 0 := by
    intro c hc
    obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
    rw [pow_succ, mul_smul, hF, smul_zero]
  have hEb : ∀ b, 1 ≤ b → (E i : DrinfeldJimbo k A P C) ^ b • x = 0 := by
    intro b hb
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
    rw [pow_succ, mul_smul, hE, smul_zero]
  rw [lusztigBraidOperator, finsum_eq_single _ (0, 0, 0)]
  · simp [dp_zero]
  · rintro ⟨a, b, c⟩ hn
    dsimp only
    split_ifs with hcond
    · rw [mul_smul, mul_smul, mul_smul]
      by_cases hc : 1 ≤ c
      · rw [dp_smul_eq_zero _ _ _ _ _ (hFc c hc), smul_zero, smul_zero, smul_zero]
      · obtain rfl : c = 0 := by omega
        rw [dp_zero, one_smul]
        by_cases hb : 1 ≤ b
        · rw [dp_smul_eq_zero _ _ _ _ _ (hEb b hb), smul_zero, smul_zero]
        · obtain rfl : b = 0 := by omega
          obtain rfl : a = 0 := by push_cast at hcond; omega
          exact absurd rfl hn
    · rfl

omit [Fintype ι] [DecidableEq ι] in
/-- `s_{i₁} ⋯ s_{i_r} 0 = 0`.
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
theorem foldr_simpleReflectionWeight_zero (l : List ι) :
    l.foldr (simpleReflectionWeight A) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, ih]
    funext j
    simp [simpleReflectionWeight]

/-- Degenerate case: on the trivial module (`E_i x = F_i x = 0`, weight `0`), `P(w) = id` for every
word.
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
theorem lusztigBraidWordOperator_trivial (l : List ι) (x : M)
    (hE : ∀ i, (E i : DrinfeldJimbo k A P C) • x = 0)
    (hF : ∀ i, (F i : DrinfeldJimbo k A P C) • x = 0) :
    lusztigBraidWordOperator k A P C l 0 x = x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [lusztigBraidWordOperator, ih, foldr_simpleReflectionWeight_zero]
    exact braid_trivial i x (hE i) (hF i)

/-- `P(s_j s_i) x = P(s_j) P(s_i) x = F_j F_i x` on an `L(1)`-chain: `⟨λ, α_i^∨⟩ = 1` and
`⟨s_i λ, α_j^∨⟩ = 1` (the weight is updated to `s_i λ` before `P(s_j)` acts).
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
theorem lusztigBraidWordOperator_pair (i j : ι) (n : ι → ℤ) (x : M)
    (hE : (E i : DrinfeldJimbo k A P C) • x = 0)
    (hEF : (E i : DrinfeldJimbo k A P C) • (F i : DrinfeldJimbo k A P C) • x = x)
    (hFF : (F i : DrinfeldJimbo k A P C) • (F i : DrinfeldJimbo k A P C) • x = 0)
    (hE' : (E j : DrinfeldJimbo k A P C) • (F i : DrinfeldJimbo k A P C) • x = 0)
    (hEF' : (E j : DrinfeldJimbo k A P C) • (F j : DrinfeldJimbo k A P C) •
      (F i : DrinfeldJimbo k A P C) • x = (F i : DrinfeldJimbo k A P C) • x)
    (hFF' : (F j : DrinfeldJimbo k A P C) • (F j : DrinfeldJimbo k A P C) •
      (F i : DrinfeldJimbo k A P C) • x = 0)
    (hn : n i = 1) (hn' : n j - n i * cartanOfGram A i j = 1) :
    lusztigBraidWordOperator k A P C [j, i] n x =
      (F j : DrinfeldJimbo k A P C) • (F i : DrinfeldJimbo k A P C) • x := by
  have hs : simpleReflectionWeight A i n j = 1 := hn'
  simp only [lusztigBraidWordOperator, List.foldr_cons, List.foldr_nil]
  rw [hn, braid_highest i x hE hEF hFF, hs, braid_highest j _ hE' hEF' hFF']

/-- `intDegree (X^n) = n`.
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
theorem intDegree_X_pow (n : ℕ) : RatFunc.intDegree (RatFunc.X ^ n : RatFunc k) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ RatFunc.X_ne_zero) RatFunc.X_ne_zero, ih,
      RatFunc.intDegree_X]
    push_cast
    ring

/-- `v^a = v^b` in `k(v)` forces `a = b`.
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
theorem ratParam_zpow_inj {a b : ℤ}
    (h : ((ratParam k ^ a : (RatFunc k)ˣ) : RatFunc k) =
      ((ratParam k ^ b : (RatFunc k)ˣ) : RatFunc k)) :
    a = b := by
  have hdeg : ∀ m : ℤ, RatFunc.intDegree ((ratParam k ^ m : (RatFunc k)ˣ) : RatFunc k) = m := by
    intro m
    rw [Units.val_zpow_eq_zpow_val]
    show RatFunc.intDegree (RatFunc.X ^ m : RatFunc k) = m
    cases m with
    | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, intDegree_X_pow]
    | negSucc n =>
      rw [zpow_negSucc, RatFunc.intDegree_inv, intDegree_X_pow]
      rfl
  have := congrArg RatFunc.intDegree h
  rwa [hdeg, hdeg] at this

/-- `E_i F_i - F_i E_i = (K_{α_i} - K_{α_i}⁻¹)/(v_i - v_i⁻¹)` in `U_q`.
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
theorem E_mul_F_sub (i : ι) : (E i * F i - F i * E i : DrinfeldJimbo k A P C) =
    (((ratParam k ^ (A i i / 2) : (RatFunc k)ˣ) : RatFunc k) -
      ((ratParam k ^ (-(A i i / 2)) : (RatFunc k)ˣ) : RatFunc k))⁻¹ • (K (C i) - K (-C i)) := by
  have hrel := RingQuot.mkAlgHom_rel (RatFunc k)
    (DrinfeldJimbo.Rel.E_F (k := k) (A := A) (P := P) (C := C) i i)
  simpa only [ite_true, map_sub, map_mul, map_smul] using hrel

/-- `K_{-α_i} K_{α_i} = 1` in `U_q`.
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
theorem K_neg_mul_K (i : ι) : (K (-C i) * K (C i) : DrinfeldJimbo k A P C) = 1 := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k)
    (Rel.K_add (k := k) (A := A) (P := P) (C := C) (-C i) (C i))
  rw [map_mul] at h
  rw [h, neg_add_cancel, ← map_one (RingQuot.mkAlgHom (RatFunc k) (DrinfeldJimbo.Rel k A P C))]
  exact RingQuot.mkAlgHom_rel _ DrinfeldJimbo.Rel.K_zero

/-- For a highest weight vector with `⟨λ, α_i^∨⟩ = 1`, `E_i F_i x_λ = [1]_i x_λ = x_λ`.
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
theorem highestWeightVector_E_F {n : ι → ℤ} (x : HighestWeightVector k A P C M n) (i : ι)
    (hn : n i = 1) (hA : A i i / 2 ≠ 0) :
    (E i : DrinfeldJimbo k A P C) • (F i : DrinfeldJimbo k A P C) • x.vec = x.vec := by
  have hcomm : ∀ (u : DrinfeldJimbo k A P C) (r : RatFunc k) (y : M),
      u • algebraMap (RatFunc k) (DrinfeldJimbo k A P C) r • y =
        algebraMap (RatFunc k) (DrinfeldJimbo k A P C) r • u • y := by
    intro u r y
    rw [← mul_smul, ← mul_smul, Algebra.commutes]
  have hK : (K (C i) : DrinfeldJimbo k A P C) • x.vec =
      algebraMap (RatFunc k) (DrinfeldJimbo k A P C)
      ((ratParam k ^ (A i i / 2) : (RatFunc k)ˣ) : RatFunc k) • x.vec := by
    rw [x.K_smul_vec i, hn, mul_one]
  have hvv : ((ratParam k ^ (-(A i i / 2)) : (RatFunc k)ˣ) : RatFunc k) *
      ((ratParam k ^ (A i i / 2) : (RatFunc k)ˣ) : RatFunc k) = 1 := by
    rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  have hK' : (K (-C i) : DrinfeldJimbo k A P C) • x.vec =
      algebraMap (RatFunc k) (DrinfeldJimbo k A P C)
      ((ratParam k ^ (-(A i i / 2)) : (RatFunc k)ˣ) : RatFunc k) • x.vec := by
    calc (K (-C i) : DrinfeldJimbo k A P C) • x.vec
        = (K (-C i) : DrinfeldJimbo k A P C) • (algebraMap (RatFunc k) (DrinfeldJimbo k A P C)
            ((ratParam k ^ (-(A i i / 2)) : (RatFunc k)ˣ) : RatFunc k) •
              algebraMap (RatFunc k) (DrinfeldJimbo k A P C)
            ((ratParam k ^ (A i i / 2) : (RatFunc k)ˣ) : RatFunc k) • x.vec) := by
          rw [← mul_smul (algebraMap (RatFunc k) (DrinfeldJimbo k A P C) _), ← map_mul, hvv,
            map_one, one_smul]
      _ = algebraMap (RatFunc k) (DrinfeldJimbo k A P C)
            ((ratParam k ^ (-(A i i / 2)) : (RatFunc k)ˣ) : RatFunc k) •
            (K (-C i) : DrinfeldJimbo k A P C) • (K (C i) : DrinfeldJimbo k A P C) • x.vec := by
          rw [← hK, hcomm]
      _ = _ := by rw [← mul_smul (K (-C i)), K_neg_mul_K, one_smul]
  have hD : ((ratParam k ^ (A i i / 2) : (RatFunc k)ˣ) : RatFunc k) -
      ((ratParam k ^ (-(A i i / 2)) : (RatFunc k)ˣ) : RatFunc k) ≠ 0 := by
    intro h0
    have := ratParam_zpow_inj (sub_eq_zero.mp h0)
    omega
  have hEF : (E i * F i : DrinfeldJimbo k A P C) = (E i * F i - F i * E i) + F i * E i := by abel
  rw [← mul_smul, hEF, add_smul, mul_smul (F i), x.E_smul_vec, smul_zero, add_zero, E_mul_F_sub,
    Algebra.smul_def, mul_smul, sub_smul, hK, hK', ← sub_smul, ← map_sub, ← mul_smul, ← map_mul,
    inv_mul_cancel₀ hD, map_one, one_smul]

/-- `x_{s_i} = P(s_i) x_λ = F_i^{(1)} x_λ = F_i x_λ` when `⟨λ, α_i^∨⟩ = 1` and `F_i² x_λ = 0`
([Lu10, 5.2.2]; `E_i F_i x_λ = x_λ` comes from `K_{α_i} x_λ = v_i x_λ`).
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
theorem extremalVector_single {n : ι → ℤ} (x : HighestWeightVector k A P C M n) (i : ι)
    (hn : n i = 1) (hA : A i i / 2 ≠ 0)
    (hFF : (F i : DrinfeldJimbo k A P C) • (F i : DrinfeldJimbo k A P C) • x.vec = 0) :
    x.extremalVector [i] = (F i : DrinfeldJimbo k A P C) • x.vec := by
  simp only [HighestWeightVector.extremalVector, lusztigBraidWordOperator, List.foldr_nil, hn]
  exact braid_highest i x.vec (x.E_smul_vec i) (highestWeightVector_E_F x i hn hA) hFF

/-- A highest weight vector determines its weight: the same `x_λ` cannot have two weights.
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
theorem highestWeightVector_weight_unique {n n' : ι → ℤ} (x : HighestWeightVector k A P C M n)
    (x' : HighestWeightVector k A P C M n') (hx : x.vec = x'.vec) (hA : ∀ i, A i i / 2 ≠ 0) :
    n = n' := by
  funext i
  have h := x.K_smul_vec i
  rw [hx, x'.K_smul_vec i] at h
  by_contra hne
  have hab : ((ratParam k ^ (A i i / 2 * n' i) : (RatFunc k)ˣ) : RatFunc k) -
      ((ratParam k ^ (A i i / 2 * n i) : (RatFunc k)ˣ) : RatFunc k) ≠ 0 := by
    intro h0
    have := mul_left_cancel₀ (hA i) (ratParam_zpow_inj (sub_eq_zero.mp h0))
    exact hne (by omega)
  have h2 : algebraMap (RatFunc k) (DrinfeldJimbo k A P C)
      (((ratParam k ^ (A i i / 2 * n' i) : (RatFunc k)ˣ) : RatFunc k) -
        ((ratParam k ^ (A i i / 2 * n i) : (RatFunc k)ˣ) : RatFunc k)) • x'.vec = 0 := by
    rw [map_sub, sub_smul, h, sub_self]
  apply x'.vec_ne_zero
  rw [← one_smul (DrinfeldJimbo k A P C) x'.vec,
    ← map_one (algebraMap (RatFunc k) (DrinfeldJimbo k A P C)), ← inv_mul_cancel₀ hab, map_mul,
    mul_smul, h2, smul_zero]

end Braid

section Weyl

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}
  {M : Type*} [AddCommGroup M] [Module (DrinfeldJimbo k A P C) M]
  {𝕜 H : Type*} [Field 𝕜] [CharZero 𝕜] [AddCommGroup H] [Module 𝕜 H]
  (Rz : (cartanOfGram A)ᵀ.Realization 𝕜 H) (hA : (cartanOfGram A)ᵀ.IsGeneralizedCartan)

omit [DecidableEq ι] in
/-- `reducedWord w` is a reduced word of `w`.
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
theorem isReducedWord_reducedWord (w : Rz.weylGroup hA) :
    Rz.IsReducedWord hA w (Rz.reducedWord hA w) := by
  unfold Matrix.Realization.reducedWord
  exact Classical.choose_spec _

omit [DecidableEq ι] in
/-- The chosen reduced word of `1` is empty.
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
theorem reducedWord_one : Rz.reducedWord hA 1 = [] :=
  List.eq_nil_of_length_eq_zero
    (Nat.le_zero.mp ((isReducedWord_reducedWord Rz hA 1).2 [] (by simp)))

omit [DecidableEq ι] [CharZero 𝕜] in
/-- `s_j α_i = α_i - a_ji' α_j`, with `a' = (cartanOfGram A)ᵀ` the realized matrix.
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
theorem simpleReflection_apply_simpleRoot (i j : ι) :
    Rz.simpleReflection hA j (Rz.simpleRoot i) =
      Rz.simpleRoot i - ((cartanOfGram A)ᵀ j i : 𝕜) • Rz.simpleRoot j := by
  rw [Matrix.Realization.simpleReflection, Module.reflection_apply]
  simp [Rz.simpleRoot_simpleCoroot]

omit [DecidableEq ι] in
/-- `s_i ≠ 1` (`s_i α_i = -α_i ≠ α_i`).
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
theorem simpleReflection_ne_one (i : ι) : Rz.simpleReflection hA i ≠ 1 := by
  intro h
  have h1 := simpleReflection_apply_simpleRoot Rz hA i i
  rw [h, hA.diag i] at h1
  have h1' : Rz.simpleRoot i = Rz.simpleRoot i - ((2 : ℤ) : 𝕜) • Rz.simpleRoot i := h1
  have h2 : (2 : 𝕜) • Rz.simpleRoot i = 0 := by
    have h3 : ((2 : ℤ) : 𝕜) • Rz.simpleRoot i = 0 := by
      rwa [eq_comm, sub_eq_self] at h1'
    simpa using h3
  exact Rz.linearIndependent_simpleRoot.ne_zero i
    ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

omit [DecidableEq ι] in
/-- `s_j = s_i` forces `j = i` (the simple roots are linearly independent).
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
theorem simpleReflection_injective : Function.Injective (Rz.simpleReflection hA) := by
  intro j i h
  by_contra hji
  have h1 := simpleReflection_apply_simpleRoot Rz hA i j
  rw [h, simpleReflection_apply_simpleRoot Rz hA i i, hA.diag i] at h1
  obtain ⟨c, hc⟩ : ∃ c : 𝕜, ((cartanOfGram A)ᵀ j i : 𝕜) = c := ⟨_, rfl⟩
  rw [hc, sub_right_inj] at h1
  have hli : LinearIndependent 𝕜 ![Rz.simpleRoot i, Rz.simpleRoot j] := by
    have := Rz.linearIndependent_simpleRoot.comp ![i, j] (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [eq_comm])
    convert this using 1
    ext a
    fin_cases a <;> rfl
  have h2 : ((2 : ℤ) : 𝕜) • Rz.simpleRoot i + (-c) • Rz.simpleRoot j = 0 := by
    rw [h1]
    module
  have h3 := ((LinearIndependent.pair_iff.mp hli) _ _ h2).1
  norm_num at h3

omit [DecidableEq ι] in
/-- The chosen reduced word of `s_i` is `[i]`.
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
theorem reducedWord_simpleReflection (i : ι) :
    Rz.reducedWord hA ⟨Rz.simpleReflection hA i, Subgroup.subset_closure ⟨i, rfl⟩⟩ = [i] := by
  obtain ⟨hprod, hmin⟩ := isReducedWord_reducedWord Rz hA
    ⟨Rz.simpleReflection hA i, Subgroup.subset_closure ⟨i, rfl⟩⟩
  have hle := hmin [i] (by simp)
  match hl : Rz.reducedWord hA ⟨Rz.simpleReflection hA i, Subgroup.subset_closure ⟨i, rfl⟩⟩,
    hprod, hle with
  | [], hp, _ => exact absurd hp.symm (by simpa using simpleReflection_ne_one Rz hA i)
  | [j], hp, _ => simpa using simpleReflection_injective Rz hA (by simpa using hp)
  | _ :: _ :: _, _, hle => simp at hle

/-- `x_1 = x_λ` for the `W`-indexed extremal weight vector.
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
theorem weylExtremalVector_one {n : ι → ℤ} (x : HighestWeightVector k A P C M n) :
    x.weylExtremalVector Rz hA 1 = x.vec := by
  simp only [HighestWeightVector.weylExtremalVector, lusztigWeylOperator, reducedWord_one]
  rfl

/-- `x_{s_i} = P(s_i) x_λ` (with `⟨λ, α_i^∨⟩`) for the `W`-indexed extremal weight vector.
Catalogue: rt-con-extremal-weight-vectors-quantum-group-module. -/
theorem weylExtremalVector_simpleReflection {n : ι → ℤ} (x : HighestWeightVector k A P C M n)
    (i : ι) :
    x.weylExtremalVector Rz hA ⟨Rz.simpleReflection hA i, Subgroup.subset_closure ⟨i, rfl⟩⟩ =
      lusztigBraidOperator k A P C i (n i) x.vec := by
  simp only [HighestWeightVector.weylExtremalVector, lusztigWeylOperator,
    reducedWord_simpleReflection]
  rfl

end Weyl

end ExtremalVectorSanity
