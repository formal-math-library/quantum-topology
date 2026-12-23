import Canon.Lemmas.ComplementaryLemmas.FormalGroup.HazewinkelLog
import Canon.RingTheory.FormalGroup.Universal
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

namespace MvFormalGroup.Sanity

open MvFormalGroup MvPowerSeries

/-- Test (remark in (11.1.2)): each `e(i)` lies in `D`. -/
theorem single_one_mem_nonPrimePowerIndices {K : Type*} (i : K) :
    Finsupp.single i 1 ∈ Finsupp.nonPrimePowerIndices K := by
  refine ⟨Finsupp.single_ne_zero.mpr one_ne_zero, fun j k hk h ↦ ?_⟩
  have h' := congrArg Finsupp.degree h
  rw [Finsupp.degree_single, Finsupp.degree_single] at h'
  subst h'
  exact not_isPrimePow_one hk

/-- `4 = 2²` is a prime power. -/
theorem isPrimePow_four : IsPrimePow 4 :=
  (isPrimePow_nat_iff 4).2 ⟨2, 2, Nat.prime_two, two_pos, rfl⟩

/-- Non-instance: `4 e(i) = 2² e(i)` is not in `D`. -/
theorem single_four_not_mem_nonPrimePowerIndices {K : Type*} (i : K) :
    Finsupp.single i 4 ∉ Finsupp.nonPrimePowerIndices K :=
  fun h ↦ h.2 i 4 isPrimePow_four rfl

/-- The normalisation `U(i, e(j)) = δᵢⱼ`. -/
theorem hazewinkelU_single_one {m : ℕ} (i j : Fin m) :
    hazewinkelU ℤ m i (Finsupp.single j 1) = if j = i then 1 else 0 := by
  simp only [hazewinkelU, Finsupp.degree_single, Nat.not_ofNat_le_one, ↓reduceDIte,
      Finsupp.single_left_inj one_ne_zero]

/-- Orientation of `U_q = (U(i, q e(j)))_{i,j}`: in dimension 2 the `(1, 2)` entry of `U_2` is
`U(1, 2 e(2))`. -/
theorem hazewinkelUMatrix_two_zero_one : hazewinkelUMatrix ℤ 2 2 0 1 =
    MvPolynomial.X ((0 : Fin 2), ⟨Finsupp.single 1 2, by simp only [Fin.isValue,
        Finsupp.degree_single, Std.le_refl]⟩) := by
  have h : (2 • Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) = Finsupp.single 1 2 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  simp only [hazewinkelUMatrix, Matrix.of_apply, hazewinkelU]
  rw [h, dif_pos (show 2 ≤ (Finsupp.single (1 : Fin 2) 2).degree by simp only [Fin.isValue,
      Finsupp.degree_single, Std.le_refl])]

/-- An explicit `n(q₁, …, q_t)`: `1`, except `p₂^{(p₁ - 1)(r - 1)}` when `p₁ ≠ p₂`. -/
def explicitChoiceN : List ℕ → ℤ
  | [] => 1
  | [_] => 1
  | q₁ :: q₂ :: l => if q₁.minFac = q₂.minFac then 1 else
      (q₂.minFac : ℤ) ^
        ((q₁.minFac - 1) * ((q₂ :: l).takeWhile fun x ↦ x.minFac = q₂.minFac).length)

/-- Non-vacuity of (11.1.1): the congruences have a solution (Fermat's little theorem). -/
theorem nonempty_hazewinkelChoice : Nonempty HazewinkelChoice := ⟨{
  n := explicitChoiceN
  n_singleton := fun _ _ ↦ rfl
  modEq_one := fun q l hl ↦ by
    have hp : q.minFac.Prime := Nat.minFac_prime (hl q (by simp only [List.mem_cons,
        true_or])).one_lt.ne'
    cases l with
    | nil => exact Int.ModEq.refl _
    | cons q₂ l =>
      have hp₂ : q₂.minFac.Prime := Nat.minFac_prime (hl q₂ (by simp only [List.mem_cons, true_or,
          or_true])).one_lt.ne'
      by_cases h : q.minFac = q₂.minFac
      · simp only [explicitChoiceN, if_pos h]
        exact Int.ModEq.refl _
      · have ht : ((q :: q₂ :: l).takeWhile fun x ↦ x.minFac = q.minFac).length = 1 := by
          simp only [decide_true, List.takeWhile_cons_of_pos, Ne.symm h, decide_false,
              Bool.false_eq_true, not_false_eq_true, List.takeWhile_cons_of_neg, List.length_cons,
              List.length_nil, zero_add]
        simp only [explicitChoiceN, if_neg h]
        rw [ht]
        simp only [pow_one]
        rw [pow_mul]
        have hc : IsCoprime (q₂.minFac : ℤ) q.minFac :=
          Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp₂ hp).2 (Ne.symm h))
        simpa only [one_pow] using (Int.ModEq.pow_card_sub_one_eq_one hp hc).pow _
  modEq_zero := fun q₁ q₂ l hl hne ↦ by
    have hp : q₁.minFac.Prime := Nat.minFac_prime (hl q₁ (by simp only [List.mem_cons,
        true_or])).one_lt.ne'
    simp only [explicitChoiceN, if_neg hne]
    exact Int.modEq_zero_iff_dvd.2
      (pow_dvd_pow _ (Nat.le_mul_of_pos_left _ (by have := hp.two_le; omega))) }⟩

/-- Test (note after (11.1.4)): `a_{e(i)}` is the `i`-th unit vector, so `h_U(X) ≡ X` in
degree 1. -/
theorem hazewinkelLogCoeff_single_one {m : ℕ} (χ : HazewinkelChoice) (i : Fin m) :
    hazewinkelLogCoeff m χ (Finsupp.single i 1) = Pi.single i 1 := by
  have hS : {x : List ℕ × (Fin m →₀ ℕ) | (∀ q ∈ x.1, IsPrimePow q) ∧
      x.2 ∈ Finsupp.nonPrimePowerIndices (Fin m) ∧ x.1.prod • x.2 = Finsupp.single i 1} =
      {([], Finsupp.single i 1)} := by
    ext ⟨l, d⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hl, -, he⟩
      cases l with
      | nil => simpa only [true_and, List.prod_nil, one_smul] using he
      | cons q l =>
        have h1 := congrArg Finsupp.degree he
        rw [map_nsmul, Finsupp.degree_single, smul_eq_mul, List.prod_cons, mul_assoc] at h1
        have := (hl q (by simp only [List.mem_cons, true_or])).two_le
        have := Nat.eq_one_of_mul_eq_one_right h1
        omega
    · rintro ⟨rfl, rfl⟩
      exact ⟨by simp only [List.not_mem_nil, IsEmpty.forall_iff,
          implies_true], single_one_mem_nonPrimePowerIndices i, by simp only [List.prod_nil,
          one_smul]⟩
  rw [hazewinkelLogCoeff, hS, finsum_mem_singleton]
  funext j
  by_cases h : j = i
  · subst h
    simp only [HazewinkelChoice.seqCoeff, hazewinkelMonomial, Pi.smul_apply, hazewinkelUVec,
        hazewinkelU, Finsupp.degree_single, Nat.not_ofNat_le_one, ↓reduceDIte, ↓reduceIte, one_smul,
        Pi.single_eq_same]
  · simp only [HazewinkelChoice.seqCoeff, hazewinkelMonomial, Pi.smul_apply, hazewinkelUVec,
      hazewinkelU, Finsupp.degree_single, Nat.not_ofNat_le_one, ↓reduceDIte,
      Finsupp.single_left_inj one_ne_zero, Ne.symm h, ↓reduceIte, smul_zero, ne_eq, h,
      not_false_eq_true, Pi.single_eq_of_ne]

/-- Computation (11.1.3) in dimension 1:
`a_4 = (n(4)/2) U_4 + (n(2,2)/2)(n(2)/2) U_2 U_2^{(2)}` (denominators `pᵢ`, not `qᵢ`; the twist
`U_2^{(2)} = U_2²`). -/
theorem hazewinkelLogCoeff_four (χ : HazewinkelChoice) :
    hazewinkelLogCoeff 1 χ (Finsupp.single 0 4) 0 =
      ((χ.n [4] : ℚ) / 2) • hazewinkelU ℚ 1 0 (Finsupp.single 0 4) +
        ((χ.n [2, 2] : ℚ) / 2 * ((χ.n [2] : ℚ) / 2)) •
          hazewinkelU ℚ 1 0 (Finsupp.single 0 2) ^ 3 := by
  have h2 : IsPrimePow 2 := Nat.prime_two.isPrimePow
  have hS : {x : List ℕ × (Fin 1 →₀ ℕ) | (∀ q ∈ x.1, IsPrimePow q) ∧
      x.2 ∈ Finsupp.nonPrimePowerIndices (Fin 1) ∧ x.1.prod • x.2 = Finsupp.single 0 4} =
      {([4], Finsupp.single 0 1), ([2, 2], Finsupp.single 0 1)} := by
    ext ⟨l, d⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hl, hd, he⟩
      obtain ⟨k, hk⟩ : ∃ k, d 0 = k := ⟨_, rfl⟩
      have hd' : d = Finsupp.single 0 k :=
        Finsupp.unique_ext (by simp only [Fin.default_eq_zero, Fin.isValue, hk,
            Finsupp.single_eq_same])
      subst hd'
      rw [Finsupp.smul_single, smul_eq_mul] at he
      have hlk : l.prod * k = 4 := by simpa only [Fin.isValue,
          Finsupp.single_eq_same] using congrArg (· 0) he
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by simp only [h0, mul_zero,
          OfNat.zero_ne_ofNat] at hlk
      have hk4 : k ≤ 4 := Nat.le_of_dvd (by norm_num) (Dvd.intro_left _ hlk)
      interval_cases k
      · have hp : l.prod = 4 := by simpa only [mul_one] using hlk
        match l, hl, hp with
        | [], _, hp => simp only [List.prod_nil, OfNat.one_ne_ofNat] at hp
        | [a], _, hp => simp only [List.prod_cons, List.prod_nil, mul_one] at hp; simp only [hp,
            Fin.isValue, and_self, List.cons.injEq, Nat.reduceEqDiff, List.ne_cons_self, and_true,
            or_false]
        | [a, b], hl, hp =>
          have ha := (hl a (by simp only [List.mem_cons, List.not_mem_nil, or_false,
              true_or])).two_le
          have hb := (hl b (by simp only [List.mem_cons, List.not_mem_nil, or_false,
              or_true])).two_le
          simp only [List.prod_cons, List.prod_nil, mul_one] at hp
          have : a ≤ 2 := by nlinarith
          obtain rfl : a = 2 := by omega
          obtain rfl : b = 2 := by omega
          simp only [List.cons.injEq, Nat.reduceEqDiff, List.cons_ne_self, and_self, Fin.isValue,
              and_true, or_true]
        | a :: b :: c :: r, hl, hp =>
          exfalso
          have ha := (hl a (by simp only [List.mem_cons, true_or])).two_le
          have hb := (hl b (by simp only [List.mem_cons, true_or, or_true])).two_le
          have hc := (hl c (by simp only [List.mem_cons, true_or, or_true])).two_le
          have hr : 1 ≤ r.prod := by
            rcases Nat.eq_zero_or_pos r.prod with h | h
            · simp only [List.prod_cons, h, mul_zero, OfNat.zero_ne_ofNat] at hp
            · exact h
          simp only [List.prod_cons] at hp
          have := Nat.mul_le_mul ha (Nat.mul_le_mul hb (Nat.mul_le_mul hc hr))
          linarith
      · exact absurd rfl (hd.2 0 2 h2)
      · omega
      · exact absurd rfl (hd.2 0 4 isPrimePow_four)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by simpa only [List.mem_cons, List.not_mem_nil, or_false,
          forall_eq] using isPrimePow_four, single_one_mem_nonPrimePowerIndices 0,
          by simp only [List.prod_cons, List.prod_nil, mul_one, Fin.isValue, Finsupp.smul_single,
              smul_eq_mul]⟩
      · exact ⟨by simpa only [List.mem_cons, List.not_mem_nil, or_false, or_self,
          forall_eq] using h2, single_one_mem_nonPrimePowerIndices 0,
          by simp only [List.prod_cons, List.prod_nil, mul_one, Nat.reduceMul, Fin.isValue,
              Finsupp.smul_single, smul_eq_mul]⟩
  have hne : ([4], Finsupp.single (0 : Fin 1) 1) ≠ ([2,
      2], Finsupp.single 0 1) := by simp only [Fin.isValue, ne_eq, Prod.mk.injEq, List.cons.injEq,
      Nat.reduceEqDiff, List.ne_cons_self, and_self, and_true, not_false_eq_true]
  have hm4 : Nat.minFac 4 = 2 := (Nat.minFac_eq_two_iff 4).2 ⟨2, rfl⟩
  have hm2 : Nat.minFac 2 = 2 := Nat.prime_two.minFac_eq
  have hU (k : ℕ) : hazewinkelU ℚ 1 0 (k • Finsupp.single 0 1) =
      hazewinkelU ℚ 1 0 (Finsupp.single 0 k) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have hU2 : hazewinkelU ℚ 1 0 (Finsupp.single 0 2) =
      MvPolynomial.X (0, ⟨Finsupp.single 0 2, by simp only [Fin.isValue, Finsupp.degree_single,
          Std.le_refl]⟩) := by
    simp only [hazewinkelU]
    rw [dif_pos (show 2 ≤ (Finsupp.single (0 : Fin 1) 2).degree by simp only [Fin.isValue,
        Finsupp.degree_single, Std.le_refl])]
  have he1 : hazewinkelU ℚ 1 0 (Finsupp.single 0 1) = 1 := by
    simp only [hazewinkelU, Fin.isValue, Finsupp.degree_single, Nat.not_ofNat_le_one, ↓reduceDIte,
        ↓reduceIte]
  rw [hazewinkelLogCoeff, hS, finsum_mem_pair hne]
  simp only [Pi.add_apply, Pi.smul_apply, HazewinkelChoice.seqCoeff, hazewinkelMonomial,
    hazewinkelUMatrix, hazewinkelUVec, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_one, hm4, hm2, hU, he1, map_one, mul_one, hU2, MvPolynomial.expand_X]
  simp only [Nat.cast_ofNat, MvPolynomial.smul_eq_C_mul]
  ring

/-- `d(4) = n(4)/2`: the denominator is the prime `p = 2`, not the prime power `q = 4`. -/
theorem seqCoeff_four (χ : HazewinkelChoice) : χ.seqCoeff [4] = χ.n [4] / 2 := by
  simp only [HazewinkelChoice.seqCoeff, (Nat.minFac_eq_two_iff 4).2 ⟨2, rfl⟩, Nat.cast_ofNat,
      mul_one]

/-- `d(2, 3) = (n(2, 3)/2)(n(3)/3)`: the factors are indexed by final segments. -/
theorem seqCoeff_two_three (χ : HazewinkelChoice) :
    χ.seqCoeff [2, 3] = χ.n [2, 3] / 2 * (χ.n [3] / 3) := by
  simp only [HazewinkelChoice.seqCoeff, Nat.prime_two.minFac_eq, Nat.cast_ofNat,
      Nat.prime_three.minFac_eq, mul_one]

/-- Instance of (11.2.2)-(11.2.3): `3 d(3, 2) = (n(3, 2)/2) n(2)` is an integer, since
`n(3, 2) ≡ 0 mod 2`. -/
theorem exists_three_mul_seqCoeff_eq_int (χ : HazewinkelChoice) :
    ∃ z : ℤ, 3 * χ.seqCoeff [3, 2] = z := by
  have h := χ.modEq_zero 3 2 []
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        Nat.prime_three.isPrimePow, forall_eq, Nat.prime_two.isPrimePow, and_self])
    (by simp only [Nat.prime_three.minFac_eq, Nat.prime_two.minFac_eq, ne_eq, Nat.succ_ne_self,
        not_false_eq_true])
  have h' : (2 : ℤ) ∣ χ.n [3, 2] := by
    simpa only [Nat.prime_two.minFac_eq, Nat.cast_ofNat, Nat.minFac_eq_two_iff, dvd_refl,
        decide_true, List.takeWhile_cons_of_pos, List.takeWhile_nil, List.length_cons,
        List.length_nil, zero_add, pow_one] using Int.modEq_zero_iff_dvd.1 h
  obtain ⟨c, hc⟩ := h'
  refine ⟨c * χ.n [2], ?_⟩
  rw [show χ.seqCoeff [3, 2] = χ.n [3, 2] / 3 * (χ.n [2] / 2) by
    simp only [HazewinkelChoice.seqCoeff, Nat.prime_three.minFac_eq, Nat.cast_ofNat,
        Nat.prime_two.minFac_eq, mul_one], hc]
  push_cast
  ring

/-- The additive law `G_a^m` is curvilinear (it has no nonlinear terms). -/
theorem additive_isCurvilinear (A : Type*) [CommRing A] (m : ℕ) :
    (additive A m).IsCurvilinear := by
  rintro i e ⟨j, hj⟩ ⟨j', hj'⟩ -
  show coeff e (X (0, i) + X (1, i)) = 0
  rw [map_add, coeff_X, coeff_X, if_neg, if_neg, add_zero]
  all_goals rintro rfl; simp only [Fin.isValue, ne_eq, Prod.mk.injEq, zero_ne_one, false_and,
      not_false_eq_true, Finsupp.single_eq_of_ne, not_true_eq_false, Finsupp.single_apply, true_and,
      ite_eq_right_iff, one_ne_zero, imp_false, Decidable.not_not] at hj hj'

/-- Degenerate case: every 1-dimensional law is curvilinear (`k l = 0` forces `k = 0` or
`l = 0`). -/
theorem isCurvilinear_of_dim_one {A : Type*} [CommRing A] (F : MvFormalGroup A 1) :
    F.IsCurvilinear := by
  rintro i e ⟨j, hj⟩ ⟨j', hj'⟩ hd
  have hjj : j' = j := Subsingleton.elim _ _
  subst hjj
  exact ((hd j').elim hj hj').elim

/-- The components of the 3-dimensional Heisenberg law `(X₀ + Y₀, X₁ + Y₁, X₂ + Y₂ + X₀Y₁)`. -/
def curvHeisenbergSeries : Fin 3 → MvPowerSeries (Fin 2 × Fin 3) ℤ := fun i ↦
  ((![MvPolynomial.X (0, 0) + MvPolynomial.X (1, 0), MvPolynomial.X (0, 1) + MvPolynomial.X (1, 1),
    MvPolynomial.X (0, 2) + MvPolynomial.X (1, 2) + MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1)] :
      Fin 3 → MvPolynomial (Fin 2 × Fin 3) ℤ) i : MvPowerSeries (Fin 2 × Fin 3) ℤ)

/-- The Heisenberg law evaluates as the Heisenberg group product. -/
theorem subst₂_curvHeisenbergSeries {τ : Type} (a b : Fin 3 → MvPowerSeries τ ℤ) :
    subst₂ curvHeisenbergSeries a b = ![a 0 + b 0, a 1 + b 1, a 2 + b 2 + a 0 * b 1] := by
  funext i
  simp only [subst₂, curvHeisenbergSeries, subst_coe]
  fin_cases i <;> simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val',
      Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, map_add,
      MvPolynomial.aeval_X, Matrix.cons_val_one, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      map_mul]

/-- The Heisenberg law, a 3-dimensional formal group law over `ℤ`. -/
def curvHeisenberg : MvFormalGroup ℤ 3 where
  toFun := curvHeisenbergSeries
  truncTotal_two i := by
    have hXX : truncTotal 2 (X (0, 0) * X (1, 1) : MvPowerSeries (Fin 2 × Fin 3) ℤ) = 0 := by
      ext d
      rw [coeff_truncTotal_eq_ite, MvPolynomial.coeff_zero]
      split_ifs with h
      · rw [X_def, X_def, monomial_mul_monomial, coeff_monomial, if_neg]
        rintro rfl
        simp only [Fin.isValue, map_add, Finsupp.degree_single, Nat.reduceAdd,
            lt_self_iff_false] at h
      · rfl
    fin_cases i
    · simp only [curvHeisenbergSeries, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero,
        MvPolynomial.coe_add, MvPolynomial.coe_X, map_add]
    · simp only [curvHeisenbergSeries, Fin.isValue, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_zero, MvPolynomial.coe_add, MvPolynomial.coe_X, map_add]
    · simp only [curvHeisenbergSeries, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val,
        MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_mul, map_add, hXX, add_zero]
  assoc := by
    simp only [subst₂_curvHeisenbergSeries]
    funext i
    fin_cases i <;> simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk] <;> ring

/-- Non-instance: the Heisenberg law is not curvilinear (the term `X₀Y₁` in the third component,
`k = e(0)`, `l = e(1)`, `kl = 0`). -/
theorem heisenberg_not_isCurvilinear : ¬ curvHeisenberg.IsCurvilinear := by
  intro h
  have e := h 2 (Finsupp.single ((0 : Fin 2), (0 : Fin 3)) 1 +
      Finsupp.single ((1 : Fin 2), (1 : Fin 3)) 1)
    ⟨0, by simp only [Fin.isValue, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, ne_eq,
        Prod.mk.injEq, zero_ne_one, and_self, not_false_eq_true, Finsupp.single_eq_of_ne, add_zero,
        one_ne_zero]⟩ ⟨1, by simp only [Fin.isValue, Finsupp.coe_add, Pi.add_apply, ne_eq,
        Prod.mk.injEq, one_ne_zero, and_self, not_false_eq_true, Finsupp.single_eq_of_ne,
        Finsupp.single_eq_same, zero_add]⟩ (fun j ↦ by fin_cases j <;> simp only [Fin.isValue,
        Fin.zero_eta, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, ne_eq, Prod.mk.injEq,
        zero_ne_one, and_self, not_false_eq_true, Finsupp.single_eq_of_ne, add_zero, one_ne_zero,
        and_true, and_false, or_true, Fin.mk_one, zero_add, or_false, Fin.reduceFinMk, Fin.reduceEq,
        or_self])
  have hne (s : Fin 2 × Fin 3) : Finsupp.single ((0 : Fin 2), (0 : Fin 3)) 1 +
      Finsupp.single ((1 : Fin 2), (1 : Fin 3)) 1 ≠ Finsupp.single s 1 := fun hs ↦ by
    simpa only [Fin.isValue, map_add, Finsupp.degree_single, Nat.reduceAdd,
        OfNat.ofNat_ne_one] using congrArg Finsupp.degree hs
  simp only [Fin.isValue, curvHeisenberg, curvHeisenbergSeries, Matrix.cons_val, MvPolynomial.coe_add,
      MvPolynomial.coe_X, X_def, MvPolynomial.coe_mul, monomial_mul_monomial, mul_one, map_add,
      coeff_monomial, hne, ↓reduceIte, add_zero, zero_add, one_ne_zero] at e

/-- Degenerate case: in dimension 0 every law over `ℤ` is universal curvilinear (`ℤ` is initial). -/
theorem isUniversalCurvilinear_int_dim_zero (F : MvFormalGroup ℤ 0) :
    F.IsUniversalCurvilinear :=
  ⟨⟨funext fun i ↦ i.elim0⟩, by intro i; exact i.elim0, fun B _ _ _ _ ↦
    ⟨Int.castRingHom B, fun i ↦ i.elim0, fun φ _ ↦ RingHom.ext_int φ _⟩⟩

/-- Non-instance (uniqueness): in dimension 0 no law over `ℤ[X]` is universal curvilinear
(`X ↦ 0` and `X ↦ 1` both push it to the law over `ℤ`). -/
theorem not_isUniversalCurvilinear_polynomial_dim_zero (F : MvFormalGroup (Polynomial ℤ) 0) :
    ¬ F.IsUniversalCurvilinear := by
  rintro ⟨-, -, h⟩
  obtain ⟨φ, -, hφ⟩ := h ℤ (additive ℤ 0) ⟨funext fun i ↦ i.elim0⟩ (by intro i; exact i.elim0)
  have h0 := hφ (Polynomial.evalRingHom 0) (fun i ↦ i.elim0)
  have h1 := hφ (Polynomial.evalRingHom 1) (fun i ↦ i.elim0)
  have := congrArg (· Polynomial.X) (h0.trans h1.symm)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, zero_ne_one] at this

/-- Non-instance (existence): in dimension 0 no law over `ℚ` is universal curvilinear (there is
no ring homomorphism `ℚ → ℤ/2`). -/
theorem not_isUniversalCurvilinear_rat_dim_zero (F : MvFormalGroup ℚ 0) :
    ¬ F.IsUniversalCurvilinear := by
  rintro ⟨-, -, h⟩
  obtain ⟨φ, -, -⟩ :=
    h (ZMod 2) (additive (ZMod 2) 0) ⟨funext fun i ↦ i.elim0⟩ (by intro i; exact i.elim0)
  have h2 : φ 2 = 0 := by rw [map_ofNat]; decide
  exact two_ne_zero (φ.injective (h2.trans (map_zero φ).symm))

/-- The power series agree below degree `2` if their truncations do. -/
theorem coeff_eq_of_truncTotal_two {τ K : Type*} [Finite τ] [CommRing K] {G L : MvPowerSeries τ K}
    (h : truncTotal 2 G = truncTotal 2 L) {d : τ →₀ ℕ} (hd : d.degree < 2) :
    coeff d G = coeff d L := by
  rw [← coeff_truncTotal G hd, ← coeff_truncTotal L hd, h]

/-- A product `∏ G_s^{d_s}` of series without constant term has no coefficient in degree
below `|d|`. -/
theorem coeff_prod_pow_eq_zero {σ τ K : Type*} [CommRing K] (G : σ → MvPowerSeries τ K)
    (hG : ∀ s, constantCoeff (G s) = 0) {d : σ →₀ ℕ} {E : τ →₀ ℕ} (h : E.degree < d.degree) :
    coeff E (d.prod fun s k ↦ G s ^ k) = 0 := by
  rw [Finsupp.prod]
  refine coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr h)
    (.trans ?_ (le_order_prod _ d.support)))
  exact_mod_cast Finset.sum_le_sum fun i _ ↦ le_order_pow_of_constantCoeff_eq_zero _ (hG i)

/-- In degree `2`, the coefficients of a product of two series without constant term
depend only on their parts of degree below `2`. -/
theorem coeff_mul_eq_of_truncTotal_two {τ K : Type*} [Finite τ] [CommRing K]
    {G G' L L' : MvPowerSeries τ K}
    (h : truncTotal 2 G = truncTotal 2 L) (h' : truncTotal 2 G' = truncTotal 2 L')
    (hG' : constantCoeff G' = 0) (hL : constantCoeff L = 0) {E : τ →₀ ℕ} (hE : E.degree = 2) :
    coeff E (G * G') = coeff E (L * L') := by
  have h2 {P Q : MvPowerSeries τ K} (hPQ : truncTotal 2 P = truncTotal 2 Q) :
      2 ≤ (P - Q).order :=
    le_order fun d hd ↦ by
      rw [map_sub, coeff_eq_of_truncTotal_two hPQ (by exact_mod_cast hd), sub_self]
  have h3 : (E.degree : ℕ∞) < 2 + 1 := by rw [hE]; norm_num
  have e : G * G' = (G - L) * G' + (G' - L') * L + L * L' := by ring
  rw [e, map_add, map_add, coeff_of_lt_order (h3.trans_le ?_),
    coeff_of_lt_order (h3.trans_le ?_), zero_add, zero_add]
  · exact (add_le_add (h2 h') ((one_le_order_iff_constCoeff_eq_zero).2 hL)).trans le_order_mul
  · exact (add_le_add (h2 h) ((one_le_order_iff_constCoeff_eq_zero).2 hG')).trans le_order_mul

/-- A product of powers of `X (c, s)` has no monomial involving a variable `(c', j)`,
`c' ≠ c`. -/
theorem coeff_prod_X_pow_eq_zero {m : ℕ} {K : Type*} [CommRing K] (c : Fin 2)
    (S : Finset (Fin m)) (k : Fin m → ℕ) :
    ∀ e : Fin 2 × Fin m →₀ ℕ, (∃ t, t.1 ≠ c ∧ e t ≠ 0) →
      coeff e (∏ s ∈ S, (X (c, s) : MvPowerSeries (Fin 2 × Fin m) K) ^ k s) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rintro e ⟨t, -, ht⟩
    rw [Finset.prod_empty, coeff_one, if_neg]
    rintro rfl
    exact ht rfl
  | insert s S hs ih =>
    rintro e ⟨t, htc, ht⟩
    rw [Finset.prod_insert hs, X_pow_eq, coeff_monomial_mul]
    split_ifs
    · rw [ih _ ⟨t, htc, ?_⟩, mul_zero]
      rw [Finsupp.tsub_apply, Finsupp.single_apply,
        if_neg (fun h ↦ htc (congrArg Prod.fst h).symm), Nat.sub_zero]
      exact ht
    · rfl

/-- `f(X)` (resp. `f(Y)`) has no monomial involving a `Y`-variable (resp. `X`). -/
theorem coeff_subst_X_eq_zero {m : ℕ} {K : Type*} [CommRing K] (f : MvPowerSeries (Fin m) K)
    (c : Fin 2) (e : Fin 2 × Fin m →₀ ℕ) (he : ∃ t, t.1 ≠ c ∧ e t ≠ 0) :
    coeff e (f.subst fun j ↦ (X (c, j) : MvPowerSeries (Fin 2 × Fin m) K)) = 0 := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _)]
  refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
  rw [Finsupp.prod, coeff_prod_X_pow_eq_zero c _ _ e he, smul_zero]

/-- The components of a law, mapped along `φ`, are `X_j + Y_j` below degree `2`. -/
theorem truncTotal_two_map {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] (φ : A →+* K)
    (F : MvFormalGroup A m) (j : Fin m) :
    truncTotal 2 ((F.toFun j).map φ) =
      truncTotal 2 (X (0, j) + X (1, j) : MvPowerSeries (Fin 2 × Fin m) K) := by
  ext d
  rw [coeff_truncTotal_eq_ite, coeff_truncTotal_eq_ite]
  split_ifs with hd
  · have := congrArg (MvPolynomial.coeff d) (F.truncTotal_two j)
    rw [coeff_truncTotal_eq_ite, coeff_truncTotal_eq_ite, if_pos hd, if_pos hd] at this
    simp only [coeff_map, this, map_add, coeff_X]
    split_ifs <;> simp only [map_one, map_zero]
  · rfl

/-- The components of a law, mapped along `φ`, have no constant term. -/
theorem constantCoeff_map_toFun {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] (φ : A →+* K)
    (F : MvFormalGroup A m) (j : Fin m) : constantCoeff ((F.toFun j).map φ) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,
    coeff_eq_of_truncTotal_two (truncTotal_two_map φ F j) (by simp only [map_zero, Order.lt_two_iff,
        zero_le])]
  simp only [Fin.isValue, coeff_zero_eq_constantCoeff, map_add, constantCoeff_X, add_zero]

/-- If `f(F(X, Y)) = f(X) + f(Y)`, then `f(F(X, Y))` has no term `X_a Y_b`. -/
theorem coeff_subst_toFun_eq_zero {m : ℕ} {A K : Type*} [CommRing A] [CommRing K] (φ : A →+* K)
    (F : MvFormalGroup A m) (f : MvPowerSeries (Fin m) K)
    (hf : f.subst (fun j ↦ (F.toFun j).map φ) =
      f.subst (fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × Fin m) K)) +
        f.subst (fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × Fin m) K)))
    (a b : Fin m) :
    coeff (Finsupp.single (0, a) 1 + Finsupp.single (1, b) 1)
      (f.subst (fun j ↦ (F.toFun j).map φ)) = 0 := by
  rw [hf, map_add, coeff_subst_X_eq_zero f 0 _ ⟨(1, b), by simp only [Fin.isValue, ne_eq,
      one_ne_zero, not_false_eq_true], by simp only [Fin.isValue, Finsupp.coe_add, Pi.add_apply,
      ne_eq, Prod.mk.injEq, one_ne_zero, false_and, not_false_eq_true, Finsupp.single_eq_of_ne,
      Finsupp.single_eq_same, zero_add]⟩,
    coeff_subst_X_eq_zero f 1 _ ⟨(0, a), by simp only [Fin.isValue, ne_eq, zero_ne_one,
        not_false_eq_true], by simp only [Fin.isValue, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_eq_same, ne_eq, Prod.mk.injEq, zero_ne_one, false_and, not_false_eq_true,
        Finsupp.single_eq_of_ne, add_zero, one_ne_zero]⟩, add_zero]

/-- The coefficient of `X_p X_q` is read off the exponent. -/
theorem coeff_X_mul_X {τ K : Type*} [DecidableEq τ] [CommRing K] (e : τ →₀ ℕ) (p q : τ) :
    coeff e (X p * X q : MvPowerSeries τ K) =
      if e = Finsupp.single p 1 + Finsupp.single q 1 then 1 else 0 := by
  rw [X_def, X_def, monomial_mul_monomial, coeff_monomial, mul_one]

/-- `h_U` has coefficient `a_n` at `X^n`. -/
theorem coeff_hazewinkelLog {m : ℕ} (χ : HazewinkelChoice) (i : Fin m) (n : Fin m →₀ ℕ) :
    coeff n (hazewinkelLog m χ i) = hazewinkelLogCoeff m χ n i :=
  rfl

/-- `U(i, n)` over `ℚ` is the image of `U(i, n)` over `ℤ`. -/
theorem map_hazewinkelU {m : ℕ} (i : Fin m) (n : Fin m →₀ ℕ) :
    MvPolynomial.map (Int.castRingHom ℚ) (hazewinkelU ℤ m i n) = hazewinkelU ℚ m i n := by
  unfold hazewinkelU
  split_ifs <;> simp only [MvPolynomial.map_X, map_one, map_zero]

/-- A multi-index in dimension 2 is `single 0 a + single 1 b`. -/
theorem eq_single_add_single (d : Fin 2 →₀ ℕ) :
    d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) :=
  Finsupp.ext fun j ↦ by fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Finsupp.coe_add,
      Pi.add_apply, Finsupp.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true,
      Finsupp.single_eq_of_ne, add_zero, Fin.mk_one, one_ne_zero, zero_add]

/-- `(single 0 a + single 1 b).prod (G ^ ·) = G₀^a G₁^b`. -/
theorem prod_single_add_single {K : Type*} [CommMonoid K] (G : Fin 2 → K) (a b : ℕ) :
    (Finsupp.single 0 a + Finsupp.single 1 b : Fin 2 →₀ ℕ).prod (fun s k ↦ G s ^ k) =
      G 0 ^ a * G 1 ^ b := by
  rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    Finsupp.prod_single_index (by rw [pow_zero]), Finsupp.prod_single_index (by rw [pow_zero])]

/-- Theorem (11.1.5): `H_U` is a law over `ℤ[U]` whose image over `ℚ[U]` satisfies
`h_U(H_U(X, Y)) = h_U(X) + h_U(Y)`. -/
theorem hazewinkelUniversal_spec (m : ℕ) (χ : HazewinkelChoice) :
    ∀ i, (hazewinkelLog m χ i).subst (fun j ↦
          ((hazewinkelUniversal m χ).toFun j).map (MvPolynomial.map (Int.castRingHom ℚ))) =
        (hazewinkelLog m χ i).subst (fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × Fin m) _)) +
          (hazewinkelLog m χ i).subst (fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × Fin m) _)) :=
  ComplementaryLemmas.FunctionalEquation.hazewinkelUniversal_spec m χ

/-- A law is determined by its logarithm, over a ring that embeds into that of the
logarithm. -/
theorem eq_of_subst_map_eq {A K : Type*} [CommRing A] [CommRing K] {φ : A →+* K}
    (hφ : Function.Injective φ) {m : ℕ} {f : Fin m → MvPowerSeries (Fin m) K}
    (hf : ∀ j, ModEqDegree 2 (f j) (X j)) {F G : MvFormalGroup A m}
    (h : ∀ i, (f i).subst (fun j ↦ (F.toFun j).map φ) = (f i).subst fun j ↦ (G.toFun j).map φ) :
    F = G :=
  MvFormalGroup.ext <| funext fun j ↦ MvPowerSeries.ext fun e ↦ hφ <| by
    have h' := congrFun (ComplementaryLemmas.FunctionalEquation.eq_of_subst_eq hf
      (constantCoeff_map_toFun φ F) (constantCoeff_map_toFun φ G) h) j
    rw [← coeff_map, h', coeff_map]

/-- Nothing is chosen: `H_U` is the only law over `ℤ[U]` with the logarithm `h_U`. -/
theorem eq_hazewinkelUniversal (m : ℕ) (χ : HazewinkelChoice)
    {F : MvFormalGroup (MvPolynomial (HazewinkelIndex m) ℤ) m}
    (h : ∀ i, (hazewinkelLog m χ i).subst
          (fun j ↦ (F.toFun j).map (MvPolynomial.map (Int.castRingHom ℚ))) =
        (hazewinkelLog m χ i).subst (fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × Fin m) _)) +
          (hazewinkelLog m χ i).subst (fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × Fin m) _))) :
    F = hazewinkelUniversal m χ :=
  eq_of_subst_map_eq (MvPolynomial.map_injective _ Int.cast_injective)
    (ComplementaryLemmas.FunctionalEquation.modEqDegree_hazewinkelLog χ) fun i ↦
      (h i).trans (hazewinkelUniversal_spec m χ i).symm

/-- `H_U` is commutative. -/
theorem isComm_hazewinkelUniversal (m : ℕ) (χ : HazewinkelChoice) :
    (hazewinkelUniversal m χ).IsComm := by
  obtain ⟨F, hF, h⟩ := ComplementaryLemmas.FunctionalEquation.exists_hazewinkelUniversal m χ
  exact eq_hazewinkelUniversal m χ h ▸ hF

/-- Helper (11.1.3) in dimension 1: `a_{2e} = (n(2)/2) U(1, 2e)`, the only decomposition being
`([2], e)`. -/
theorem hazewinkelLogCoeff_two (χ : HazewinkelChoice) :
    hazewinkelLogCoeff 1 χ (Finsupp.single 0 2) 0 =
      ((χ.n [2] : ℚ) / 2) • hazewinkelU ℚ 1 0 (Finsupp.single 0 2) := by
  have h2 : IsPrimePow 2 := Nat.prime_two.isPrimePow
  have hS : {x : List ℕ × (Fin 1 →₀ ℕ) | (∀ q ∈ x.1, IsPrimePow q) ∧
      x.2 ∈ Finsupp.nonPrimePowerIndices (Fin 1) ∧ x.1.prod • x.2 = Finsupp.single 0 2} =
      {([2], Finsupp.single 0 1)} := by
    ext ⟨l, d⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hl, hd, he⟩
      obtain ⟨k, hk⟩ : ∃ k, d 0 = k := ⟨_, rfl⟩
      have hd' : d = Finsupp.single 0 k :=
        Finsupp.unique_ext (by simp only [Fin.default_eq_zero, Fin.isValue, hk,
            Finsupp.single_eq_same])
      subst hd'
      rw [Finsupp.smul_single, smul_eq_mul] at he
      have hlk : l.prod * k = 2 := by simpa only [Fin.isValue,
          Finsupp.single_eq_same] using congrArg (· 0) he
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by simp only [h0, mul_zero,
          OfNat.zero_ne_ofNat] at hlk
      have hk2 : k ≤ 2 := Nat.le_of_dvd (by norm_num) (Dvd.intro_left _ hlk)
      interval_cases k
      · have hp : l.prod = 2 := by simpa only [mul_one] using hlk
        match l, hl, hp with
        | [], _, hp => simp only [List.prod_nil, OfNat.one_ne_ofNat] at hp
        | [a], _, hp => simp only [List.prod_cons, List.prod_nil, mul_one] at hp; simp only [hp,
            Fin.isValue, and_self]
        | a :: b :: r, hl, hp =>
          exfalso
          have ha := (hl a (by simp only [List.mem_cons, true_or])).two_le
          have hb := (hl b (by simp only [List.mem_cons, true_or, or_true])).two_le
          have hr : 1 ≤ r.prod := by
            rcases Nat.eq_zero_or_pos r.prod with h | h
            · simp only [List.prod_cons, h, mul_zero, OfNat.zero_ne_ofNat] at hp
            · exact h
          simp only [List.prod_cons] at hp
          have := Nat.mul_le_mul ha (Nat.mul_le_mul hb hr)
          linarith
      · exact absurd rfl (hd.2 0 2 h2)
    · rintro ⟨rfl, rfl⟩
      exact ⟨by simpa only [List.mem_cons, List.not_mem_nil, or_false,
          forall_eq] using h2, single_one_mem_nonPrimePowerIndices 0,
        by simp only [List.prod_cons, List.prod_nil, mul_one, Fin.isValue, Finsupp.smul_single,
            smul_eq_mul]⟩
  have hm2 : Nat.minFac 2 = 2 := Nat.prime_two.minFac_eq
  have he1 : hazewinkelU ℚ 1 0 (Finsupp.single 0 1) = 1 := by
    simp only [hazewinkelU, Fin.isValue, Finsupp.degree_single, Nat.not_ofNat_le_one, ↓reduceDIte,
        ↓reduceIte]
  rw [hazewinkelLogCoeff, hS, finsum_mem_singleton]
  simp only [Pi.smul_apply, HazewinkelChoice.seqCoeff, hazewinkelMonomial, hazewinkelUMatrix,
    hazewinkelUVec, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one, hm2,
    Finsupp.smul_single, smul_eq_mul, mul_one, he1, map_one]
  simp only [Nat.cast_ofNat, Fin.isValue]

/-- In dimension 1 the coefficient of `X²` in `h_U` is `U(1, 2e)/2` for every admissible choice. -/
theorem hazewinkelLogCoeff_two_eq_half (χ : HazewinkelChoice) :
    hazewinkelLogCoeff 1 χ (Finsupp.single 0 2) 0 =
      (1 / 2 : ℚ) • hazewinkelU ℚ 1 0 (Finsupp.single 0 2) := by
  rw [hazewinkelLogCoeff_two, χ.n_singleton 2 Nat.prime_two.isPrimePow, Int.cast_one]

/-- Helper (11.1.3) in dimension 2: `a_{e(1)+e(2)} = U_{e(1)+e(2)}`, the only decomposition being
`((), e(1) + e(2))`. -/
theorem hazewinkelLogCoeff_single_add_single (χ : HazewinkelChoice) (i : Fin 2) :
    hazewinkelLogCoeff 2 χ (Finsupp.single 0 1 + Finsupp.single 1 1) i =
      hazewinkelU ℚ 2 i (Finsupp.single 0 1 + Finsupp.single 1 1) := by
  have hS : {x : List ℕ × (Fin 2 →₀ ℕ) | (∀ q ∈ x.1, IsPrimePow q) ∧
      x.2 ∈ Finsupp.nonPrimePowerIndices (Fin 2) ∧
        x.1.prod • x.2 = Finsupp.single 0 1 + Finsupp.single 1 1} =
      {([], Finsupp.single 0 1 + Finsupp.single 1 1)} := by
    ext ⟨l, d⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hl, -, he⟩
      cases l with
      | nil => simpa only [Fin.isValue, true_and, List.prod_nil, one_smul] using he
      | cons q l =>
        have h1 := congrArg (· 0) he
        simp only [Finsupp.smul_apply, smul_eq_mul, List.prod_cons, Finsupp.add_apply] at h1
        simp only [Fin.isValue, Finsupp.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true,
            Finsupp.single_eq_of_ne, add_zero, mul_eq_one] at h1
        have := (hl q (by simp only [List.mem_cons, true_or])).two_le
        omega
    · rintro ⟨rfl, rfl⟩
      refine ⟨by simp only [List.not_mem_nil, IsEmpty.forall_iff,
          implies_true], ⟨fun h ↦ by simpa only [Fin.isValue, Finsupp.coe_add, Pi.add_apply,
          Finsupp.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true, Finsupp.single_eq_of_ne,
          add_zero, Finsupp.coe_zero, Pi.zero_apply,
          one_ne_zero] using congrArg (· 0) h, fun j k _ h ↦ ?_⟩, by simp only [List.prod_nil,
          Fin.isValue, smul_add, one_smul]⟩
      have h0 := congrArg (· 0) h
      have h1 := congrArg (· 1) h
      fin_cases j <;> simp only [Fin.isValue, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          ne_eq, zero_ne_one, not_false_eq_true, Finsupp.single_eq_of_ne, add_zero, Fin.zero_eta,
          one_ne_zero, zero_add, Fin.mk_one] at h0 h1
  rw [hazewinkelLogCoeff, hS, finsum_mem_singleton]
  simp only [HazewinkelChoice.seqCoeff, hazewinkelMonomial, Fin.isValue, Pi.smul_apply,
      hazewinkelUVec, one_smul]

/-- Dimension 1: the `XY` coefficient of `H_U` is `-n(2) U(1, 2e)`, since
`h_U ≡ X + (n(2)/2) U(1, 2e) X²` in degree 2. -/
theorem coeff_XY_hazewinkelUniversal_one (χ : HazewinkelChoice) :
    coeff (Finsupp.single (0, 0) 1 + Finsupp.single (1, 0) 1) ((hazewinkelUniversal 1 χ).toFun 0) =
      -(MvPolynomial.C (χ.n [2]) * hazewinkelU ℤ 1 0 (Finsupp.single 0 2)) := by
  set F := hazewinkelUniversal 1 χ
  set φ : MvPolynomial (HazewinkelIndex 1) ℤ →+* MvPolynomial (HazewinkelIndex 1) ℚ :=
    MvPolynomial.map (Int.castRingHom ℚ)
  set E : Fin 2 × Fin 1 →₀ ℕ := Finsupp.single (0, 0) 1 + Finsupp.single (1, 0) 1
  have hG := constantCoeff_map_toFun φ F
  have hE : E.degree = 2 := by simp only [Fin.isValue, map_add, Finsupp.degree_single,
      Nat.reduceAdd, E]
  have hL : constantCoeff (X (0, 0) + X (1, 0) : MvPowerSeries (Fin 2 × Fin 1)
      (MvPolynomial (HazewinkelIndex 1) ℚ)) = 0 := by simp only [Fin.isValue, map_add,
          constantCoeff_X, add_zero]
  have hsq : coeff E (((F.toFun 0).map φ) ^ 2) = 2 := by
    rw [pow_two, coeff_mul_eq_of_truncTotal_two (truncTotal_two_map φ F 0)
      (truncTotal_two_map φ F 0) (hG 0) hL hE]
    simp only [add_mul, mul_add, map_add, coeff_X_mul_X]
    simp only [Fin.isValue, add_right_inj, Finsupp.ext_iff, Finsupp.single_apply, Prod.forall,
        Prod.mk.injEq, Fin.forall_fin_one, and_true, Fin.forall_fin_two, one_ne_zero, ↓reduceIte,
        zero_ne_one, and_self, Finsupp.coe_add, Pi.add_apply, add_zero, zero_add, add_left_inj, E]
    norm_num
  have hs := coeff_subst_toFun_eq_zero φ F _ (hazewinkelUniversal_spec 1 χ 0) 0 0
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hG),
    finsum_eq_sum_of_support_subset (s := {Finsupp.single 0 1, Finsupp.single 0 2}),
    Finset.sum_pair (by simp only [Fin.isValue, ne_eq, Finsupp.unique_single_eq_iff,
        OfNat.one_ne_ofNat, not_false_eq_true])] at hs
  · rw [Finsupp.prod_single_index (by rw [pow_zero]), Finsupp.prod_single_index (by rw [pow_zero]),
      pow_one, hsq, coeff_hazewinkelLog, coeff_hazewinkelLog, hazewinkelLogCoeff_single_one,
      hazewinkelLogCoeff_two, coeff_map] at hs
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [map_neg, map_mul, MvPolynomial.map_C, map_hazewinkelU]
    have hc : (MvPolynomial.C ((χ.n [2] : ℚ) / 2) : MvPolynomial (HazewinkelIndex 1) ℚ) * 2 =
        MvPolynomial.C (Int.castRingHom ℚ (χ.n [2])) := by
      rw [← map_ofNat MvPolynomial.C 2, ← map_mul]
      congr 1
      simp only [isUnit_iff_ne_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          IsUnit.div_mul_cancel, eq_intCast]
    simp only [Pi.single_eq_same, smul_eq_mul, MvPolynomial.smul_eq_C_mul] at hs
    linear_combination hs - hazewinkelU ℚ 1 0 (Finsupp.single 0 2) * hc
  · intro d hd
    by_contra hne
    apply hd
    beta_reduce
    obtain ⟨k, hk⟩ : ∃ k, d 0 = k := ⟨_, rfl⟩
    have hd' : d = Finsupp.single 0 k := Finsupp.unique_ext (by simp only [Fin.default_eq_zero,
        Fin.isValue, hk, Finsupp.single_eq_same])
    subst hd'
    rcases Nat.lt_or_ge k 3 with hk3 | hk3
    · interval_cases k
      · rw [Finsupp.single_zero, Finsupp.prod_zero_index, coeff_one, if_neg, smul_zero]
        simp only [Fin.isValue, add_eq_zero, Finsupp.ext_iff, Finsupp.coe_zero, Pi.zero_apply,
            Prod.forall, Fin.forall_fin_one, Fin.forall_fin_two, Finsupp.single_eq_same,
            one_ne_zero, ne_eq, Prod.mk.injEq, and_true, not_false_eq_true, Finsupp.single_eq_of_ne,
            zero_ne_one, and_false, and_self]
      · simp only [Fin.isValue, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, Finsupp.unique_single_eq_iff, OfNat.one_ne_ofNat, or_false,
          not_true_eq_false] at hne
      · simp only [Fin.isValue, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Finsupp.unique_single_eq_iff, OfNat.ofNat_ne_one, Set.mem_singleton_iff, or_true,
          not_true_eq_false] at hne
    · rw [coeff_prod_pow_eq_zero _ hG (hE.trans_lt (by rw [Finsupp.degree_single]; omega)),
        smul_zero]

/-- Universality (11.1.5) in dimension 1 and degree 2: values of the indeterminates can be chosen so
that the `XY` coefficient of `H_U` becomes any element of any ring, as for `X + Y + XY` over `ℤ`. -/
theorem exists_map_coeff_XY_hazewinkelUniversal_one (χ : HazewinkelChoice) {A : Type*} [CommRing A]
    (a : A) : ∃ φ : MvPolynomial (HazewinkelIndex 1) ℤ →+* A,
      φ (coeff (Finsupp.single (0, 0) 1 + Finsupp.single (1, 0) 1)
        ((hazewinkelUniversal 1 χ).toFun 0)) = a := by
  refine ⟨MvPolynomial.eval₂Hom (Int.castRingHom A) fun _ ↦ -a, ?_⟩
  rw [coeff_XY_hazewinkelUniversal_one, χ.n_singleton 2 Nat.prime_two.isPrimePow, hazewinkelU,
    dif_pos (by rw [Finsupp.degree_single]), map_neg, map_mul, map_one, map_one, one_mul]
  simp

/-- Dimension 2: the `X₁Y₂` coefficient of the `i`-th component of `H_U` is `-U(i, e(1) + e(2))`,
since `a_{e(1)+e(2)} = U_{e(1)+e(2)}`. -/
theorem coeff_XY_hazewinkelUniversal_two (χ : HazewinkelChoice) (i : Fin 2) :
    coeff (Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1) ((hazewinkelUniversal 2 χ).toFun i) =
      -hazewinkelU ℤ 2 i (Finsupp.single 0 1 + Finsupp.single 1 1) := by
  set F := hazewinkelUniversal 2 χ
  set φ : MvPolynomial (HazewinkelIndex 2) ℤ →+* MvPolynomial (HazewinkelIndex 2) ℚ :=
    MvPolynomial.map (Int.castRingHom ℚ)
  set E : Fin 2 × Fin 2 →₀ ℕ := Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1
  have hG := constantCoeff_map_toFun φ F
  have hE : E.degree = 2 := by simp only [Fin.isValue, map_add, Finsupp.degree_single,
      Nat.reduceAdd, E]
  have hL (j : Fin 2) : constantCoeff (X (0, j) + X (1, j) : MvPowerSeries (Fin 2 × Fin 2)
      (MvPolynomial (HazewinkelIndex 2) ℚ)) = 0 := by simp only [Fin.isValue, map_add,
          constantCoeff_X, add_zero]
  have hmul (j k : Fin 2) : coeff E (((F.toFun j).map φ) * ((F.toFun k).map φ)) =
      if j = 0 ∧ k = 1 ∨ j = 1 ∧ k = 0 then 1 else 0 := by
    rw [coeff_mul_eq_of_truncTotal_two (truncTotal_two_map φ F j)
      (truncTotal_two_map φ F k) (hG k) (hL j) hE]
    simp only [add_mul, mul_add, map_add, coeff_X_mul_X]
    fin_cases j <;> fin_cases k <;>
      simp only [Fin.isValue, Fin.zero_eta, add_right_inj, Finsupp.ext_iff, Finsupp.single_apply,
          Prod.forall, Prod.mk.injEq, Fin.forall_fin_two, one_ne_zero, and_false, ↓reduceIte,
          and_true, right_eq_ite_iff, zero_ne_one, imp_false, ite_eq_right_iff, not_true_eq_false,
          not_false_eq_true, and_self, Finsupp.coe_add, Pi.add_apply, add_zero, Nat.right_eq_add,
          zero_add, forall_eq', Nat.reduceAdd, OfNat.zero_ne_ofNat, or_self, E, Fin.mk_one,
          true_and, add_left_inj, or_false, implies_true, or_true, Nat.left_eq_add]
  have hs := coeff_subst_toFun_eq_zero φ F _ (hazewinkelUniversal_spec 2 χ i) 0 1
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hG),
    finsum_eq_sum_of_support_subset
      (s := {Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 0 1 + Finsupp.single 1 1}),
    Finset.sum_insert (by simp only [Fin.isValue, Finset.mem_insert, Finsupp.ext_iff,
        Fin.forall_fin_two, Finsupp.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true,
        Finsupp.single_eq_of_ne, one_ne_zero, and_self, Finset.mem_singleton, left_eq_add,
        Finsupp.coe_zero, Pi.zero_apply, and_false, or_self]),
    Finset.sum_pair (by simp only [Fin.isValue, ne_eq, right_eq_add, Finsupp.ext_iff,
        Finsupp.coe_zero, Pi.zero_apply, Fin.forall_fin_two, Finsupp.single_eq_same, one_ne_zero,
        not_false_eq_true, Finsupp.single_eq_of_ne, and_true])] at hs
  · rw [Finsupp.prod_single_index (by rw [pow_zero]), Finsupp.prod_single_index (by rw [pow_zero]),
      prod_single_add_single, pow_one, pow_one, hmul, coeff_hazewinkelLog,
      coeff_hazewinkelLog, coeff_hazewinkelLog, hazewinkelLogCoeff_single_one,
      hazewinkelLogCoeff_single_one, hazewinkelLogCoeff_single_add_single, coeff_map,
      coeff_map] at hs
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [map_neg, map_hazewinkelU]
    fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Pi.single_eq_same, smul_eq_mul, one_mul,
        ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne, zero_mul, and_self, one_ne_zero,
        or_false, ↓reduceIte, mul_one, zero_add, Fin.mk_one] at hs ⊢ <;> linear_combination hs
  · intro d hd
    by_contra hne
    apply hd
    beta_reduce
    rw [eq_single_add_single d] at hne ⊢
    generalize d 0 = a, d 1 = b at hne ⊢
    have hdeg : (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b).degree = a + b := by
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
    rcases Nat.lt_or_ge (a + b) 3 with h3 | h3
    · rw [prod_single_add_single]
      have : a ≤ 2 := by omega
      have : b ≤ 2 := by omega
      interval_cases a <;> interval_cases b <;>
        first
        | omega
        | (simp only [Fin.isValue, Finset.coe_insert, Finset.coe_singleton, Finsupp.single_zero,
            zero_add, Set.mem_insert_iff, Set.mem_singleton_iff, right_eq_add,
            Finsupp.single_eq_zero, one_ne_zero, or_false, or_true, not_true_eq_false, add_zero,
            left_eq_add, true_or, add_eq_left, add_eq_right] at hne; done)
        | skip
      · rw [pow_zero, pow_zero, mul_one, coeff_one, if_neg, smul_zero]
        simp only [Fin.isValue, add_eq_zero, Finsupp.ext_iff, Finsupp.coe_zero, Pi.zero_apply,
            Prod.forall, Fin.forall_fin_two, ne_eq, Prod.mk.injEq, one_ne_zero, and_false,
            not_false_eq_true, Finsupp.single_eq_of_ne, and_true, Finsupp.single_eq_same,
            zero_ne_one, true_and, and_self]
      · rw [pow_zero, one_mul, pow_two, hmul]
        simp only [Fin.isValue, Finsupp.single_zero, zero_add, one_ne_zero, and_true, and_false,
            or_self, ↓reduceIte, smul_eq_mul, mul_zero]
      · rw [pow_zero, mul_one, pow_two, hmul]
        simp only [Fin.isValue, Finsupp.single_zero, add_zero, zero_ne_one, and_false, and_true,
            or_self, ↓reduceIte, smul_eq_mul, mul_zero]
    · rw [coeff_prod_pow_eq_zero _ hG (hE.trans_lt (by rw [hdeg]; omega)), smul_zero]

end MvFormalGroup.Sanity
