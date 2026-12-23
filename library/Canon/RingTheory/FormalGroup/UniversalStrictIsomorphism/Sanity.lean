import Canon.Lemmas.ComplementaryLemmas.FormalGroup.ConjugateLaw
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.HazewinkelPair
import Canon.RingTheory.FormalGroup.UniversalStrictIsomorphism
import Canon.RingTheory.FormalGroup.FormalAModule.Universal
import Canon.RingTheory.FormalGroup.Universal.Sanity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section

namespace MvFormalGroup.StrictIsoSanity

open MvFormalGroup MvPowerSeries

/-- `p^r e(j) = p^{r'} e(j')` forces `j = j'` and `r = r'` (`p` prime). -/
theorem pow_smul_single_inj {m p : ℕ} (hp : p.Prime) {j j' : Fin m} {r r' : ℕ+}
    (h : p ^ (r : ℕ) • Finsupp.single j 1 = p ^ (r' : ℕ) • Finsupp.single j' 1) :
    j = j' ∧ r = r' := by
  rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    Finsupp.single_eq_single_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, -⟩
  · exact ⟨h1, PNat.coe_injective (Nat.pow_right_injective hp.two_le h2)⟩
  · exact absurd h1 (pow_ne_zero _ hp.ne_zero)

/-- `|p^r e(j)| = p^r ≥ 2`. -/
theorem two_le_degree_pow_smul {m p : ℕ} (hp : p.Prime) (j : Fin m) (r : ℕ+) :
    2 ≤ (p ^ (r : ℕ) • Finsupp.single j 1 : Fin m →₀ ℕ).degree := by
  rw [Finsupp.smul_single, Finsupp.degree_single, smul_eq_mul, mul_one]
  exact hp.two_le.trans (le_self_pow hp.one_lt.le r.ne_zero)

/-- The generator formula `ρ(U(i, p^r e(j))) = V_r(i, j)`. -/
theorem hazewinkelRhoGen_pow {m p : ℕ} (hp : p.Prime) (i j : Fin m) (r : ℕ+)
    (hd : 2 ≤ (p ^ (r : ℕ) • Finsupp.single j 1 : Fin m →₀ ℕ).degree) :
    hazewinkelRhoGen ℤ m p (i, ⟨p ^ (r : ℕ) • Finsupp.single j 1, hd⟩) =
      MvPolynomial.X (i, j, r) := by
  have hex : ∃ y : Fin m × ℕ+,
      p ^ (r : ℕ) • Finsupp.single j 1 = p ^ (y.2 : ℕ) • Finsupp.single y.1 1 := ⟨(j, r), rfl⟩
  simp only [hazewinkelRhoGen]
  rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := pow_smul_single_inj hp hex.choose_spec
  rw [← h1, ← h2]

/-- Characterisation (16.4.2): `ρ(U(i, p^r e(j))) = V_r(i, j)`, with row `i`, column `j`. -/
theorem hazewinkelRho_U_pow {m p : ℕ} (hp : p.Prime) (i j : Fin m) (r : ℕ+) :
    hazewinkelRho ℤ m p (hazewinkelU ℤ m i (p ^ (r : ℕ) • Finsupp.single j 1)) =
      MvPolynomial.X (i, j, r) := by
  rw [hazewinkelU, dif_pos (two_le_degree_pow_smul hp j r), hazewinkelRho, MvPolynomial.aeval_X,
    hazewinkelRhoGen_pow hp]

/-- `|3e| ≥ 2` in dimension 1. -/
theorem two_le_degree_single_three : 2 ≤ (Finsupp.single (0 : Fin 1) 3).degree := by
  rw [Finsupp.degree_single]; norm_num

/-- For `p = 2`, the generator `U(1, 3e)` is sent to `0`. -/
theorem hazewinkelRhoGen_three :
    hazewinkelRhoGen ℤ 1 2 (0, ⟨Finsupp.single 0 3, two_le_degree_single_three⟩) = 0 := by
  simp only [hazewinkelRhoGen]
  rw [dif_neg]
  rintro ⟨⟨j, r⟩, h⟩
  fin_cases j
  have h0 : (3 : ℕ) = 2 ^ (r : ℕ) := by simpa using DFunLike.congr_fun h 0
  obtain ⟨k, hk⟩ := (Nat.even_pow.2 ⟨even_two, r.ne_zero⟩ : Even (2 ^ (r : ℕ)))
  omega

/-- Non-instance (16.4.2): for `p = 2`, `ρ(U(1, 3e)) = 0`: `3e` is a prime power multiple of `e`,
but `3` is not a power of `p`. -/
theorem hazewinkelRho_U_three :
    hazewinkelRho ℤ 1 2 (hazewinkelU ℤ 1 0 (Finsupp.single 0 3)) = 0 := by
  rw [hazewinkelU, dif_pos two_le_degree_single_three, hazewinkelRho, MvPolynomial.aeval_X,
    hazewinkelRhoGen_three]

/-- Non-instance (16.4.2): for `p = 2`, `m = 2`, `ρ(U(1, 2e(1) + 2e(2))) = 0`: every entry is a
power of `p`, but the multi-index is not of the form `p^r e(j)`. -/
theorem hazewinkelRho_U_mixed :
    hazewinkelRho ℤ 2 2 (hazewinkelU ℤ 2 0 (Finsupp.single 0 2 + Finsupp.single 1 2)) = 0 := by
  have hd : 2 ≤ (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 2).degree := by
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]; norm_num
  rw [hazewinkelU, dif_pos hd, hazewinkelRho, MvPolynomial.aeval_X]
  simp only [hazewinkelRhoGen]
  rw [dif_neg]
  rintro ⟨⟨j, r⟩, h⟩
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  fin_cases j <;> simp at h0 h1

/-- For `p = 1` no `n` with `|n| ≥ 2` is `p^r e(j)`, so every generator goes to `0`. -/
theorem hazewinkelRhoGen_one {R : Type*} [CommSemiring R] {m : ℕ} (u : HazewinkelIndex m) :
    hazewinkelRhoGen R m 1 u = 0 := by
  simp only [hazewinkelRhoGen]
  rw [dif_neg]
  rintro ⟨y, hy⟩
  have h2 := u.2.2
  rw [hy, one_pow, one_smul, Finsupp.degree_single] at h2
  omega

/-- Degenerate (16.4.2): for `p = 1` (outside the source), `ρ` kills every `U(i, n)`. -/
theorem hazewinkelRho_one_X {R : Type*} [CommSemiring R] {m : ℕ} (u : HazewinkelIndex m) :
    hazewinkelRho R m 1 (MvPolynomial.X u) = 0 := by
  rw [hazewinkelRho, MvPolynomial.aeval_X, hazewinkelRhoGen_one]

/-- Characterisation (19.2.4): `ρ ∘ ι = id` on `ℤ[V;T]`, i.e. `ρ(U(i, p^r e(j))) = V_r(i, j)` and
`ρ(S(i, p^r e(j))) = T_r(i, j)` (`U`s to `V`s, `S`s to `T`s). -/
theorem hazewinkelRhoUS_comp_iotaUS {m p : ℕ} (hp : p.Prime) :
    (hazewinkelRhoUS ℤ m p).comp (hazewinkelIotaUS ℤ m p) = AlgHom.id ℤ _ := by
  refine MvPolynomial.algHom_ext fun v ↦ ?_
  rcases v with ⟨i, j, r⟩ | ⟨i, j, r⟩ <;>
  · rw [AlgHom.comp_apply, hazewinkelIotaUS, MvPolynomial.aeval_X, AlgHom.id_apply]
    simp only [Sum.elim_inl, Sum.elim_inr, hazewinkelS]
    rw [hazewinkelU, dif_pos (two_le_degree_pow_smul hp j r), MvPolynomial.rename_X,
      hazewinkelRhoUS, MvPolynomial.aeval_X]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hazewinkelRhoGen_pow hp, MvPolynomial.rename_X]

/-- Non-instance (19.2.4): for `p = 2`, `ρ(S(1, 3e)) = 0`. -/
theorem hazewinkelRhoUS_S_three :
    hazewinkelRhoUS ℤ 1 2 (hazewinkelS ℤ 1 0 (Finsupp.single 0 3)) = 0 := by
  rw [hazewinkelS, hazewinkelU, dif_pos two_le_degree_single_three, MvPolynomial.rename_X,
    hazewinkelRhoUS, MvPolynomial.aeval_X]
  simp only [Sum.elim_inr]
  rw [hazewinkelRhoGen_three, map_zero]

/-- Degenerate (19.2.4): for `p = 1` (outside the source), `ρ` kills every `U(i, n)` and every
`S(i, n)`. -/
theorem hazewinkelRhoUS_one_X {R : Type*} [CommSemiring R] {m : ℕ}
    (u : HazewinkelIndex m ⊕ HazewinkelIndex m) :
    hazewinkelRhoUS R m 1 (MvPolynomial.X u) = 0 := by
  rw [hazewinkelRhoUS, MvPolynomial.aeval_X]
  rcases u with u | u <;> simp only [Sum.elim_inl, Sum.elim_inr, hazewinkelRhoGen_one, map_zero]

/-- For `p = 2`, `ρ(U(1, 3e)) = 0` in `ℤ[V;T]`. -/
theorem hazewinkelRhoUS_U_three :
    hazewinkelRhoUS ℤ 1 2 (MvPolynomial.rename Sum.inl
      (hazewinkelU ℤ 1 0 (Finsupp.single 0 3))) = 0 := by
  rw [hazewinkelU, dif_pos two_le_degree_single_three, MvPolynomial.rename_X,
    hazewinkelRhoUS, MvPolynomial.aeval_X]
  simp only [Sum.elim_inl]
  rw [hazewinkelRhoGen_three, map_zero]

/-- Non-instance (19.2.4): `ι ∘ ρ ≠ id` on `ℤ[U;S]` (`p = 2`, `m = 1`): `ι(ρ(U(1, 3e))) = 0`, so `ι`
is a section of `ρ`, not an inverse. -/
theorem hazewinkelIotaUS_comp_rhoUS_ne_id :
    (hazewinkelIotaUS ℤ 1 2).comp (hazewinkelRhoUS ℤ 1 2) ≠ AlgHom.id ℤ _ := by
  intro h
  have h3 := congrArg (· (MvPolynomial.rename Sum.inl (hazewinkelU ℤ 1 0 (Finsupp.single 0 3)))) h
  simp only [AlgHom.comp_apply, AlgHom.id_apply, hazewinkelRhoUS_U_three, map_zero] at h3
  rw [hazewinkelU, dif_pos two_le_degree_single_three, MvPolynomial.rename_X] at h3
  exact MvPolynomial.X_ne_zero _ h3.symm

/-- Characterisation (19.2.4): `ι(T_r(i, j))` is the fresh indeterminate `S(i, p^r e(j))` (in the
`S` half, not a `U`). -/
theorem hazewinkelIotaUS_T {m p : ℕ} (hp : p.Prime) (i j : Fin m) (r : ℕ+) :
    hazewinkelIotaUS ℤ m p (MvPolynomial.X (Sum.inr (i, j, r))) =
      MvPolynomial.X (Sum.inr (i, ⟨p ^ (r : ℕ) • Finsupp.single j 1,
        two_le_degree_pow_smul hp j r⟩)) := by
  rw [hazewinkelIotaUS, MvPolynomial.aeval_X]
  simp only [Sum.elim_inr]
  rw [hazewinkelS, hazewinkelU, dif_pos (two_le_degree_pow_smul hp j r), MvPolynomial.rename_X]

/-- Helper (remark in (11.1.2)): each `e(i)` lies in `D`. -/
theorem single_one_mem_nonPrimePowerIndices {K : Type*} (i : K) :
    Finsupp.single i 1 ∈ Finsupp.nonPrimePowerIndices K := by
  refine ⟨Finsupp.single_ne_zero.mpr one_ne_zero, fun j k hk h ↦ ?_⟩
  have h' := congrArg Finsupp.degree h
  rw [Finsupp.degree_single, Finsupp.degree_single] at h'
  subst h'
  exact not_isPrimePow_one hk

/-- `U(i, e(j)) = δᵢⱼ`. -/
theorem hazewinkelU_single_one {R : Type*} [CommSemiring R] {m : ℕ} (i j : Fin m) :
    hazewinkelU R m i (Finsupp.single j 1) =
      (Pi.single j 1 : Fin m → MvPolynomial (HazewinkelIndex m) R) i := by
  by_cases h : i = j
  · subst h
    simp only [hazewinkelU, Finsupp.degree_single, Nat.not_ofNat_le_one, ↓reduceDIte, ↓reduceIte,
      Pi.single_eq_same]
  · simp only [hazewinkelU, Finsupp.degree_single, Nat.not_ofNat_le_one, ↓reduceDIte,
      Finsupp.single_left_inj one_ne_zero, Ne.symm h, ↓reduceIte, ne_eq, h, not_false_eq_true,
      Pi.single_eq_of_ne]

/-- Helper (11.1.4): `a_{e(j)} = e(j)`. -/
theorem hazewinkelLogCoeff_single_one {m : ℕ} (χ : HazewinkelChoice) (j : Fin m) :
    hazewinkelLogCoeff m χ (Finsupp.single j 1) = Pi.single j 1 := by
  have hS : {x : List ℕ × (Fin m →₀ ℕ) | (∀ q ∈ x.1, IsPrimePow q) ∧
      x.2 ∈ Finsupp.nonPrimePowerIndices (Fin m) ∧ x.1.prod • x.2 = Finsupp.single j 1} =
      {([], Finsupp.single j 1)} := by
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
      exact ⟨by simp, single_one_mem_nonPrimePowerIndices j, by simp⟩
  rw [hazewinkelLogCoeff, hS, finsum_mem_singleton]
  funext i
  simp only [HazewinkelChoice.seqCoeff, hazewinkelMonomial, Pi.smul_apply, hazewinkelUVec,
    hazewinkelU_single_one, one_smul]

/-- Helper (11.1.3): `a_{2e(j)} = (n(2)/2) U_{2e(j)}`, the only decomposition being
`([2], e(j))`. -/
theorem hazewinkelLogCoeff_two_smul {m : ℕ} (χ : HazewinkelChoice) (i j : Fin m) :
    hazewinkelLogCoeff m χ (2 • Finsupp.single j 1) i =
      ((χ.n [2] : ℚ) / 2) • hazewinkelU ℚ m i (2 • Finsupp.single j 1) := by
  have hS : {x : List ℕ × (Fin m →₀ ℕ) | (∀ q ∈ x.1, IsPrimePow q) ∧
      x.2 ∈ Finsupp.nonPrimePowerIndices (Fin m) ∧ x.1.prod • x.2 = 2 • Finsupp.single j 1} =
      {([2], Finsupp.single j 1)} := by
    ext ⟨l, d⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hl, hd, he⟩
      have hdeg := congrArg Finsupp.degree he
      rw [map_nsmul, map_nsmul, Finsupp.degree_single, smul_eq_mul, smul_eq_mul] at hdeg
      have hd1 : 1 ≤ d.degree := by
        rcases Nat.eq_zero_or_pos d.degree with h0 | h0
        · exact absurd ((Finsupp.degree_eq_zero_iff d).1 h0) hd.1
        · exact h0
      match l, hl, hdeg, he with
      | [], _, _, he =>
        exfalso
        rw [List.prod_nil, one_smul, Finsupp.smul_single, smul_eq_mul, mul_one] at he
        exact hd.2 j 2 Nat.prime_two.isPrimePow he
      | [a], hl, hdeg, he =>
        have ha := (hl a (List.mem_singleton_self a)).two_le
        rw [List.prod_cons, List.prod_nil, mul_one] at hdeg he
        have hda : a = 2 := by nlinarith
        subst hda
        refine ⟨rfl, ?_⟩
        ext k
        have := DFunLike.congr_fun he k
        simp only [Finsupp.smul_apply, smul_eq_mul] at this
        omega
      | a :: b :: r, hl, hdeg, _ =>
        exfalso
        have ha := (hl a (by simp)).two_le
        have hb := (hl b (by simp)).two_le
        rw [List.prod_cons, List.prod_cons] at hdeg
        have hr : 1 ≤ r.prod := by
          rcases Nat.eq_zero_or_pos r.prod with h0 | h0
          · rw [h0] at hdeg; simp at hdeg
          · exact h0
        have h2 : 2 * 1 ≤ b * r.prod := Nat.mul_le_mul hb hr
        have h4 : 2 * (2 * 1) ≤ a * (b * r.prod) := Nat.mul_le_mul ha h2
        have h4' := Nat.mul_le_mul h4 hd1
        omega
    · rintro ⟨rfl, rfl⟩
      exact ⟨by simpa using Nat.prime_two.isPrimePow, single_one_mem_nonPrimePowerIndices j,
        by simp⟩
  have hcol : (fun k ↦ MvPolynomial.expand 2 (hazewinkelMonomial ℚ m [] (Finsupp.single j 1) k)) =
      Pi.single j 1 := by
    funext k
    simp only [hazewinkelMonomial, hazewinkelUVec, hazewinkelU_single_one]
    by_cases h : k = j
    · subst h; simp
    · simp [h]
  rw [hazewinkelLogCoeff, hS, finsum_mem_singleton]
  simp only [HazewinkelChoice.seqCoeff, Pi.smul_apply]
  rw [hazewinkelMonomial, hcol, Matrix.mulVec_single_one, Nat.prime_two.minFac_eq, mul_one]
  simp [hazewinkelUMatrix]

/-- `â` fixes `U(i, 2e(j))` (`2e(j) ∉ D`). -/
theorem hazewinkelHat_U_two {m : ℕ} (i j : Fin m) :
    hazewinkelHat ℚ m (hazewinkelU ℚ m i (2 • Finsupp.single j 1)) =
      hazewinkelU ℚ m i (2 • Finsupp.single j 1) := by
  have hd : 2 ≤ (2 • Finsupp.single j 1 : Fin m →₀ ℕ).degree := by
    rw [map_nsmul, Finsupp.degree_single]; simp
  rw [hazewinkelU, dif_pos hd, hazewinkelHat, MvPolynomial.aeval_X, if_neg]
  rintro ⟨-, h⟩
  exact h j 2 Nat.prime_two.isPrimePow (by
    show 2 • Finsupp.single j 1 = Finsupp.single j 2
    rw [Finsupp.smul_single, smul_eq_mul, mul_one])

/-- Test (19.1.7) with (11.1.4): `A_1(U)` is the identity matrix. -/
theorem hazewinkelA_one {m : ℕ} (χ : HazewinkelChoice) : hazewinkelA m χ 1 = 1 := by
  ext i j
  rw [hazewinkelA, Matrix.of_apply, one_smul, hazewinkelLogCoeff_single_one, Matrix.one_apply]
  by_cases h : i = j
  · subst h; rw [Pi.single_eq_same, map_one, if_pos rfl]
  · rw [Pi.single_eq_of_ne h, map_zero, if_neg h]

/-- Characterisation (19.1.7): `A_2(U) = (n(2)/2) U_2`, whose `j`-th column is `â_{2e(j)}(U)`
(columns, not rows: the `(i, j)` entry is `(n(2)/2) U(i, 2e(j))`). -/
theorem hazewinkelA_two {m : ℕ} (χ : HazewinkelChoice) :
    hazewinkelA m χ 2 = ((χ.n [2] : ℚ) / 2) • hazewinkelUMatrix ℚ m 2 := by
  ext i j
  rw [hazewinkelA, Matrix.of_apply, hazewinkelLogCoeff_two_smul, map_smul, hazewinkelHat_U_two,
    Matrix.smul_apply, hazewinkelUMatrix, Matrix.of_apply]

/-- Non-instance (19.1.7): `â` kills `U(1, 6e)` in dimension 1 (`6e ∈ D`). -/
theorem hazewinkelHat_U_six : hazewinkelHat ℚ 1 (hazewinkelU ℚ 1 0 (Finsupp.single 0 6)) = 0 := by
  have hd : 2 ≤ (Finsupp.single (0 : Fin 1) 6).degree := by rw [Finsupp.degree_single]; norm_num
  rw [hazewinkelU, dif_pos hd, hazewinkelHat, MvPolynomial.aeval_X, if_pos]
  dsimp only
  refine ⟨by simp, fun i k hk h ↦ ?_⟩
  have h' := congrArg Finsupp.degree h
  rw [Finsupp.degree_single, Finsupp.degree_single] at h'
  subst h'
  exact absurd hk (by decide)

/-- `S_{e(j)} = e(j)`. -/
theorem hazewinkelS_single_one {m : ℕ} (j : Fin m) :
    (fun i ↦ hazewinkelS ℚ m i (Finsupp.single j 1)) = Pi.single j 1 := by
  funext i
  rw [hazewinkelS, hazewinkelU_single_one]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- `S_{e(j)}^{(k)} = e(j)` for `k ≠ 0`. -/
theorem hazewinkelS_single_one_pow {m : ℕ} (j : Fin m) {k : ℕ} (hk : k ≠ 0) :
    (fun i ↦ hazewinkelS ℚ m i (Finsupp.single j 1) ^ k) = Pi.single j 1 := by
  funext i
  rw [congrFun (hazewinkelS_single_one j) i]
  by_cases h : i = j
  · subst h; rw [Pi.single_eq_same, one_pow]
  · rw [Pi.single_eq_of_ne h, zero_pow hk]

/-- Test (19.1.10): `a_{e(j)}(U, S) = e(j)`, so `h_{U,S}(X) ≡ X` modulo degree `2`. -/
theorem hazewinkelLogCoeffUS_single_one {m : ℕ} (χ : HazewinkelChoice) (j : Fin m) :
    hazewinkelLogCoeffUS m χ (Finsupp.single j 1) = Pi.single j 1 := by
  have hS : {k : ℕ × (Fin m →₀ ℕ) | 1 ≤ k.1 ∧ k.1 • k.2 = Finsupp.single j 1} =
      {(1, Finsupp.single j 1)} := by
    ext ⟨a, d⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨-, he⟩
      have hdeg := congrArg Finsupp.degree he
      rw [map_nsmul, Finsupp.degree_single, smul_eq_mul] at hdeg
      obtain rfl : a = 1 := Nat.eq_one_of_mul_eq_one_right hdeg
      exact ⟨rfl, by rwa [one_smul] at he⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨le_rfl, one_smul _ _⟩
  rw [hazewinkelLogCoeffUS, hS, finsum_mem_singleton]
  dsimp only
  rw [hazewinkelA_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec,
    hazewinkelS_single_one_pow j one_ne_zero]

/-- Characterisation (19.1.10): `a_{2e(j)}(U, S) = A_1 S_{2e(j)} + A_2 S_{e(j)} =
S_{2e(j)} + (n(2)/2) U_{2e(j)}`: the `S` enter through `S_{n/k}`, and `A_k` acts on the left. -/
theorem hazewinkelLogCoeffUS_two_smul {m : ℕ} (χ : HazewinkelChoice) (i j : Fin m) :
    hazewinkelLogCoeffUS m χ (2 • Finsupp.single j 1) i =
      hazewinkelS ℚ m i (2 • Finsupp.single j 1) + ((χ.n [2] : ℚ) / 2) •
        MvPolynomial.rename Sum.inl (hazewinkelU ℚ m i (2 • Finsupp.single j 1)) := by
  have hS : {k : ℕ × (Fin m →₀ ℕ) | 1 ≤ k.1 ∧ k.1 • k.2 = 2 • Finsupp.single j 1} =
      {(1, 2 • Finsupp.single j 1), (2, Finsupp.single j 1)} := by
    ext ⟨a, d⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨ha, he⟩
      have hdeg := congrArg Finsupp.degree he
      rw [map_nsmul, map_nsmul, Finsupp.degree_single, smul_eq_mul, smul_eq_mul, mul_one] at hdeg
      have ha2 : a ≤ 2 := Nat.le_of_dvd two_pos (Dvd.intro _ hdeg)
      interval_cases a
      · exact Or.inl ⟨rfl, by rwa [one_smul] at he⟩
      · refine Or.inr ⟨rfl, ?_⟩
        ext k
        have := DFunLike.congr_fun he k
        simp only [Finsupp.smul_apply, smul_eq_mul] at this
        omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨le_rfl, one_smul _ _⟩
      · exact ⟨one_le_two, rfl⟩
  have hne : ((1 : ℕ), 2 • Finsupp.single j 1) ≠ (2, Finsupp.single j 1) := by simp
  rw [hazewinkelLogCoeffUS, hS, finsum_mem_pair hne]
  dsimp only
  rw [Pi.add_apply, hazewinkelA_one, hazewinkelA_two, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mulVec, hazewinkelS_single_one_pow j two_ne_zero, Matrix.mulVec_single_one, pow_one]
  simp [hazewinkelUMatrix, map_smul]

/-- Characterisation (19.1.10) in dimension `1`: `a_{4e}(U, S) = S_{4e} + (n(2)/2) U_{2e} S_{2e}² +
A_4(U)`, with the square of `S_{2e}` beside `A_2(U) = (n(2)/2) U_{2e}`. -/
theorem hazewinkelLogCoeffUS_four (χ : HazewinkelChoice) :
    hazewinkelLogCoeffUS 1 χ (Finsupp.single 0 4) 0 =
      hazewinkelS ℚ 1 0 (Finsupp.single 0 4) + ((χ.n [2] : ℚ) / 2) •
        (MvPolynomial.rename Sum.inl (hazewinkelU ℚ 1 0 (Finsupp.single 0 2)) *
          hazewinkelS ℚ 1 0 (Finsupp.single 0 2) ^ 2) +
            MvPolynomial.rename Sum.inl (hazewinkelA 1 χ 4 0 0) := by
  have hS : {k : ℕ × (Fin 1 →₀ ℕ) | 1 ≤ k.1 ∧ k.1 • k.2 = Finsupp.single 0 4} =
      ({(1, Finsupp.single 0 4), (2, Finsupp.single 0 2), (4, Finsupp.single 0 1)} :
        Finset (ℕ × (Fin 1 →₀ ℕ))) := by
    ext ⟨a, d⟩
    obtain ⟨b, rfl⟩ : ∃ b, d = Finsupp.single 0 b := ⟨d 0, Finsupp.unique_single d⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq, Finsupp.smul_single, smul_eq_mul,
      (Finsupp.single_injective (0 : Fin 1)).eq_iff]
    constructor
    · rintro ⟨-, he⟩
      have ha : a ≤ 4 := Nat.le_of_dvd (by norm_num) (Dvd.intro _ he)
      interval_cases a <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  rw [hazewinkelLogCoeffUS, hS, finsum_mem_coe_finset, Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.map_apply,
    hazewinkelA_one, hazewinkelA_two, Matrix.one_apply_eq, map_one, one_mul, pow_one,
    congrFun (hazewinkelS_single_one_pow (0 : Fin 1) four_ne_zero) 0, Pi.single_eq_same, mul_one,
    Matrix.smul_apply, map_smul, hazewinkelUMatrix, Matrix.of_apply, Finsupp.smul_single,
    smul_eq_mul, smul_mul_assoc, add_assoc]

/-- Characterisation (19.1.10): `H_{U,S}` is the law with logarithm `h_{U,S}` (not `h_U`). Such a law
exists over `ℤ[U;S]` by the functional equation lemma. -/
theorem hazewinkelUniversalUS_spec (m : ℕ) (χ : HazewinkelChoice) :
    ∀ i, (hazewinkelLogUS m χ i).subst (fun j ↦
          ((hazewinkelUniversalUS m χ).toFun j).map (MvPolynomial.map (Int.castRingHom ℚ))) =
        (hazewinkelLogUS m χ i).subst (fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × Fin m) _)) +
          (hazewinkelLogUS m χ i).subst (fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × Fin m) _)) :=
  Classical.epsilon_spec (ComplementaryLemmas.FunctionalEquation.exists_hazewinkelUniversalUS χ)

/-- Characterisation (19.1.10): `α_{U,S}` has no constant term and `h_{U,S}(α_{U,S}(X)) = h_U(X)`
(source `h_U`, target `h_{U,S}`). -/
theorem hazewinkelAlphaUS_spec (m : ℕ) (χ : HazewinkelChoice) :
    (∀ i, coeff 0 (hazewinkelAlphaUS m χ i) = 0) ∧ ∀ i,
      (hazewinkelLogUS m χ i).subst
          (fun j ↦ (hazewinkelAlphaUS m χ j).map (MvPolynomial.map (Int.castRingHom ℚ))) =
        (hazewinkelLog m χ i).map (MvPolynomial.rename Sum.inl).toRingHom :=
  Classical.epsilon_spec (ComplementaryLemmas.FunctionalEquation.exists_hazewinkelAlphaUS χ)

/-- `h_{U,S}(X) ≡ X` modulo degree `2`. -/
theorem modEqDegree_hazewinkelLogUS {m : ℕ} (χ : HazewinkelChoice) (i : Fin m) :
    ModEqDegree 2 (hazewinkelLogUS m χ i) (X i) :=
  ComplementaryLemmas.FunctionalEquation.modEqDegree_of_coeff_eq χ
    (ComplementaryLemmas.FunctionalEquation.constantCoeff_hazewinkelLogUS χ)
    (fun _ hn ↦ ComplementaryLemmas.FunctionalEquation.hazewinkelLogCoeffUS_eq_sum χ hn) i

/-- Nothing is chosen: `H_{U,S}` is the only law over `ℤ[U;S]` with the logarithm `h_{U,S}`. -/
theorem eq_hazewinkelUniversalUS (m : ℕ) (χ : HazewinkelChoice)
    {F : MvFormalGroup (MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) ℤ) m}
    (h : ∀ i, (hazewinkelLogUS m χ i).subst
          (fun j ↦ (F.toFun j).map (MvPolynomial.map (Int.castRingHom ℚ))) =
        (hazewinkelLogUS m χ i).subst (fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × Fin m) _)) +
          (hazewinkelLogUS m χ i).subst (fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × Fin m) _))) :
    F = hazewinkelUniversalUS m χ :=
  Sanity.eq_of_subst_map_eq (MvPolynomial.map_injective _ Int.cast_injective)
    (modEqDegree_hazewinkelLogUS χ) fun i ↦ (h i).trans (hazewinkelUniversalUS_spec m χ i).symm

/-- Nothing is chosen: `α_{U,S}` is the only tuple over `ℤ[U;S]` without constant term whose image
over `ℚ[U;S]` satisfies `h_{U,S}(α(X)) = h_U(X)`. -/
theorem eq_hazewinkelAlphaUS (m : ℕ) (χ : HazewinkelChoice)
    {α : Fin m → MvPowerSeries (Fin m) (MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) ℤ)}
    (h₀ : ∀ i, coeff 0 (α i) = 0)
    (h : ∀ i, (hazewinkelLogUS m χ i).subst
          (fun j ↦ (α j).map (MvPolynomial.map (Int.castRingHom ℚ))) =
        (hazewinkelLog m χ i).map (MvPolynomial.rename Sum.inl).toRingHom) :
    α = hazewinkelAlphaUS m χ := by
  obtain ⟨h₀', h'⟩ := hazewinkelAlphaUS_spec m χ
  have hc {β : Fin m → MvPowerSeries (Fin m)
      (MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) ℤ)} (hβ : ∀ i, coeff 0 (β i) = 0)
      (i : Fin m) : constantCoeff ((β i).map (MvPolynomial.map (Int.castRingHom ℚ))) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, hβ, map_zero]
  have e := ComplementaryLemmas.FunctionalEquation.eq_of_subst_eq (modEqDegree_hazewinkelLogUS χ) (hc h₀)
    (hc h₀') fun i ↦ (h i).trans (h' i).symm
  refine funext fun i ↦ MvPowerSeries.ext fun n ↦
    MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_
  rw [← coeff_map, congrFun e i, coeff_map]

/-- In one variable, the coefficients of `f(a)` of degree `≤ 2` involve only `f` up to
degree `2`. -/
theorem coeff_subst_fin_one {τ K : Type*} [CommRing K] (f : MvPowerSeries (Fin 1) K)
    (a : Fin 1 → MvPowerSeries τ K) (ha : constantCoeff (a 0) = 0) {e : τ →₀ ℕ}
    (he : e.degree ≤ 2) :
    coeff e (f.subst a) =
      ∑ t ∈ Finset.range 3, coeff (Finsupp.single 0 t) f * coeff e (a 0 ^ t) := by
  have ha' : ∀ s, constantCoeff (a s) = 0 := Fin.forall_fin_one.2 ha
  rw [coeff_subst (hasSubst_of_constantCoeff_zero ha'), finsum_eq_sum_of_support_subset
    (s := (Finset.range 3).map ⟨fun t ↦ Finsupp.single 0 t, Finsupp.single_injective 0⟩),
    Finset.sum_map]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, smul_eq_mul]
    rw [Finsupp.prod_single_index (by rw [pow_zero])]
  · intro k hk
    have hk' : k = Finsupp.single 0 (k 0) :=
      Finsupp.unique_ext (by simp only [Fin.default_eq_zero, Finsupp.single_eq_same])
    rcases Nat.lt_or_ge (k 0) 3 with h3 | h3
    · simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Finset.coe_range, Set.mem_image,
        Set.mem_Iio]
      exact ⟨k 0, h3, hk'.symm⟩
    · exfalso
      apply hk
      beta_reduce
      rw [Sanity.coeff_prod_pow_eq_zero _ ha' (by rw [hk', Finsupp.degree_single]; omega),
        smul_zero]

/-- The `XY` coefficient of `F(X, Y)²` is `2`, for a law `F` in dimension `1`. -/
theorem coeff_XY_sq_map_toFun {A K : Type*} [CommRing A] [CommRing K] (φ : A →+* K)
    (F : MvFormalGroup A 1) :
    coeff (Finsupp.single (0, 0) 1 + Finsupp.single (1, 0) 1) (((F.toFun 0).map φ) ^ 2) = 2 := by
  set E : Fin 2 × Fin 1 →₀ ℕ := Finsupp.single (0, 0) 1 + Finsupp.single (1, 0) 1
  have hE : E.degree = 2 := by simp only [Fin.isValue, map_add, Finsupp.degree_single,
      Nat.reduceAdd, E]
  have hL : constantCoeff (X (0, 0) + X (1, 0) : MvPowerSeries (Fin 2 × Fin 1) K) = 0 := by
    simp only [Fin.isValue, map_add, constantCoeff_X, add_zero]
  rw [pow_two, Sanity.coeff_mul_eq_of_truncTotal_two (Sanity.truncTotal_two_map φ F 0)
    (Sanity.truncTotal_two_map φ F 0) (Sanity.constantCoeff_map_toFun φ F 0) hL hE]
  simp only [add_mul, mul_add, map_add, Sanity.coeff_X_mul_X]
  simp only [Fin.isValue, add_right_inj, Finsupp.ext_iff, Finsupp.single_apply, Prod.forall,
      Prod.mk.injEq, Fin.forall_fin_one, and_true, Fin.forall_fin_two, one_ne_zero, ↓reduceIte,
      zero_ne_one, and_self, Finsupp.coe_add, Pi.add_apply, add_zero, zero_add, add_left_inj, E]
  norm_num

/-- `S(1, 2e)` over `ℚ` is the image of `S(1, 2e)` over `ℤ`. -/
theorem map_hazewinkelS (n : Fin 1 →₀ ℕ) :
    MvPolynomial.map (Int.castRingHom ℚ) (hazewinkelS ℤ 1 0 n) = hazewinkelS ℚ 1 0 n := by
  rw [hazewinkelS, hazewinkelS, MvPolynomial.map_rename, Sanity.map_hazewinkelU]

/-- `a_{2e}(U, S) = S_{2e} + (n(2)/2) U_{2e}` in dimension `1`. -/
theorem hazewinkelLogCoeffUS_two (χ : HazewinkelChoice) :
    hazewinkelLogCoeffUS 1 χ (Finsupp.single 0 2) 0 =
      hazewinkelS ℚ 1 0 (Finsupp.single 0 2) + ((χ.n [2] : ℚ) / 2) •
        MvPolynomial.rename Sum.inl (hazewinkelU ℚ 1 0 (Finsupp.single 0 2)) := by
  have e : (2 • Finsupp.single (0 : Fin 1) 1 : Fin 1 →₀ ℕ) = Finsupp.single 0 2 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have := hazewinkelLogCoeffUS_two_smul (m := 1) χ 0 0
  rwa [e] at this

/-- Characterisation (19.1.10) in dimension `1`: the `XY` coefficient of `H_{U,S}` is
`-2 S(1, 2e) - n(2) U(1, 2e)`, as `h_{U,S} ≡ X + (S₂ + (n(2)/2) U₂) X²`. -/
theorem coeff_XY_hazewinkelUniversalUS_one (χ : HazewinkelChoice) :
    coeff (Finsupp.single (0, 0) 1 + Finsupp.single (1, 0) 1)
        ((hazewinkelUniversalUS 1 χ).toFun 0) =
      -2 * hazewinkelS ℤ 1 0 (Finsupp.single 0 2) - MvPolynomial.C (χ.n [2]) *
        MvPolynomial.rename Sum.inl (hazewinkelU ℤ 1 0 (Finsupp.single 0 2)) := by
  set F := hazewinkelUniversalUS 1 χ
  set φ : MvPolynomial (HazewinkelIndex 1 ⊕ HazewinkelIndex 1) ℤ →+*
    MvPolynomial (HazewinkelIndex 1 ⊕ HazewinkelIndex 1) ℚ := MvPolynomial.map (Int.castRingHom ℚ)
  have hE : (Finsupp.single ((0 : Fin 2), (0 : Fin 1)) 1 + Finsupp.single (1, 0) 1).degree = 2 := by
    simp only [Fin.isValue, map_add, Finsupp.degree_single, Nat.reduceAdd]
  have hE0 : (Finsupp.single ((0 : Fin 2), (0 : Fin 1)) 1 + Finsupp.single (1, 0) 1) ≠ 0 :=
    fun h0 ↦ by rw [h0, map_zero] at hE; exact absurd hE (by norm_num)
  have hs := Sanity.coeff_subst_toFun_eq_zero φ F _ (hazewinkelUniversalUS_spec 1 χ 0) 0 0
  rw [coeff_subst_fin_one _ _ (Sanity.constantCoeff_map_toFun φ F 0) hE.le] at hs
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Finsupp.single_zero, coeff_one, if_neg hE0, mul_zero, coeff_map] at hs
  rw [coeff_XY_sq_map_toFun] at hs
  change hazewinkelLogCoeffUS 1 χ (Finsupp.single 0 1) 0 * _ +
    hazewinkelLogCoeffUS 1 χ (Finsupp.single 0 2) 0 * 2 = 0 at hs
  rw [hazewinkelLogCoeffUS_single_one, hazewinkelLogCoeffUS_two, Pi.single_eq_same,
    one_mul] at hs
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [map_sub, map_mul, map_mul, map_neg, map_ofNat, MvPolynomial.map_C, map_hazewinkelS,
    MvPolynomial.map_rename, Sanity.map_hazewinkelU]
  have hc : (MvPolynomial.C ((χ.n [2] : ℚ) / 2) :
      MvPolynomial (HazewinkelIndex 1 ⊕ HazewinkelIndex 1) ℚ) * 2 =
      MvPolynomial.C (Int.castRingHom ℚ (χ.n [2])) := by
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul]
    congr 1
    simp only [isUnit_iff_ne_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      IsUnit.div_mul_cancel, eq_intCast]
  simp only [MvPolynomial.smul_eq_C_mul] at hs
  linear_combination hs -
    MvPolynomial.rename Sum.inl (hazewinkelU ℚ 1 0 (Finsupp.single 0 2)) * hc

/-- Characterisation (19.1.10) in dimension `1`: `α_{U,S}(X) = X - S(1, 2e) X² + ⋯`, as
`h_{U,S}(α(X)) = h_U(X)` and `a_2(U, S) - a_2(U) = S(1, 2e)`. -/
theorem coeff_hazewinkelAlphaUS_one (χ : HazewinkelChoice) :
    coeff (Finsupp.single 0 1) (hazewinkelAlphaUS 1 χ 0) = 1 ∧
      coeff (Finsupp.single 0 2) (hazewinkelAlphaUS 1 χ 0) =
        -hazewinkelS ℤ 1 0 (Finsupp.single 0 2) := by
  obtain ⟨h0, hα⟩ := hazewinkelAlphaUS_spec 1 χ
  set α := hazewinkelAlphaUS 1 χ
  set φ : MvPolynomial (HazewinkelIndex 1 ⊕ HazewinkelIndex 1) ℤ →+*
    MvPolynomial (HazewinkelIndex 1 ⊕ HazewinkelIndex 1) ℚ := MvPolynomial.map (Int.castRingHom ℚ)
  have hinj : Function.Injective φ := MvPolynomial.map_injective _ Int.cast_injective
  have hc0 : constantCoeff ((α 0).map φ) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, h0, map_zero]
  have key (n : Fin 1 →₀ ℕ) (hn : n.degree ≤ 2) (hn0 : n ≠ 0) :
      hazewinkelLogCoeffUS 1 χ (Finsupp.single 0 1) 0 * coeff n ((α 0).map φ) +
        hazewinkelLogCoeffUS 1 χ (Finsupp.single 0 2) 0 * coeff n (((α 0).map φ) ^ 2) =
      MvPolynomial.rename Sum.inl (hazewinkelLogCoeff 1 χ n 0) := by
    have k := congrArg (coeff n) (hα 0)
    rw [coeff_subst_fin_one _ _ hc0 hn, coeff_map] at k
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Finsupp.single_zero, coeff_one, if_neg hn0, mul_zero] at k
    exact k
  have h1 : coeff (Finsupp.single 0 1) ((α 0).map φ) = 1 := by
    have k := key (Finsupp.single 0 1) (by rw [Finsupp.degree_single]; omega)
      (Finsupp.single_ne_zero.2 one_ne_zero)
    have hz : coeff (Finsupp.single 0 1) (((α 0).map φ) ^ 2) = 0 :=
      coeff_of_lt_order ((by rw [Finsupp.degree_single]; norm_num : (((Finsupp.single
        (0 : Fin 1) 1 : Fin 1 →₀ ℕ).degree : ℕ) : ℕ∞) < 2).trans_le
          (le_order_pow_of_constantCoeff_eq_zero 2 hc0))
    rwa [hz, hazewinkelLogCoeffUS_single_one, hazewinkelLogCoeff_single_one, Pi.single_eq_same,
      Pi.single_eq_same, one_mul, mul_zero, add_zero, map_one] at k
  have htr : truncTotal 2 ((α 0).map φ) = truncTotal 2 (X 0) := by
    refine MvPolynomial.ext _ _ fun d ↦ ?_
    rw [coeff_truncTotal_eq_ite, coeff_truncTotal_eq_ite]
    split_ifs with hd
    · have hd' : d = Finsupp.single 0 (d 0) :=
        Finsupp.unique_ext (by simp only [Fin.default_eq_zero, Finsupp.single_eq_same])
      rw [hd', Finsupp.degree_single] at hd
      rw [hd']
      generalize d 0 = k at hd
      have hk : k < 2 := by exact_mod_cast hd
      interval_cases k
      · rw [Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply,
          coeff_zero_eq_constantCoeff_apply, hc0, constantCoeff_X]
      · rw [h1, coeff_X, if_pos rfl]
    · rfl
  have h2 : coeff (Finsupp.single 0 2) (((α 0).map φ) ^ 2) = 1 := by
    rw [pow_two, Sanity.coeff_mul_eq_of_truncTotal_two htr htr hc0 (constantCoeff_X 0)
      (Finsupp.degree_single 0 2), Sanity.coeff_X_mul_X, if_pos]
    rw [← Finsupp.single_add]
  refine ⟨hinj (by rw [← coeff_map, h1, map_one]), hinj ?_⟩
  have k := key (Finsupp.single 0 2) (by rw [Finsupp.degree_single])
    (Finsupp.single_ne_zero.2 two_ne_zero)
  rw [h2, hazewinkelLogCoeffUS_single_one, hazewinkelLogCoeffUS_two, Pi.single_eq_same, one_mul,
    Sanity.hazewinkelLogCoeff_two, map_smul, coeff_map] at k
  rw [map_neg, map_hazewinkelS]
  simp only [MvPolynomial.smul_eq_C_mul] at k
  linear_combination k

/-- Test (19.1.21): `ξ` is strict, `ξ(X) ≡ X` modulo degree `2` (`S_{e(j)} = e(j)`). -/
theorem coeff_single_one_hazewinkelXi {m : ℕ} (i j : Fin m) :
    coeff (Finsupp.single j 1) (hazewinkelXi ℤ m i) =
      (Pi.single j 1 : Fin m → MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) ℤ) i := by
  show hazewinkelS ℤ m i (Finsupp.single j 1) = _
  rw [hazewinkelS, hazewinkelU_single_one]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- Characterisation (19.1.21): the `X_j²` coefficient of `ξ_i(X)` is the fresh indeterminate
`S(i, 2e(j))`, not a `U`. -/
theorem coeff_single_two_hazewinkelXi {m : ℕ} (i j : Fin m) :
    coeff (Finsupp.single j 2) (hazewinkelXi ℤ m i) =
      MvPolynomial.X (Sum.inr (i, ⟨Finsupp.single j 2, (Finsupp.degree_single j 2).ge⟩)) := by
  show hazewinkelS ℤ m i (Finsupp.single j 2) = _
  rw [hazewinkelS, hazewinkelU, dif_pos (Finsupp.degree_single j 2).ge, MvPolynomial.rename_X]

/-- Characterisation (19.1.21): `G = ξ_* H_U` satisfies `G(ξ(X), ξ(Y)) = ξ(H_U(X, Y))`. -/
theorem hazewinkelXiLaw_spec (m : ℕ) (χ : HazewinkelChoice) :
    ∀ i, subst₂ (hazewinkelXiLaw m χ).toFun (fun j ↦ (hazewinkelXi ℤ m j).subst fun k ↦
          (X (0, k) : MvPowerSeries (Fin 2 × Fin m) _))
        (fun j ↦ (hazewinkelXi ℤ m j).subst fun k ↦ X (1, k)) i =
      (hazewinkelXi ℤ m i).subst fun j ↦
        ((hazewinkelUniversal m χ).toFun j).map (MvPolynomial.rename Sum.inl).toRingHom :=
  Classical.epsilon_spec (ComplementaryLemmas.FunctionalEquation.exists_hazewinkelXiLaw χ)

/-- Nothing is chosen: `ξ_* H_U` is the only law `G` with `G(ξ(X), ξ(Y)) = ξ(H_U(X, Y))`. -/
theorem eq_hazewinkelXiLaw (m : ℕ) (χ : HazewinkelChoice)
    {G : MvFormalGroup (MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) ℤ) m}
    (h : ∀ i, subst₂ G.toFun (fun j ↦ (hazewinkelXi ℤ m j).subst fun k ↦
          (X (0, k) : MvPowerSeries (Fin 2 × Fin m) _))
        (fun j ↦ (hazewinkelXi ℤ m j).subst fun k ↦ X (1, k)) i =
      (hazewinkelXi ℤ m i).subst fun j ↦
        ((hazewinkelUniversal m χ).toFun j).map (MvPolynomial.rename Sum.inl).toRingHom) :
    G = hazewinkelXiLaw m χ :=
  ComplementaryLemmas.FunctionalEquation.eq_of_subst₂_eq
    ComplementaryLemmas.FunctionalEquation.modEqDegree_hazewinkelXi fun i ↦
      (h i).trans (hazewinkelXiLaw_spec m χ i).symm

/-- `ξ(X)` (`c = 0`) or `ξ(Y)` (`c = 1`) is `X_c` below degree `2`, in dimension `1`. -/
theorem truncTotal_two_subst_hazewinkelXi (c : Fin 2) :
    truncTotal 2 ((hazewinkelXi ℤ 1 0).subst fun k ↦ (X (c, k) : MvPowerSeries (Fin 2 × Fin 1)
      (MvPolynomial (HazewinkelIndex 1 ⊕ HazewinkelIndex 1) ℤ))) = truncTotal 2 (X (c, 0)) := by
  refine MvPolynomial.ext _ _ fun d ↦ ?_
  rw [coeff_truncTotal_eq_ite, coeff_truncTotal_eq_ite]
  split_ifs with hd
  · have hd2 : d.degree ≤ 2 := by
      have : d.degree < 2 := by exact_mod_cast hd
      omega
    rw [coeff_subst_fin_one (hazewinkelXi ℤ 1 0) (fun k ↦ X (c, k)) (constantCoeff_X _) hd2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Finsupp.single_zero]
    rw [coeff_of_lt_order ((show (d.degree : ℕ∞) < 2 by exact_mod_cast hd).trans_le
        (le_order_pow_of_constantCoeff_eq_zero 2 (constantCoeff_X _))), mul_zero, add_zero,
      coeff_single_one_hazewinkelXi, Pi.single_eq_same, one_mul]
    have h00 : coeff 0 (hazewinkelXi ℤ 1 0) = 0 := by
      change hazewinkelS ℤ 1 0 0 = 0
      rw [hazewinkelS, hazewinkelU, dif_neg (by simp), if_neg, map_zero]
      exact fun h0 ↦ Finsupp.single_ne_zero.2 one_ne_zero h0.symm
    rw [h00, zero_mul, zero_add]
  · rfl

/-- `ξ(X)`, `ξ(Y)` have no constant term. -/
theorem constantCoeff_subst_hazewinkelXi (c : Fin 2) :
    constantCoeff ((hazewinkelXi ℤ 1 0).subst fun k ↦ (X (c, k) : MvPowerSeries (Fin 2 × Fin 1)
      (MvPolynomial (HazewinkelIndex 1 ⊕ HazewinkelIndex 1) ℤ))) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, Sanity.coeff_eq_of_truncTotal_two
    (truncTotal_two_subst_hazewinkelXi c) (by simp), coeff_zero_eq_constantCoeff_apply,
    constantCoeff_X]

/-- Characterisation (19.1.21) in dimension `1`: the `XY` coefficient of `ξ_* H_U` is
`2 S(1, 2e) - n(2) U(1, 2e)`, as `ξ = X + S₂ X² + ⋯` and `H_U` has `XY` coefficient
`-n(2) U(1, 2e)`. -/
theorem coeff_XY_hazewinkelXiLaw_one (χ : HazewinkelChoice) :
    coeff (Finsupp.single (0, 0) 1 + Finsupp.single (1, 0) 1) ((hazewinkelXiLaw 1 χ).toFun 0) =
      2 * hazewinkelS ℤ 1 0 (Finsupp.single 0 2) - MvPolynomial.C (χ.n [2]) *
        MvPolynomial.rename Sum.inl (hazewinkelU ℤ 1 0 (Finsupp.single 0 2)) := by
  set P : Fin 2 → MvPowerSeries (Fin 2 × Fin 1)
      (MvPolynomial (HazewinkelIndex 1 ⊕ HazewinkelIndex 1) ℤ) := fun c ↦
    (hazewinkelXi ℤ 1 0).subst fun k ↦ X (c, k) with hP
  have hE : (Finsupp.single ((0 : Fin 2), (0 : Fin 1)) 1 + Finsupp.single (1, 0) 1).degree = 2 := by
    simp only [Fin.isValue, map_add, Finsupp.degree_single, Nat.reduceAdd]
  have hE0 : (Finsupp.single ((0 : Fin 2), (0 : Fin 1)) 1 + Finsupp.single (1, 0) 1) ≠ 0 :=
    fun h0 ↦ by rw [h0, map_zero] at hE; exact absurd hE (by norm_num)
  have hb : ∀ s : Fin 2 × Fin 1, ![fun j ↦ (hazewinkelXi ℤ 1 j).subst fun k ↦
      (X (0, k) : MvPowerSeries (Fin 2 × Fin 1) _),
      fun j ↦ (hazewinkelXi ℤ 1 j).subst fun k ↦ X (1, k)] s.1 s.2 = P s.1 := by
    rintro ⟨c, j⟩
    fin_cases c <;> fin_cases j <;> rfl
  clear_value P
  have hPc (c : Fin 2) : constantCoeff (P c) = 0 := by
    rw [hP]; exact constantCoeff_subst_hazewinkelXi c
  have htP (c : Fin 2) : truncTotal 2 (P c) = truncTotal 2 (X (c, 0)) := by
    rw [hP]; exact truncTotal_two_subst_hazewinkelXi c
  have hl := hazewinkelXiLaw_spec 1 χ 0
  have hl' := congrArg (coeff (Finsupp.single ((0 : Fin 2), (0 : Fin 1)) 1 +
    Finsupp.single (1, 0) 1)) hl
  rw [subst₂] at hl'
  simp only [hb] at hl'
  rw [coeff_subst (hasSubst_of_constantCoeff_zero (a := fun p : Fin 2 × Fin 1 ↦ P p.1)
    fun s ↦ hPc s.1), finsum_eq_single _
    (Finsupp.single ((0 : Fin 2), (0 : Fin 1)) 1 + Finsupp.single (1, 0) 1)] at hl'
  rotate_left
  · intro d hd
    have hd' : d = Finsupp.single (0, 0) (d (0, 0)) + Finsupp.single (1, 0) (d (1, 0)) := by
      ext ⟨c, j⟩
      fin_cases c <;> fin_cases j <;> simp
    rw [hd'] at hd ⊢
    generalize d (0, 0) = a, d (1, 0) = b at hd ⊢
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_single_index (by rw [pow_zero]), Finsupp.prod_single_index (by rw [pow_zero])]
    rcases Nat.lt_or_ge (a + b) 3 with h3 | h3
    · have : a ≤ 2 := by omega
      have : b ≤ 2 := by omega
      have hX (c c' : Fin 2) : coeff (Finsupp.single ((0 : Fin 2), (0 : Fin 1)) 1 +
          Finsupp.single (1, 0) 1) (P c * P c') = coeff (Finsupp.single ((0 : Fin 2),
            (0 : Fin 1)) 1 + Finsupp.single (1, 0) 1) (X (c, 0) * X (c', 0)) :=
        Sanity.coeff_mul_eq_of_truncTotal_two (htP c) (htP c') (hPc c') (constantCoeff_X _) hE
      have wY : ∃ t : Fin 2 × Fin 1, t.1 ≠ 0 ∧
          (Finsupp.single ((0 : Fin 2), (0 : Fin 1)) 1 + Finsupp.single (1, 0) 1 :
            Fin 2 × Fin 1 →₀ ℕ) t ≠ 0 :=
        ⟨(1, 0), by simp, by simp⟩
      have wX : ∃ t : Fin 2 × Fin 1, t.1 ≠ 1 ∧
          (Finsupp.single ((0 : Fin 2), (0 : Fin 1)) 1 + Finsupp.single (1, 0) 1 :
            Fin 2 × Fin 1 →₀ ℕ) t ≠ 0 :=
        ⟨(0, 0), by simp, by simp⟩
      interval_cases a <;> interval_cases b <;> simp only [pow_zero, pow_one, one_mul, mul_one] <;>
        first
        | omega
        | (rw [coeff_one, if_neg hE0, smul_zero])
        | (rw [pow_two, hX, Sanity.coeff_X_mul_X, if_neg, smul_zero]
           simp [Finsupp.ext_iff, Finsupp.single_apply])
        | (simp only [hP]
           rw [Sanity.coeff_subst_X_eq_zero _ _ _ wY, smul_zero])
        | (simp only [hP]
           rw [Sanity.coeff_subst_X_eq_zero _ _ _ wX, smul_zero])
        | exact absurd rfl hd
    · rw [coeff_of_lt_order (f := P 0 ^ a * P 1 ^ b) ?_, smul_zero]
      refine (lt_of_eq_of_lt (congrArg (fun n : ℕ ↦ (n : ℕ∞)) hE)
        (by norm_num : ((2 : ℕ) : ℕ∞) < 3)).trans_le ((le_trans ?_ (add_le_add
          (le_order_pow_of_constantCoeff_eq_zero a (hPc 0))
          (le_order_pow_of_constantCoeff_eq_zero b (hPc 1)))).trans le_order_mul)
      exact_mod_cast h3
  rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    Finsupp.prod_single_index (by rw [pow_zero]), Finsupp.prod_single_index (by rw [pow_zero]),
    pow_one, pow_one, Sanity.coeff_mul_eq_of_truncTotal_two (htP 0) (htP 1) (hPc 1)
      (constantCoeff_X _) hE,
    Sanity.coeff_X_mul_X, if_pos rfl, smul_eq_mul, mul_one] at hl'
  rw [hl', coeff_subst_fin_one _ _ (Sanity.constantCoeff_map_toFun _ _ 0) hE.le]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Finsupp.single_zero, coeff_one, if_neg hE0, mul_zero]
  rw [coeff_XY_sq_map_toFun, coeff_single_one_hazewinkelXi, Pi.single_eq_same, one_mul,
    coeff_map, Sanity.coeff_XY_hazewinkelUniversal_one χ]
  change MvPolynomial.rename Sum.inl _ + hazewinkelS ℤ 1 0 (Finsupp.single 0 2) * 2 = _
  rw [map_neg, map_mul, MvPolynomial.rename_C]
  ring

/-- The coefficient of `X^q` in `f_g` is `b_q + s₁ σ(b₁)`. -/
theorem coeff_q_functionalEquationSeries {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
    (σ : K →+* K) (q : ℕ) (hq : 1 < q) (s : ℕ+ → K) (g : PowerSeries A) :
    PowerSeries.coeff q (PowerSeries.functionalEquationSeries σ q hq s g) =
      algebraMap A K (PowerSeries.coeff q g) +
        s 1 * σ (algebraMap A K (PowerSeries.coeff 1 g)) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
  rw [PowerSeries.functionalEquationSeries, PowerSeries.coeff_mk,
    PowerSeries.functionalEquationSeries.go, Finset.sum_eq_single 0]
  · have hdiv : (k + 1 + 1) / (k + 2) ^ (0 + 1) = 1 := by
      rw [zero_add, pow_one]; exact Nat.div_self (by omega)
    rw [if_pos (by rw [zero_add, pow_one]), hdiv, PowerSeries.functionalEquationSeries.go,
      Finset.sum_range_one, if_neg, add_zero, zero_add, pow_one]
    · rfl
    · intro h
      have := Nat.le_of_dvd one_pos h
      rw [zero_add, pow_one] at this
      omega
  · intro i _ hi
    rw [if_neg]
    intro hdvd
    have h1 := Nat.le_of_dvd (by omega) hdvd
    have h2 : (k + 2) ^ 2 ≤ (k + 2) ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- The coefficient of `X^{q²}` in `f_g` is `b_{q²} + s₁ σ(d_q) + s₂ σ²(b₁)`. -/
theorem coeff_q_sq_functionalEquationSeries {A K : Type*} [CommRing A] [CommRing K]
    [Algebra A K] (σ : K →+* K) (q : ℕ) (hq : 1 < q) (s : ℕ+ → K) (g : PowerSeries A) :
    PowerSeries.coeff (q ^ 2) (PowerSeries.functionalEquationSeries σ q hq s g) =
      algebraMap A K (PowerSeries.coeff (q ^ 2) g) +
        s 1 * σ (PowerSeries.coeff q (PowerSeries.functionalEquationSeries σ q hq s g)) +
          s 2 * (σ ^ 2) (algebraMap A K (PowerSeries.coeff 1 g)) := by
  obtain ⟨k, hk⟩ : ∃ k, q ^ 2 = k + 1 :=
    ⟨q ^ 2 - 1, by have := Nat.one_lt_pow two_ne_zero hq; omega⟩
  have hq2 : q ≤ q ^ 2 := Nat.le_self_pow two_ne_zero q
  rw [PowerSeries.functionalEquationSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk, hk,
    PowerSeries.functionalEquationSeries.go, Finset.sum_eq_add 0 1 zero_ne_one, ← hk, add_assoc]
  · have h0 : q ^ 2 / q ^ (0 + 1) = q := by
      rw [zero_add, pow_one, pow_two, Nat.mul_div_cancel _ (by omega)]
    have h1 : q ^ 2 / q ^ (1 + 1) = 1 := Nat.div_self (by positivity)
    rw [if_pos (by rw [zero_add, pow_one]; exact Dvd.intro_left _ (pow_two q).symm), h0,
      if_pos dvd_rfl, h1, pow_one, PowerSeries.functionalEquationSeries.go, Finset.sum_range_one,
      if_neg, add_zero, zero_add]
    · rfl
    · intro h
      have := Nat.le_of_dvd one_pos h
      rw [zero_add, pow_one] at this
      omega
  · intro i _ hi
    rw [if_neg]
    intro hdvd
    have h1 := Nat.le_of_dvd (by omega) hdvd
    have h2 : q ^ 3 ≤ q ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : q ^ 2 < q ^ 3 := Nat.pow_lt_pow_right hq (by norm_num)
    omega
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · intro h; exact absurd (Finset.mem_range.2 (by have := Nat.one_lt_pow two_ne_zero hq; omega)) h

/-- Renaming variables commutes with the powers of `σ = MvPolynomial.expand q`. -/
theorem rename_pow_expand {σ τ R : Type*} [CommSemiring R] (f : σ → τ) (q k : ℕ)
    (x : MvPolynomial σ R) :
    MvPolynomial.rename f (((MvPolynomial.expand q).toRingHom ^ k) x) =
      ((MvPolynomial.expand q).toRingHom ^ k) (MvPolynomial.rename f x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change MvPolynomial.rename f (MvPolynomial.expand q
        (((MvPolynomial.expand q).toRingHom ^ k) x)) =
      MvPolynomial.expand q (((MvPolynomial.expand q).toRingHom ^ k) (MvPolynomial.rename f x))
    rw [MvPolynomial.rename_expand, ih]

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- Characterisation (21.5.1) against (25.4.2): `aTypicalLogV` is the library's `FormalAModule.logV`
at `m = 1`, coefficientwise, after `V_r(1, 1) ↦ V_r` (`VIdx 1 → ℕ+`) and with `π` through
`algebraMap A K`. -/
theorem rename_coeff_logV {A K : Type*} [CommRing A] [Field K] [Algebra A K] (π : A) (q : ℕ)
    (hq : 2 ≤ q) (n : ℕ) :
    MvPolynomial.rename (fun v : FormalAModule.VIdx 1 ↦ v.1)
        (coeff (Finsupp.single 0 n) (FormalAModule.logV A K π hq 1 0)) =
      PowerSeries.coeff n (FormalAModule.aTypicalLogV (algebraMap A K π) q hq) := by
  rw [coeff_apply, FormalAModule.logV, MvPowerSeries.functionalEquationSeries,
    FormalAModule.aTypicalLogV, PowerSeries.functionalEquationSeries, PowerSeries.coeff_mk]
  rw [Finsupp.degree_single]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | N
    · rw [MvPowerSeries.functionalEquationSeries.go, PowerSeries.functionalEquationSeries.go]
      rfl
    rw [MvPowerSeries.functionalEquationSeries.go, PowerSeries.functionalEquationSeries.go]
    simp only [Pi.add_apply, Finset.sum_apply, map_add, map_sum]
    congr 1
    · rw [coeff_X, PowerSeries.coeff_X]
      by_cases hN : N = 0
      · subst hN; simp
      · rw [if_neg (by simpa using hN), if_neg (by omega)]; simp
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiff : (∀ j : Fin 1, q ^ (i + 1) ∣ (Finsupp.single (0 : Fin 1) (N + 1)) j) ↔
          q ^ (i + 1) ∣ N + 1 := by
        simp [Fin.forall_fin_one]
      by_cases hd : q ^ (i + 1) ∣ N + 1
      · rw [if_pos (hiff.2 hd), if_pos hd, Finsupp.mapRange_single]
        have hlt : (N + 1) / q ^ (i + 1) < N + 1 :=
          Nat.div_lt_self N.succ_pos (Nat.one_lt_pow i.succ_ne_zero hq)
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.smul_apply,
          Matrix.of_apply, smul_eq_mul, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
        rw [rename_pow_expand, ← ih _ hlt]
      · rw [if_neg (fun h ↦ hd (hiff.1 h)), if_neg hd, Pi.zero_apply, map_zero]

variable {K : Type*} [Field K]

/-- Helper (21.5.1): the coefficient of `X^q` in `f_V` is `a₁(V) = π⁻¹ V₁`. -/
theorem coeff_q_aTypicalLogV (π : K) (q : ℕ) (hq : 1 < q) :
    PowerSeries.coeff q (FormalAModule.aTypicalLogV π q hq) =
      MvPolynomial.C π⁻¹ * MvPolynomial.X 1 := by
  rw [FormalAModule.aTypicalLogV, coeff_q_functionalEquationSeries, PowerSeries.coeff_X,
    PowerSeries.coeff_X, if_neg (by omega), if_pos rfl]
  simp

/-- Helper (21.7.1): the coefficient of `X^q` in `f_{V,T}` is `T₁ + π⁻¹ V₁`. -/
theorem coeff_q_aTypicalLogVT (π : K) (q : ℕ) (hq : 1 < q) :
    PowerSeries.coeff q (FormalAModule.aTypicalLogVT π q hq) =
      MvPolynomial.X (Sum.inr 1) + MvPolynomial.C π⁻¹ * MvPolynomial.X (Sum.inl 1) := by
  have hsum : ∑ i ∈ Finset.range q, (if q ^ (i + 1) = q then
      (MvPolynomial.X (Sum.inr i.succPNat) : MvPolynomial (ℕ+ ⊕ ℕ+) K) else 0) =
      MvPolynomial.X (Sum.inr 1) := by
    rw [Finset.sum_eq_single 0, if_pos (by rw [zero_add, pow_one])]
    · rfl
    · intro i _ hi
      rw [if_neg]
      intro h
      have : q ^ 2 ≤ q ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  have hsum1 : ∑ i ∈ Finset.range 1, (if q ^ (i + 1) = 1 then
      (MvPolynomial.X (Sum.inr i.succPNat) : MvPolynomial (ℕ+ ⊕ ℕ+) K) else 0) = 0 := by
    rw [Finset.sum_range_one, if_neg]
    rw [zero_add, pow_one]; omega
  rw [FormalAModule.aTypicalLogVT, coeff_q_functionalEquationSeries, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, hsum, hsum1, if_neg (by omega), if_pos rfl]
  simp

/-- `η₁ = V₁ + π T₁` over `K[V;T]`. -/
theorem universalIsoCoeffFrac_one {π : K} (hπ : π ≠ 0) (q : ℕ) (hq : 1 < q) :
    FormalAModule.universalIsoCoeffFrac π q hq 1 =
      MvPolynomial.X (Sum.inl 1) + MvPolynomial.C π * MvPolynomial.X (Sum.inr 1) := by
  rw [FormalAModule.universalIsoCoeffFrac, pow_one, coeff_q_aTypicalLogVT, coeff_q_aTypicalLogV]
  have h0 : (fun j : ℕ+ ↦ if h : (j : ℕ) < 1 then FormalAModule.universalIsoCoeffFrac π q hq j
      else 0) = 0 := by
    funext j
    rw [dif_neg (by have := j.pos; omega)]
    rfl
  rw [h0]
  simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Pi.zero_apply, mul_zero,
    sub_zero]
  rw [mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hπ, map_one, one_mul, add_comm]

/-- Test (22.3.1), the right unit `η_R(v₁) = v₁ + p t₁` in `A`-typical form:
`η₁(V;T) = V₁ + π T₁` in `A[V;T]` (`π ≠ 0`). -/
theorem universalIsoCoeff_one {A : Type*} [CommRing A] [Algebra A K] [IsFractionRing A K]
    {π : A} (hπ : π ≠ 0) (q : ℕ) (hq : 1 < q) :
    FormalAModule.universalIsoCoeff K π q hq 1 =
      MvPolynomial.X (Sum.inl 1) + MvPolynomial.C π * MvPolynomial.X (Sum.inr 1) := by
  have hinj : Function.Injective (MvPolynomial.map (σ := ℕ+ ⊕ ℕ+) (algebraMap A K)) :=
    MvPolynomial.map_injective _ (IsFractionRing.injective A K)
  have hπ' : algebraMap A K π ≠ 0 := fun h ↦
    hπ (IsFractionRing.injective A K (h.trans (map_zero _).symm))
  have hw : MvPolynomial.map (algebraMap A K)
      (MvPolynomial.X (Sum.inl 1) + MvPolynomial.C π * MvPolynomial.X (Sum.inr 1)) =
      FormalAModule.universalIsoCoeffFrac (algebraMap A K π) q hq ((1 : ℕ+) : ℕ) := by
    rw [PNat.one_coe, universalIsoCoeffFrac_one hπ', map_add, map_mul, MvPolynomial.map_X,
      MvPolynomial.map_X, MvPolynomial.map_C]
  apply hinj
  rw [hw]
  exact Classical.epsilon_spec (p := fun x ↦ MvPolynomial.map (algebraMap A K) x =
    FormalAModule.universalIsoCoeffFrac (algebraMap A K π) q hq ((1 : ℕ+) : ℕ)) ⟨_, hw⟩

/-- Characterisation (22.3.1) in the lowest degree: the coefficients of `X^q` in `f_V(η)` and in
`f_{V,T}(X)` agree (`π⁻¹ η₁ = T₁ + π⁻¹ V₁`). -/
theorem coeff_q_map_aTypicalLogV {π : K} (hπ : π ≠ 0) (q : ℕ) (hq : 1 < q) :
    PowerSeries.coeff q (PowerSeries.map (MvPolynomial.aeval fun j : ℕ+ ↦
        FormalAModule.universalIsoCoeffFrac π q hq j).toRingHom
      (FormalAModule.aTypicalLogV π q hq)) =
      PowerSeries.coeff q (FormalAModule.aTypicalLogVT π q hq) := by
  rw [PowerSeries.coeff_map, coeff_q_aTypicalLogV, coeff_q_aTypicalLogVT]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, PNat.one_coe, universalIsoCoeffFrac_one hπ, MvPolynomial.algebraMap_eq]
  rw [mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hπ, map_one, one_mul, add_comm]

/-- Helper (21.5.1): the coefficient of `X^{q²}` in `f_V` is `π⁻¹ V₁ π⁻¹ V₁^q + π⁻¹ V₂`. -/
theorem coeff_q_sq_aTypicalLogV (π : K) (q : ℕ) (hq : 1 < q) :
    PowerSeries.coeff (q ^ 2) (FormalAModule.aTypicalLogV π q hq) =
      MvPolynomial.C π⁻¹ * MvPolynomial.X 1 * (MvPolynomial.C π⁻¹ * MvPolynomial.X 1 ^ q) +
        MvPolynomial.C π⁻¹ * MvPolynomial.X 2 := by
  have h := coeff_q_sq_functionalEquationSeries (MvPolynomial.expand q).toRingHom q hq
    (fun i ↦ MvPolynomial.C π⁻¹ * MvPolynomial.X i) (PowerSeries.X : PowerSeries K)
  rw [← FormalAModule.aTypicalLogV, coeff_q_aTypicalLogV, PowerSeries.coeff_X, PowerSeries.coeff_X,
    if_neg (by have := Nat.one_lt_pow two_ne_zero hq; omega), if_pos rfl] at h
  rw [h]
  simp

/-- Characterisation (22.3.1) in degree `q²`, through the recursive step of `η₂`: the coefficients
of `X^{q²}` in `f_V(η)` and in `f_{V,T}(X)` agree (`π ≠ 0`). -/
theorem coeff_q_sq_map_aTypicalLogV {π : K} (hπ : π ≠ 0) (q : ℕ) (hq : 1 < q) :
    PowerSeries.coeff (q ^ 2) (PowerSeries.map (MvPolynomial.aeval fun j : ℕ+ ↦
        FormalAModule.universalIsoCoeffFrac π q hq j).toRingHom
      (FormalAModule.aTypicalLogV π q hq)) =
      PowerSeries.coeff (q ^ 2) (FormalAModule.aTypicalLogVT π q hq) := by
  have h2 : FormalAModule.universalIsoCoeffFrac π q hq 2 = MvPolynomial.C π *
      (PowerSeries.coeff (q ^ 2) (FormalAModule.aTypicalLogVT π q hq) -
        MvPolynomial.C π⁻¹ * FormalAModule.universalIsoCoeffFrac π q hq 1 *
          (MvPolynomial.C π⁻¹ * FormalAModule.universalIsoCoeffFrac π q hq 1 ^ q)) := by
    rw [FormalAModule.universalIsoCoeffFrac.eq_1, coeff_q_sq_aTypicalLogV]
    simp
  have hc : (MvPolynomial.C π⁻¹ * MvPolynomial.C π : MvPolynomial (ℕ+ ⊕ ℕ+) K) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hπ, map_one]
  rw [PowerSeries.coeff_map, coeff_q_sq_aTypicalLogV]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_add, map_pow,
    MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq, PNat.one_coe]
  rw [show ((2 : ℕ+) : ℕ) = 2 from rfl, h2]
  linear_combination (PowerSeries.coeff (q ^ 2) (FormalAModule.aTypicalLogVT π q hq) -
    MvPolynomial.C π⁻¹ * FormalAModule.universalIsoCoeffFrac π q hq 1 *
      (MvPolynomial.C π⁻¹ * FormalAModule.universalIsoCoeffFrac π q hq 1 ^ q)) * hc

/-- Degenerate (22.3.1): for `π = 0` (outside the source) `η_n = 0`, as `C 0 = 0` in Lean. -/
theorem universalIsoCoeffFrac_zero_pi (q : ℕ) (hq : 1 < q) (n : ℕ) :
    FormalAModule.universalIsoCoeffFrac (0 : K) q hq n = 0 := by
  rw [FormalAModule.universalIsoCoeffFrac.eq_1, map_zero, zero_mul]

end MvFormalGroup.StrictIsoSanity
