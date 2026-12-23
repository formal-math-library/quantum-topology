/-
Tests for the number `τ_{n,p,q}`.
-/
import Canon.Skein.TorusKnotFilling
import Canon.Lemmas.Skein.ChebyshevRoots
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor

/-!
# Tests for `Skein.torusKnotFillingTau`

Values of `τ_{n,p,q}` for fillings of the trefoil and of `T(2,5)`, for lens space fillings and
for the slopes `1/q`, where the count of irreducible characters agrees with that of a Brieskorn
sphere; its closed form `⌊|p - (4n+2)q| / 2⌋`, its symmetries, and its description as a number of
roots of a Chebyshev polynomial.
-/

namespace Skein

/-- Slope `1/1` on the trefoil (`n = 1`): `τ = |1/2 - 3| - 1/2 = 2`. -/
theorem torusKnotFillingTau_one_one_one : torusKnotFillingTau 1 1 1 = 2 := by
  norm_num [torusKnotFillingTau]

/-- Slope `-1/1` on the trefoil: `τ = |-1/2 - 3| - 1/2 = 3`. -/
theorem torusKnotFillingTau_one_neg_one_one : torusKnotFillingTau 1 (-1) 1 = 3 := by
  norm_num [torusKnotFillingTau]

/-- An even numerator has no correction term: slope `2/1` on the trefoil gives `|1 - 3| = 2`. -/
theorem torusKnotFillingTau_one_two_one : torusKnotFillingTau 1 2 1 = 2 := by
  norm_num [torusKnotFillingTau]

/-- Slope `1/1` on `T(2,5)` (`n = 2`): `τ = |1/2 - 5| - 1/2 = 4`. -/
theorem torusKnotFillingTau_two_one_one : torusKnotFillingTau 2 1 1 = 4 := by
  norm_num [torusKnotFillingTau]

/-- Slope `3/2` on `T(2,5)`: `τ = |3/2 - 10| - 1/2 = 8`. -/
theorem torusKnotFillingTau_two_three_two : torusKnotFillingTau 2 3 2 = 8 := by
  have h : Odd (3 : ℤ) := ⟨1, rfl⟩
  norm_num [torusKnotFillingTau, h]

/-- The trivial filling, of slope `1/0`, has `τ = 0` for every `n`. -/
theorem torusKnotFillingTau_one_zero (n : ℤ) : torusKnotFillingTau n 1 0 = 0 := by
  norm_num [torusKnotFillingTau]

/-- At the slope `0/1`, which the theorem excludes, the formula still has a value: `|0 - 3| = 3`
on the trefoil. -/
theorem torusKnotFillingTau_one_zero_one : torusKnotFillingTau 1 0 1 = 3 := by
  norm_num [torusKnotFillingTau]

/-- The slopes `(4n+2)q ± 1` over `q`, whose fillings are lens spaces, have `τ = 0`: such a
manifold has no irreducible character.  On the trefoil these are the slopes `5` and `7`. -/
theorem torusKnotFillingTau_lens (n q : ℤ) :
    torusKnotFillingTau n ((4 * n + 2) * q + 1) q = 0 ∧
      torusKnotFillingTau n ((4 * n + 2) * q - 1) q = 0 := by
  have h1 : Odd ((4 * n + 2) * q + 1) := ⟨(2 * n + 1) * q, by ring⟩
  have h2 : Odd ((4 * n + 2) * q - 1) := ⟨(2 * n + 1) * q - 1, by ring⟩
  have e1 : (((4 * n + 2) * q + 1 : ℤ) : ℚ) / 2 - (2 * n + 1) * q = 1 / 2 := by
    push_cast
    ring
  have e2 : (((4 * n + 2) * q - 1 : ℤ) : ℚ) / 2 - (2 * n + 1) * q = -(1 / 2) := by
    push_cast
    ring
  constructor
  · simp only [torusKnotFillingTau, h1, if_true, e1]
    norm_num
  · simp only [torusKnotFillingTau, h2, if_true, e2, abs_neg]
    norm_num

/-- The case `p = 1`: `τ_{n,1,q} = (|(4n+2)q - 1| - 1) / 2`. -/
theorem torusKnotFillingTau_one (n q : ℤ) :
    torusKnotFillingTau n 1 q = (|(4 * (n : ℚ) + 2) * q - 1| - 1) / 2 := by
  have h : ((1 : ℤ) : ℚ) / 2 - (2 * n + 1) * q = -(((4 * (n : ℚ) + 2) * q - 1) / 2) := by
    push_cast
    ring
  simp only [torusKnotFillingTau, h, abs_neg, odd_one, if_true, abs_div]
  norm_num
  ring

/-- For `n, q > 0` the filling of slope `1/q` is the Brieskorn sphere `Σ(2, 2n+1, 2(2n+1)q-1)`,
and `τ_{n,1,q} · n` agrees with the number `(a-1)(b-1)(c-1)/4` of irreducible characters of the
Brieskorn sphere `Σ(a,b,c)`. -/
theorem torusKnotFillingTau_one_mul_eq_brieskorn (n q : ℤ) (hn : 0 < n) (hq : 0 < q) :
    torusKnotFillingTau n 1 q * n =
      ((2 : ℚ) - 1) * ((2 * n + 1) - 1) * ((2 * (2 * n + 1) * q - 1) - 1) / 4 := by
  rw [torusKnotFillingTau_one]
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hq
  have h : (0 : ℚ) ≤ (4 * (n : ℚ) + 2) * q - 1 := by nlinarith
  rw [abs_of_nonneg h]
  ring

/-- At the excluded slope `4n+2` the number `τ` vanishes. -/
theorem torusKnotFillingTau_exceptional (n : ℤ) : torusKnotFillingTau n (4 * n + 2) 1 = 0 := by
  have h : ¬ Odd (4 * n + 2) := by
    rw [Int.not_odd_iff_even]
    exact ⟨2 * n + 1, by ring⟩
  simp only [torusKnotFillingTau, h, if_false, sub_zero]
  push_cast
  rw [abs_eq_zero]
  ring

/-- Twice `τ`, plus one when `p` is odd, is `|p - (4n+2)q|`. -/
theorem two_mul_torusKnotFillingTau (n p q : ℤ) :
    2 * torusKnotFillingTau n p q + (if Odd p then 1 else 0) = |p - (4 * n + 2) * q| := by
  have h : |(p : ℚ) / 2 - (2 * n + 1) * q| = |((p - (4 * n + 2) * q : ℤ) : ℚ)| / 2 := by
    rw [← abs_two, ← abs_div]
    congr 1
    push_cast
    ring
  rw [torusKnotFillingTau, h]
  split_ifs <;> push_cast <;> ring


/-- The value of `τ` is the natural number `⌊|p - (4n+2)q| / 2⌋`. -/
theorem torusKnotFillingTau_eq_natAbs_div (n p q : ℤ) :
    torusKnotFillingTau n p q = ((p - (4 * n + 2) * q).natAbs / 2 : ℕ) := by
  have h := two_mul_torusKnotFillingTau n p q
  have hpar : Odd p ↔ Odd (p - (4 * n + 2) * q).natAbs := by
    rw [Int.natAbs_odd, Int.odd_sub]
    have he : Even ((4 * n + 2) * q) := ⟨(2 * n + 1) * q, by ring⟩
    simp [he]
  have hq : ((|p - (4 * n + 2) * q| : ℤ) : ℚ) = ((p - (4 * n + 2) * q).natAbs : ℚ) := by
    rw [← Int.natCast_natAbs]
    simp
  rw [hq] at h
  generalize (p - (4 * n + 2) * q).natAbs = k at h hpar ⊢
  by_cases hp : Odd p
  · obtain ⟨m, hm⟩ := hpar.1 hp
    have hdiv : k / 2 = m := by omega
    rw [if_pos hp] at h
    rw [hdiv]
    have : (k : ℚ) = 2 * m + 1 := by rw [hm]; push_cast; ring
    linarith
  · have hke : Even k := by
      rw [← Nat.not_odd_iff_even]
      exact fun hk' => hp (hpar.2 hk')
    obtain ⟨m, hm⟩ := hke
    have hdiv : k / 2 = m := by omega
    rw [if_neg hp] at h
    rw [hdiv]
    have : (k : ℚ) = 2 * m := by rw [hm]; push_cast; ring
    linarith

/-- `τ` is never negative. -/
theorem torusKnotFillingTau_nonneg (n p q : ℤ) : 0 ≤ torusKnotFillingTau n p q := by
  rw [torusKnotFillingTau_eq_natAbs_div]
  exact Nat.cast_nonneg _

/-- `τ` only depends on the slope `p/q`: it is unchanged when `p` and `q` change sign together. -/
theorem torusKnotFillingTau_neg_neg (n p q : ℤ) :
    torusKnotFillingTau n (-p) (-q) = torusKnotFillingTau n p q := by
  have h : ((-p : ℤ) : ℚ) / 2 - (2 * n + 1) * ((-q : ℤ) : ℚ)
      = -((p : ℚ) / 2 - (2 * n + 1) * q) := by
    push_cast
    ring
  simp only [torusKnotFillingTau, h, abs_neg, odd_neg]

/-- Passing to the mirror image `T(2,-(2n+1)) = T(2,2(-n-1)+1)` of the knot amounts to reversing
the sign of the slope. -/
theorem torusKnotFillingTau_mirror (n p q : ℤ) :
    torusKnotFillingTau (-n - 1) p q = torusKnotFillingTau n (-p) q := by
  have h : (p : ℚ) / 2 - (2 * ((-n - 1 : ℤ) : ℚ) + 1) * q
      = -(((-p : ℤ) : ℚ) / 2 - (2 * n + 1) * q) := by
    push_cast
    ring
  simp only [torusKnotFillingTau, h, abs_neg, odd_neg]

/-- Lemma 8.6 of Detcherry, Kalfagianni and Sikora: for coprime `p`, `q` and
`k = |p - (4n+2)q|`, the number of complex roots `t ≠ ±2` of `T_k (t) = 2 (-1) ^ q` is
`τ_{n,p,q}`, where `T_k` is the Chebyshev polynomial with `T_0 = 2`, `T_1 = t`. -/
theorem torusKnotFillingTau_eq_ncard_roots (n p q : ℤ) (hpq : IsCoprime p q) :
    torusKnotFillingTau n p q =
      {t : ℂ | (Polynomial.Chebyshev.C ℂ |p - (4 * n + 2) * q|).eval t = 2 * (-1) ^ q ∧
        t ≠ 2 ∧ t ≠ -2}.ncard := by
  rw [torusKnotFillingTau_eq_natAbs_div, ← Int.natCast_natAbs]
  have hpar : Odd (p - (4 * n + 2) * q).natAbs ↔ Odd p := by
    rw [Int.natAbs_odd, Int.odd_sub]
    have he : Even ((4 * n + 2) * q) := ⟨(2 * n + 1) * q, by ring⟩
    simp [he]
  have hk0 : (p - (4 * n + 2) * q).natAbs = 0 → Odd q := by
    intro h0
    have h1 : p = (4 * n + 2) * q := by
      have := Int.natAbs_eq_zero.1 h0
      linarith
    obtain ⟨u, v, huv⟩ := hpq
    have h2 : q * (u * (4 * n + 2) + v) = 1 := by rw [← huv, h1]; ring
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h2 with h3 | h3
    · rw [h3]; exact odd_one
    · rw [h3]; exact odd_neg_one
  have hpq2 : Even q → Odd p := by
    intro hq
    by_contra hp
    rw [Int.not_odd_iff_even] at hp
    obtain ⟨u, v, huv⟩ := hpq
    have : (2 : ℤ) ∣ 1 := by
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right hp.two_dvd _) (dvd_mul_of_dvd_right hq.two_dvd _)
    omega
  generalize (p - (4 * n + 2) * q).natAbs = k at hpar hk0 ⊢
  congr 1
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hq := hk0 rfl
    have hempty : {t : ℂ | (Polynomial.Chebyshev.C ℂ ((0 : ℕ) : ℤ)).eval t = 2 * (-1) ^ q ∧
        t ≠ 2 ∧ t ≠ -2} = ∅ := by
      ext t
      simp only [Nat.cast_zero, Polynomial.Chebyshev.C_zero, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro h
      rw [hq.neg_one_zpow] at h
      norm_num at h
    rw [hempty, Set.ncard_empty]
  · have hε : ((-1 : ℂ) ^ q) * ((-1 : ℂ) ^ q) = 1 := by
      rcases Int.even_or_odd q with h | h
      · rw [h.neg_one_zpow, one_mul]
      · rw [h.neg_one_zpow]; norm_num
    have key := Polynomial.Chebyshev.two_mul_ncard_roots_C_sub k hk ((-1 : ℂ) ^ q) hε
    have h1 : ¬ ((-1 : ℂ) = 1) := by norm_num
    rcases Int.even_or_odd q with hq | hq
    · have hko : Odd k := hpar.2 (hpq2 hq)
      rw [hq.neg_one_zpow] at key ⊢
      rw [hko.neg_one_pow, if_pos rfl, if_neg h1] at key
      omega
    · rw [hq.neg_one_zpow] at key ⊢
      rw [if_neg h1] at key
      rcases Nat.even_or_odd k with hke | hko
      · rw [hke.neg_one_pow, if_neg (Ne.symm h1)] at key
        omega
      · rw [hko.neg_one_pow, if_pos rfl] at key
        omega

/-- From the proof of Lemma 8.6: for coprime `p`, `q` and `k = |p - (4n+2)q|`, the polynomial
`T_k (t) - 2 (-1) ^ q` has `(k+1)/2` complex roots when `k` is odd and `k/2` when `k` is even; both
numbers are `⌊(k+1)/2⌋`.  The roots `±2` are counted here, unlike in `τ`: exactly one of them
occurs when `p` is odd, and none when `p` is even. -/
theorem ncard_roots_eq (n p q : ℤ) (hpq : IsCoprime p q) :
    {t : ℂ | (Polynomial.Chebyshev.C ℂ |p - (4 * n + 2) * q|).eval t = 2 * (-1) ^ q}.ncard =
      ((p - (4 * n + 2) * q).natAbs + 1) / 2 := by
  have hτ := torusKnotFillingTau_eq_ncard_roots n p q hpq
  rw [torusKnotFillingTau_eq_natAbs_div] at hτ
  have hτ' : {t : ℂ | (Polynomial.Chebyshev.C ℂ |p - (4 * n + 2) * q|).eval t = 2 * (-1) ^ q ∧
      t ≠ 2 ∧ t ≠ -2}.ncard = (p - (4 * n + 2) * q).natAbs / 2 := by exact_mod_cast hτ.symm
  have h2 := Polynomial.Chebyshev.eval_C_two_eq_iff |p - (4 * n + 2) * q| q
  have hm2 := Polynomial.Chebyshev.eval_C_neg_two_eq_iff |p - (4 * n + 2) * q| q
  have hkp : Even |p - (4 * n + 2) * q| ↔ Even p := by
    rw [even_abs, Int.even_sub]
    have he : Even ((4 * n + 2) * q) := ⟨(2 * n + 1) * q, by ring⟩
    simp [he]
  rw [hkp] at hm2
  have hpar : Odd (p - (4 * n + 2) * q).natAbs ↔ Odd p := by
    rw [Int.natAbs_odd, Int.odd_sub]
    have he : Even ((4 * n + 2) * q) := ⟨(2 * n + 1) * q, by ring⟩
    simp [he]
  have hpq2 : ¬ (Even p ∧ Even q) := by
    rintro ⟨hp, hq⟩
    obtain ⟨u, v, huv⟩ := hpq
    have : (2 : ℤ) ∣ 1 := by
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right hp.two_dvd _) (dvd_mul_of_dvd_right hq.two_dvd _)
    omega
  have hfin : {t : ℂ | (Polynomial.Chebyshev.C ℂ |p - (4 * n + 2) * q|).eval t =
      2 * (-1) ^ q}.Finite := by
    rcases Nat.eq_zero_or_pos (p - (4 * n + 2) * q).natAbs with h0 | hpos
    · have hq : ¬ Even q := by
        intro hq
        have hp : ¬ Even p := fun hp => hpq2 ⟨hp, hq⟩
        rw [Int.not_even_iff_odd, ← hpar, h0] at hp
        exact absurd hp (by decide)
      have hz : |p - (4 * n + 2) * q| = 0 := by
        rw [Int.abs_eq_natAbs, h0]; rfl
      have hempty : {t : ℂ | (Polynomial.Chebyshev.C ℂ |p - (4 * n + 2) * q|).eval t =
          2 * (-1) ^ q} = ∅ := by
        ext t
        simp only [hz, Polynomial.Chebyshev.C_zero, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false]
        rw [(Int.not_even_iff_odd.1 hq).neg_one_zpow]
        norm_num
      rw [hempty]
      exact Set.finite_empty
    · have hε : ((-1 : ℂ) ^ q) * ((-1 : ℂ) ^ q) = 1 := by
        rcases Int.even_or_odd q with h | h
        · rw [h.neg_one_zpow, one_mul]
        · rw [h.neg_one_zpow]; norm_num
      have := Polynomial.Chebyshev.finite_setOf_eval_C_eq _ hpos _ hε
      rwa [Int.natCast_natAbs] at this
  set S : Set ℂ := {t : ℂ | (Polynomial.Chebyshev.C ℂ |p - (4 * n + 2) * q|).eval t =
    2 * (-1) ^ q} with hS
  set S' : Set ℂ := {t : ℂ | (Polynomial.Chebyshev.C ℂ |p - (4 * n + 2) * q|).eval t =
    2 * (-1) ^ q ∧ t ≠ 2 ∧ t ≠ -2} with hS'
  have hsub : S' ⊆ S := fun t ht => ht.1
  have hfin' : S'.Finite := hfin.subset hsub
  have h2S' : (2 : ℂ) ∉ S' := fun h => h.2.1 rfl
  have hm2S' : (-2 : ℂ) ∉ S' := fun h => h.2.2 rfl
  generalize (p - (4 * n + 2) * q).natAbs = k at hτ' hpar ⊢
  rcases Int.even_or_odd p with hp | hp
  · have hq : ¬ Even q := fun hq => hpq2 ⟨hp, hq⟩
    have hSS' : S = S' := by
      refine Set.Subset.antisymm (fun t ht => ⟨ht, ?_, ?_⟩) hsub
      · rintro rfl
        exact hq (h2.1 ht)
      · rintro rfl
        exact hq ((hm2.1 ht).1 hp)
    have hk : ¬ Odd k := fun hk => (Int.not_even_iff_odd.2 (hpar.1 hk)) hp
    obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.1 hk
    rw [hSS', hτ']
    omega
  · obtain ⟨m, hm⟩ := hpar.2 hp
    have hp' : ¬ Even p := Int.not_even_iff_odd.2 hp
    rcases Int.even_or_odd q with hq | hq
    · have hSS' : S = insert 2 S' := by
        ext t
        simp only [Set.mem_insert_iff]
        constructor
        · intro ht
          by_cases ht2 : t = 2
          · exact Or.inl ht2
          · refine Or.inr ⟨ht, ht2, ?_⟩
            rintro rfl
            exact hp' ((hm2.1 ht).2 hq)
        · rintro (rfl | ht)
          · exact h2.2 hq
          · exact hsub ht
      rw [hSS', Set.ncard_insert_of_notMem h2S' hfin', hτ']
      omega
    · have hq' : ¬ Even q := Int.not_even_iff_odd.2 hq
      have hSS' : S = insert (-2) S' := by
        ext t
        simp only [Set.mem_insert_iff]
        constructor
        · intro ht
          by_cases ht2 : t = -2
          · exact Or.inl ht2
          · refine Or.inr ⟨ht, ?_, ht2⟩
            rintro rfl
            exact hq' (h2.1 ht)
        · rintro (rfl | ht)
          · exact hm2.2 ⟨fun h => absurd h hp', fun h => absurd h hq'⟩
          · exact hsub ht
      rw [hSS', Set.ncard_insert_of_notMem hm2S' hfin', hτ']
      omega

/-- The last step of the proof of Lemma 8.6: for coprime `p` and `q`, the number of all complex
roots of `T_k (t) - 2 (-1) ^ q`, `k = |p - (4n+2)q|`, is `τ_{n,p,q}` plus one when `p` is odd,
and `τ_{n,p,q}` when `p` is even. -/
theorem torusKnotFillingTau_add_eq_ncard_roots (n p q : ℤ) (hpq : IsCoprime p q) :
    torusKnotFillingTau n p q + (if Odd p then 1 else 0) =
      {t : ℂ | (Polynomial.Chebyshev.C ℂ |p - (4 * n + 2) * q|).eval t = 2 * (-1) ^ q}.ncard := by
  rw [ncard_roots_eq n p q hpq, torusKnotFillingTau_eq_natAbs_div]
  have hpar : Odd p ↔ Odd (p - (4 * n + 2) * q).natAbs := by
    rw [Int.natAbs_odd, Int.odd_sub]
    have he : Even ((4 * n + 2) * q) := ⟨(2 * n + 1) * q, by ring⟩
    simp [he]
  generalize (p - (4 * n + 2) * q).natAbs = k at hpar ⊢
  by_cases hp : Odd p
  · obtain ⟨m, hm⟩ := hpar.1 hp
    have h1 : k / 2 = m := by omega
    have h2 : (k + 1) / 2 = m + 1 := by omega
    rw [if_pos hp, h1, h2]
    push_cast
    ring
  · have hke : Even k := by
      rw [← Nat.not_odd_iff_even]
      exact fun hk' => hp (hpar.2 hk')
    obtain ⟨m, hm⟩ := hke
    have h1 : k / 2 = m := by omega
    have h2 : (k + 1) / 2 = m := by omega
    rw [if_neg hp, h1, h2, add_zero]

/-- The count `τ · n + 1 + ⌊|p|/2⌋` is `3` for the slope `1/1` on the trefoil: the filled manifold
is the Poincaré homology sphere, whose fundamental group, the binary icosahedral group, has the
trivial character and two irreducible characters in `SL₂(ℂ)`. -/
theorem torusKnotFillingTau_count_poincare :
    torusKnotFillingTau 1 1 1 * 1 + 1 + ⌊(|(1 : ℤ)| : ℚ) / 2⌋ = 3 := by
  norm_num [torusKnotFillingTau]

/-- The count `τ · n + 1 + ⌊|p|/2⌋` is `1` for the trivial filling, the 3-sphere. -/
theorem torusKnotFillingTau_count_sphere (n : ℤ) :
    torusKnotFillingTau n 1 0 * n + 1 + ⌊(|(1 : ℤ)| : ℚ) / 2⌋ = 1 := by
  norm_num [torusKnotFillingTau]

end Skein
