import Canon.RepresentationTheory.QuantumGroup.Habiro.TwistElement
import Canon.Lemmas.QuantumSl2.HabiroPSeparated

namespace QuantumSl2

open Polynomial

variable {𝕜 : Type*} [Field 𝕜]

/-- Helper lemma: the exponent `n(n+3)/2`, taken in `ℕ`, is exact, since `n(n+3)` is even; so the
natural number `n(n+3)/2` used by `twistElement` is the print's `(1/2)n(n+3)`.
See more: habiro-unified-wrt, §9.1, unnumbered. -/
theorem two_mul_twistExponent (n : ℕ) : 2 * (n * (n + 3) / 2) = n * (n + 3) := by
  have h : n * (n + 3) = n * (n + 1) + 2 * n := by ring
  rw [h]
  exact Nat.two_mul_div_two_of_even ((Nat.even_mul_succ_self n).add (even_two_mul n))

/-- Helper lemma: the sum in `P̂` of a series `Σ_n a_n` with `a_n ∈ P_n` has, in `P/P_k`, the class
of every partial sum `Σ_{n<N} a_n` with `N ≥ k`, not only of the one cut at `k`.
See more: habiro-unified-wrt, §9.1, unnumbered. -/
theorem pCompletionSum_apply_eq_of_le (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (a : ℕ → 𝕜[X])
    (ha : ∀ n, a n ∈ pFiltration v n) {k N : ℕ} (hkN : k ≤ N) (x : pSubalgebra v hv)
    (hx : (x : 𝕜[X]) = ∑ n ∈ Finset.range N, a n) :
    (pCompletionSum v hv a ha).1 k = Ideal.Quotient.mk (pIdeal v hv k) x := by
  show Ideal.Quotient.mk (pIdeal v hv k) _ = _
  rw [Ideal.Quotient.eq]
  show ∑ n ∈ Finset.range k, a n - (x : 𝕜[X]) ∈ pFiltration v k
  rw [hx, ← Finset.sum_range_add_sum_Ico _ hkN, sub_add_cancel_left]
  exact neg_mem (Submodule.sum_mem _ fun n hn =>
    pFiltration_antitone v (Finset.mem_Ico.1 hn).1 (ha n))

/-- Helper lemma: if `v` is not a root of unity, then `{n}! = {n}{n-1}⋯{1}` is nonzero for every
`n`, where `{i} = v^i - v^{-i}`; this is the print's standing situation over `ℚ(v)`.
See more: habiro-unified-wrt, §8.1, unnumbered. -/
theorem balancedFallingProd_self_ne_zero (v : 𝕜ˣ) (hv : ∀ m : ℕ, 0 < m → (v : 𝕜) ^ m ≠ 1)
    (n : ℕ) : balancedFallingProd v n n ≠ 0 := by
  rw [balancedFallingProd, Finset.prod_ne_zero_iff]
  intro j hj
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (n : ℤ) - j = i := ⟨n - j, by
    have := Finset.mem_range.1 hj
    push_cast [this.le]
    ring⟩
  have hi0 : 0 < i := by
    have := Finset.mem_range.1 hj
    omega
  rw [hi, balancedNum, sub_ne_zero]
  intro h
  have hu : v ^ (i : ℤ) = v ^ (-(i : ℤ)) := Units.ext h
  have h2 : v ^ (2 * i) = 1 := by
    have : v ^ ((i : ℤ) + i) = 1 := by
      rw [zpow_add]
      nth_rw 1 [hu]
      rw [← zpow_add, neg_add_cancel, zpow_zero]
    rw [← this, ← zpow_natCast]
    congr 1
    push_cast
    ring
  exact hv (2 * i) (by omega) (by rw [← Units.val_pow_eq_pow_val, h2, Units.val_one])

/-- The value of `ω± = twistElement v hv (±1)`. Habiro gives `ω±` as a series in the `P'_n`,
with `P'_n = P_n/{n}!`. For `v` not a root of unity, if `P'` is any family with
`{n}! · P'_n = P_n` (the print's quotient, which is then unique), then for every `k` the image of
`twistElement v hv s` in `P/P_k` is the class of the printed partial sum
`Σ_{n<N} sⁿ v^{s·n(n+3)/2} P'_n`, for any cut-off `N ≥ k`.
See more: habiro-unified-wrt, §9.1, unnumbered. -/
theorem twistElement_apply_eq_printed_sum (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v)
    (s : ℤˣ) (P' : ℕ → 𝕜[X]) (hP' : ∀ n : ℕ, C (balancedFallingProd v n n) * P' n = habiroP v n)
    {k N : ℕ} (hkN : k ≤ N) (x : pSubalgebra v hv)
    (hx : (x : 𝕜[X]) = ∑ n ∈ Finset.range N,
      C (((s : ℤ) : 𝕜) ^ n * (v : 𝕜) ^ ((s : ℤ) * ((n * (n + 3) / 2 : ℕ) : ℤ))) * P' n) :
    (twistElement v hv s).1 k = Ideal.Quotient.mk (pIdeal v hv k) x := by
  have hP : ∀ n, P' n = habiroPPrime v n := fun n => by
    rw [habiroPPrime, ← hP' n, ← mul_assoc, ← C_mul,
      inv_mul_cancel₀ (balancedFallingProd_self_ne_zero v
        (fun m hm => val_pow_ne_one v hv hm.ne') n), C_1, one_mul]
  simp only [hP] at hx
  exact pCompletionSum_apply_eq_of_le v hv _ _ hkN x hx

/-- Helper lemma: if `v^m = 1` with `m > 0` (a root of unity), then `{m} = v^m - v^{-m} = 0`, so
`{m}! = 0`.
See more: habiro-unified-wrt, §2.1, unnumbered. -/
theorem balancedFallingProd_self_eq_zero_of_pow_eq_one (v : 𝕜ˣ) {m : ℕ} (hm : 0 < m)
    (hvm : (v : 𝕜) ^ m = 1) : balancedFallingProd v m m = 0 := by
  have hu : v ^ m = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hvm, Units.val_one])
  rw [balancedFallingProd]
  refine Finset.prod_eq_zero (Finset.mem_range.2 hm) ?_
  rw [Nat.cast_zero, sub_zero, balancedNum, zpow_neg, zpow_natCast, hu, inv_one, sub_self]

/-- Helper lemma: the print's domain, both ways: every `{n}! = {n}{n-1}⋯{1}` is nonzero if and only
if `v` is not a root of unity.
See more: habiro-unified-wrt, §8.1, unnumbered. -/
theorem balancedFallingProd_self_ne_zero_forall_iff (v : 𝕜ˣ) :
    (∀ n : ℕ, balancedFallingProd v n n ≠ 0) ↔ ∀ m : ℕ, 0 < m → (v : 𝕜) ^ m ≠ 1 :=
  ⟨fun h m hm hvm => h m (balancedFallingProd_self_eq_zero_of_pow_eq_one v hm hvm),
    balancedFallingProd_self_ne_zero v⟩

end QuantumSl2
