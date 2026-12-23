import Canon.RepresentationTheory.QuantumGroup.Habiro.PCompletion

noncomputable section

open Polynomial

namespace QuantumSl2

variable {𝕜 : Type*} [Field 𝕜]

/-- The sum in `P̂` of a series `Σ_n a_n` of polynomials with `a_n ∈ P_n` for every `n`: the
family whose `k`-th entry is the class in `P/P_k` of the partial sum `Σ_{n<k} a_n ∈ P`. (Habiro
writes the elements of `P̂` as such sums, `x = Σ_k x_k P̃_k'`; the series of `ω±` is one of them.)
The condition `a_n ∈ P_n` (not just `a_n ∈ P`) is what makes the family compatible: the entries
for `j ≤ k` differ by `Σ_{j ≤ n < k} a_n ∈ P_j`. Any partial sum `Σ_{n<N} a_n` with `N ≥ k`
has the same class in `P/P_k`, so the choice of cut-off `n < k` is immaterial.
See more: habiro-unified-wrt, §9.1, unnumbered.
Catalogue: qt-def-ribbon-twist-element. -/
def pCompletionSum (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (a : ℕ → 𝕜[X])
    (ha : ∀ n, a n ∈ pFiltration v n) : pCompletion v hv where
  val k := Ideal.Quotient.mk (pIdeal v hv k) ⟨∑ n ∈ Finset.range k, a n,
    Submodule.sum_mem _ fun n _ => pFiltration_le_pSubmodule v n (ha n)⟩
  property j k h := by
    refine Ideal.Quotient.eq.2 ?_
    show ∑ n ∈ Finset.range k, a n - ∑ n ∈ Finset.range j, a n ∈ pFiltration v j
    rw [← Finset.sum_range_add_sum_Ico _ h, add_sub_cancel_left]
    exact Submodule.sum_mem _ fun n hn =>
      pFiltration_antitone v (Finset.mem_Ico.1 hn).1 (ha n)

/-- Habiro's twist element `ω_s = Σ_{n ≥ 0} sⁿ v^{s·n(n+3)/2} P_n' ∈ P̂` for a sign `s = ±1`:
`ω₊ = twistElement v 1` and `ω₋ = twistElement v (-1)` (Habiro's `ω` is `ω₊`). The exponent
`n(n+3)/2` is a natural number (`n(n+3)` is even). The `n`-th term lies in `P_n` since
`v^{s·n(n+3)/2} P_n' = v^{s·n(n+3)/2 + n(n-1)/2} P̃_n'` and the exponent is `n(n+1)` for `s = 1`
and `-2n` for `s = -1`, an even integer: in the basis `P̃_n'` of `P`,
`ω₊ = Σ_n q^{n(n+1)/2} P̃_n'` and `ω₋ = Σ_n (-1)ⁿ q^{-n} P̃_n'`, with `q = v²`.
The hypothesis `hv` (`v` is not a root of unity) is Habiro's setting, where `v` is an
indeterminate: it makes `P̂` a ring (see `pCompletion`) and every `{n}!` nonzero.
See more: habiro-unified-wrt, §9.1, unnumbered.
Catalogue: qt-def-ribbon-twist-element. -/
def twistElement (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (s : ℤˣ) : pCompletion v hv :=
  pCompletionSum v hv (fun n => C (((s : ℤ) : 𝕜) ^ n *
      (v : 𝕜) ^ ((s : ℤ) * ((n * (n + 3) / 2 : ℕ) : ℤ))) * habiroPPrime v n) fun n => by
    have hb : n * (n + 3) / 2 = n * (n - 1) / 2 + 2 * n := by
      rcases n with _ | m
      · rfl
      · rw [Nat.add_sub_cancel, show (m + 1) * (m + 1 + 3) = (m + 1) * m + 2 * (2 * (m + 1)) by
          ring, Nat.add_mul_div_left _ _ two_pos]
    have hvn : (v : 𝕜) ^ ((s : ℤ) * ((n * (n + 3) / 2 : ℕ) : ℤ)) * (v : 𝕜) ^ (n * (n - 1) / 2) ∈
        qLaurentSubalgebra v := by
      have hq : (v : 𝕜) ^ 2 ∈ qLaurentSubalgebra v := Algebra.subset_adjoin (Set.mem_insert _ _)
      have hq' : ((v : 𝕜) ^ 2)⁻¹ ∈ qLaurentSubalgebra v :=
        Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
      rcases Int.units_eq_one_or s with rfl | rfl
      · rw [Units.val_one, one_mul, zpow_natCast, ← pow_add, hb,
          show n * (n - 1) / 2 + 2 * n + n * (n - 1) / 2 = 2 * (n * (n - 1) / 2 + n) by ring,
          pow_mul]
        exact pow_mem hq _
      · rw [Units.val_neg, Units.val_one, neg_one_mul, zpow_neg, zpow_natCast, hb, pow_add,
          mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ v.ne_zero), one_mul,
          pow_mul, ← inv_pow]
        exact pow_mem hq' _
    have hc := mul_mem (pow_mem (Subalgebra.intCast_mem (qLaurentSubalgebra v) (s : ℤ)) n) hvn
    have hP : habiroPPrime v n = C ((v : 𝕜) ^ (n * (n - 1) / 2)) * habiroPTilde v n := by
      rw [habiroPTilde, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (pow_ne_zero _ v.ne_zero), C_1,
        one_mul]
    rw [hP, ← mul_assoc, ← C_mul, mul_assoc, ← smul_eq_C_mul]
    exact Submodule.smul_mem (pFiltration v n) (⟨_, hc⟩ : qLaurentSubalgebra v)
      (Submodule.subset_span (R := qLaurentSubalgebra v) (s := habiroPTilde v '' Set.Ici n)
        ⟨n, Set.self_mem_Ici, rfl⟩)

end QuantumSl2

end
