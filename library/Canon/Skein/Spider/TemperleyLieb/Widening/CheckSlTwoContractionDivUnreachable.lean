import Canon.Skein.Spider.TemperleyLieb
import Mathlib.Algebra.CharZero.Defs

namespace SpiderTemperleyLiebFallback

/-- For a field `F` of characteristic `0` and every `k ≤ n` (that is, `k ∈ Finset.range (n + 1)`,
the range of the sum defining `σ_n`), the binomial coefficient `C(n, k)` is nonzero in `F`: it is
a positive integer and `ℕ → F` is injective. So each coefficient `(−1)^{n−k} / C(n, k)` of
`slTwoContraction F n` is a genuine division and no summand is dropped.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §2, p. 2 (the source works in
characteristic 0).
Catalogue: qt-def-induced-contraction-n-on-v-n. -/
theorem slTwoContraction_div_unreachable (F : Type*) [Field F] [CharZero F] (n : ℕ) :
    ∀ k ∈ Finset.range (n + 1), (n.choose k : F) ≠ 0 := by
  intro k hk
  exact Nat.cast_ne_zero.2 (Nat.choose_pos (Finset.mem_range_succ_iff.1 hk)).ne'

end SpiderTemperleyLiebFallback
