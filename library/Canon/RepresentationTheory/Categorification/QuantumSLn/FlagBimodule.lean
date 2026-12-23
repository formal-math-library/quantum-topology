import Canon.AlgebraicGeometry.FlagVariety.PartialFlagCohomology
import Mathlib.Algebra.BigOperators.Fin

open MvPolynomial

noncomputable section

namespace NStepFlag

variable {r : ℕ}

/-- The canonical generator of `H_{k^{+i}}` with label `o`. `none` is `ξ_i`, the Chern class of
the line bundle `F_{k_i+1}/F_{k_i}`. `some (j, α)` is `p₂* x(+ik)_{i+1,α}` when `j` is the
source's block `i + 1` (our `i.succ`), and `p₁* x(k)_{j,α}` for every other block `j`. The
latter covers `x(k)_{i,α}` and the identified `x(k)_{j,α} = x(+ik)_{j,α}`, `j ≠ i, i + 1`.
Here `H_{k^{+i}}` is the `(H_{+ik}, H_k)`-bimodule `twoStep (1, i) (some k)`, with
`p₂* = (twoStep (1, i) (some k)).2.1` and `p₁* = (twoStep (1, i) (some k)).2.2`.
See more: Khovanov–Lauda III, Definition 5.2.
Catalogue: qt-def-canonical-generators-of-h-k-i. -/
def canonicalGen (k : DimSeq r) (i : Fin r) :
    Option (Fin (r + 1) × ℕ) → (twoStep (1, i) (some k)).1
  | none => xi k i
  | some (j, α) =>
    if j = i.succ then (twoStep (1, i) (some k)).2.1 (gen _ j α)
    else (twoStep (1, i) (some k)).2.2 (gen k j α)

/-- The labels of the canonical generators of `H_{k^{+i}}`. They are `ξ_i` (`none`) and
`(j, α)` with `0 < α ≤ k_j - k_{j-1}` for a block `j` of `k` other than the source's `i + 1`.
For that block (the block `i + 1` of `+ik`), the range is `0 < α ≤ k_{i+1} - k_i - 1`.
See more: Khovanov–Lauda III, Definition 5.2.
Catalogue: qt-def-canonical-generators-of-h-k-i. -/
def canonicalIndex (k : DimSeq r) (i : Fin r) : Set (Option (Fin (r + 1) × ℕ)) :=
  {o | ∀ j α, o = some (j, α) → 0 < α ∧ α ≤ blockSize k j - if j = i.succ then 1 else 0}

/-- The canonical generators of `H_{k^{+i}}`, a multiplicative generating set: `ξ_i`,
`x(k)_{i,α}` (`0 < α ≤ k_i - k_{i-1}`), `x(+ik)_{i+1,α}` (`0 < α ≤ k_{i+1} - k_i - 1`), and
`x(k)_{j,α} = x(+ik)_{j,α}` (`j ≠ i, i + 1`, `0 < α ≤ k_j - k_{j-1}`), as elements of
`H_{k^{+i}}`.
See more: Khovanov–Lauda III, Definition 5.2.
Catalogue: qt-def-canonical-generators-of-h-k-i. -/
def canonicalGenerators (k : DimSeq r) (i : Fin r) : Set (twoStep (1, i) (some k)).1 :=
  canonicalGen k i '' canonicalIndex k i

/-- The correspondence `Y ⊆ X(n) × X(s_i n)` for a composition `n = (n₁, …, n_{r+1})` of `N`:
pairs of flags `(L₀, …, L_{r+1})` and `(L₀, …, L_{i-1}, L'_i, L_{i+1}, …, L_{r+1})` that
coincide except at the `i`-th term. There `L_i` and `L'_i` are in general position,
`L_i ∩ L'_i = L_{i-1}`. Here `i : Fin r` is the source's `i + 1`, so `L_i` is the term
`i.succ.castSucc`.
See more: Khovanov, A functor-valued invariant of tangles, §6.5, unnumbered, p. 732.
Catalogue: qt-def-the-correspondence-y-between-x-n-and-x-s-i-n. -/
def swapCorrespondence (N : ℕ) (n : Fin (r + 1) → ℕ) (i : Fin r) :
    Set (Component N (Fin.partialSum n) × Component N (Fin.partialSum (Fin.swapAdjacent n i))) :=
  {p | (∀ j, j ≠ i.succ.castSucc → (p.1.1 j).1 = (p.2.1 j).1) ∧
    (p.1.1 i.succ.castSucc).1 ⊓ (p.2.1 i.succ.castSucc).1 = (p.1.1 i.castSucc.castSucc).1}

end NStepFlag
