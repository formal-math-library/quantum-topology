import Canon.Published3.Changemaker.StandardBasis
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# How a standard basis is reported

A vector `vᵢ` of the standard basis of a changemaker lattice that is just right is determined by the
index `i` and its norm. So families of standard bases are given by the few vectors that are not just
right, and by the norms of the others, as far as they are not `2`.

## Main definitions

* `Published3.Changemaker.IsReportedBy σ E l`: apart from the indices in `E`, the standard basis is
  just right and has the norms given by the list `l`.
* `Published3.Changemaker.IsGappyWith σ g k j`: the form of the first gappy vector `v_g`.
-/

namespace Published3.Changemaker

variable {n : ℕ}

/-- The vectors `v₁, …, vₙ` of the standard basis of `σ` are **reported by their norms** in the list
`l`, except for those with an index in `E`: they are just right, and the norm of `vᵢ` is the number
that `l` has for the index `i`, or `2` if `l` does not have this index.

See more: greene-lens-space-realization p.28
Convention: an entry of `l` is a pair of an index and a norm. The source lists the norms that are at least `3`; here a norm `2` may be listed too. The first entry of an index counts, entries of indices greater than `n` or in `E` say nothing, so one list reports a family of standard bases up to truncation. -/
def IsReportedBy (σ : Fin (n + 1) → ℤ) (E : Finset (Fin (n + 1))) (l : List (ℕ × ℕ)) : Prop :=
  ∀ i, i ≠ 0 → i ∉ E → IsJustRight σ i ∧
    standardVector σ i ⬝ᵥ standardVector σ i = ((l.lookup (i : ℕ)).getD 2 : ℕ)

/-- The vector `v_g` of the standard basis of `σ` is `-e_g + e_{g-1} + ⋯ + e_j + e_k`, for the two
indices `k` and `j` with `k + 1 < j < g`, so that it is gappy with the only gappy index `k`.

See more: greene-lens-space-realization p.32 -/
structure IsGappyWith (σ : Fin (n + 1) → ℤ) (g : Fin (n + 1)) (k j : ℕ) : Prop where
  /-- There is a gap after `k`. -/
  lt_left : k + 1 < j
  /-- The index `j` is smaller than `g`. -/
  lt_right : j < g
  /-- The coefficients of `v_g`. -/
  standardVector_apply (i : Fin (n + 1)) : standardVector σ g i =
    if i = g then -1 else if (i : ℕ) = k ∨ j ≤ i ∧ i < g then 1 else 0

end Published3.Changemaker
