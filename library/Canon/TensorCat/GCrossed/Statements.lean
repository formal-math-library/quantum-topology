/-
Rank-finiteness for braided G-crossed fusion categories.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Canon.TensorCat.Basic
import Canon.TensorCat.GCrossed
import Canon.TensorCat.Simples

/-!
# Rank-finiteness for braided G-crossed fusion categories

For a finite group `G` and each rank there are, up to equivalence, only finitely many braided
`G`-crossed fusion categories over an algebraically closed field `k` with `CharZero k`.
Finiteness up to equivalence is phrased by a bound: for some `N`, among any `N + 1` braided
`G`-crossed fusion categories of the given rank two are equivalent.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w w' v u

/-- **Rank-finiteness for braided G-crossed fusion categories**
(Jones–Morrison–Nikshych–Rowell 4.7).  Let `k` be algebraically closed with `CharZero k`, let
`G` be a finite group and `r` a positive integer.  Some bound `N` exists such that whenever
`N + 1` fusion categories over `k` are given, each with a braided `G`-crossed structure and
with exactly `r` isomorphism classes of simple objects, two of them are equivalent as
braided `G`-crossed categories.

Catalogue: qt-thm-rank-finiteness-for-g-crossed-braided-fusion-categories
First proved or stated (we believe): Jones, Morrison, Nikshych, Rowell (2019), Rank-finiteness for G-crossed braided fusion categories. -/
theorem rank_finiteness_gCrossed (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (G : Type w') [Group G] [Finite G] (r : ℕ) (hr : 1 ≤ r) :
    ∃ N : ℕ, ∀ (C : Fin (N + 1) → Type u) [∀ i, Category.{v} (C i)]
      [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] [∀ i, MonoidalCategory (C i)]
      [∀ i, IsFusion k (C i)] (S : ∀ i, BraidedGCrossed k G (C i)),
      (∀ i, rank (C i) = r) →
      ∃ i j, i ≠ j ∧ (S i).IsEquivalent (S j) :=
  sorry

end TensorCat
