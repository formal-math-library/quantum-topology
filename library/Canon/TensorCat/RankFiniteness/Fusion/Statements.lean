/-
Rank-finiteness for fusion categories over the complex numbers.
-/
import Mathlib.Analysis.Complex.Basic
import Canon.TensorCat.Basic
import Canon.TensorCat.Functor
import Canon.TensorCat.GCrossed
import Canon.TensorCat.PivotalStructure
import Canon.TensorCat.Simples

/-!
# Rank-finiteness for fusion categories

The rank of a fusion category is the number of isomorphism classes of its simple objects. The
conjecture that there are, up to tensor equivalence, only finitely many fusion categories over
`ℂ` of each rank, and the known cases: rank at most two, pivotal categories of rank three,
braided and braided `G`-crossed categories of any rank.

Finiteness up to equivalence is phrased by a bound: for some `N`, among any `N + 1` categories
of the kind considered two are equivalent. As equivalence of categories is an equivalence
relation, this says that there are at most `N` classes.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- **Rank-finiteness conjecture for fusion categories** (asked by Ostrik). For each positive
integer `n` some bound `N` exists such that whenever `N + 1` fusion categories over `ℂ` are
given, each with exactly `n` isomorphism classes of simple objects, two of them are tensor
equivalent. No pivotal or braided structure is assumed.

Catalogue: qt-thm-w-rank-finiteness-conjecture-for-fusion-categories
First proved or stated (we believe): Ostrik (2002), Fusion categories of rank 2. -/
theorem rank_finiteness_fusion (n : ℕ) (hn : 0 < n) :
    ∃ N : ℕ, ∀ (C : Fin (N + 1) → Type u) [∀ i, Category.{v} (C i)]
      [∀ i, Preadditive (C i)] [∀ i, Linear ℂ (C i)] [∀ i, MonoidalCategory (C i)]
      [∀ i, IsFusion ℂ (C i)],
      (∀ i, rank (C i) = n) →
      ∃ i j, i ≠ j ∧ IsTensorEquivalent ℂ (C i) (C j) :=
  sorry

/-- **Finiteness of fusion categories of rank at most two** (Ostrik). For `r = 1` and for
`r = 2` some bound `N` exists such that whenever `N + 1` fusion categories over `ℂ` are given,
each with exactly `r` isomorphism classes of simple objects, two of them are tensor equivalent.

Catalogue: qt-thm-w-finiteness-of-fusion-categories-of-rank-at-most
First proved or stated (we believe): Ostrik (2002), Fusion categories of rank 2. -/
theorem rank_finiteness_fusion_of_rank_le_two (r : ℕ) (hr : r = 1 ∨ r = 2) :
    ∃ N : ℕ, ∀ (C : Fin (N + 1) → Type u) [∀ i, Category.{v} (C i)]
      [∀ i, Preadditive (C i)] [∀ i, Linear ℂ (C i)] [∀ i, MonoidalCategory (C i)]
      [∀ i, IsFusion ℂ (C i)],
      (∀ i, rank (C i) = r) →
      ∃ i j, i ≠ j ∧ IsTensorEquivalent ℂ (C i) (C j) :=
  sorry

/-- **Finiteness of pivotal fusion categories of rank three** (Ostrik). Some bound `N` exists
such that whenever `N + 1` fusion categories over `ℂ` are given, each of which has exactly
three isomorphism classes of simple objects and admits a pivotal structure, two of them are
tensor equivalent. The pivotal structures are not part of what is classified.

Catalogue: qt-thm-w-finiteness-of-pivotal-rank-three-fusion-categori
First proved or stated (we believe): Ostrik (2013), Pivotal fusion categories of rank 3. -/
theorem rank_finiteness_pivotal_rank_three :
    ∃ N : ℕ, ∀ (C : Fin (N + 1) → Type u) [∀ i, Category.{v} (C i)]
      [∀ i, Preadditive (C i)] [∀ i, Linear ℂ (C i)] [∀ i, MonoidalCategory (C i)]
      [∀ i, RightRigidCategory (C i)] [∀ i, IsFusion ℂ (C i)],
      (∀ i, Nonempty (PivotalStructure (C i))) → (∀ i, rank (C i) = 3) →
      ∃ i j, i ≠ j ∧ IsTensorEquivalent ℂ (C i) (C j) :=
  sorry

/-- **Rank-finiteness for braided and for braided `G`-crossed fusion categories over `ℂ`**
(Jones–Morrison–Nikshych–Rowell 4.6 and 4.7). For each positive integer `n`:

* some bound `N` exists such that among any `N + 1` braided fusion categories over `ℂ` of rank
  `n` two are braided equivalent;
* for each finite group `G` some bound `N` exists such that among any `N + 1` braided
  `G`-crossed fusion categories over `ℂ` of rank `n` two are equivalent as braided `G`-crossed
  categories; the grading need not be faithful and all simple objects count.

Catalogue: qt-thm-w-rank-finiteness-for-braided-and-g-crossed-braide
First proved or stated (we believe): Jones, Morrison, Nikshych, Rowell (2019), Rank-finiteness for G-crossed braided fusion categories. -/
theorem rank_finiteness_braided_and_gCrossed (n : ℕ) (hn : 0 < n) :
    (∃ N : ℕ, ∀ (C : Fin (N + 1) → Type u) [∀ i, Category.{v} (C i)]
      [∀ i, Preadditive (C i)] [∀ i, Linear ℂ (C i)] [∀ i, MonoidalCategory (C i)]
      [∀ i, BraidedCategory (C i)] [∀ i, IsFusion ℂ (C i)],
      (∀ i, rank (C i) = n) →
      ∃ i j, i ≠ j ∧ IsBraidedEquivalent ℂ (C i) (C j)) ∧
    ∀ (G : Type w) [Group G] [Finite G],
      ∃ N : ℕ, ∀ (C : Fin (N + 1) → Type u) [∀ i, Category.{v} (C i)]
        [∀ i, Preadditive (C i)] [∀ i, Linear ℂ (C i)] [∀ i, MonoidalCategory (C i)]
        [∀ i, IsFusion ℂ (C i)] (S : ∀ i, BraidedGCrossed ℂ G (C i)),
        (∀ i, rank (C i) = n) →
        ∃ i j, i ≠ j ∧ (S i).IsEquivalent (S j) :=
  sorry

end TensorCat
