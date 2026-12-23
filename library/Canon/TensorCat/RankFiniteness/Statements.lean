/-
Rank-finiteness for modular categories and for braided fusion categories.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Canon.TensorCat.Basic
import Canon.TensorCat.Functor
import Canon.TensorCat.Modular
import Canon.TensorCat.RibbonEquivalence
import Canon.TensorCat.Simples

/-!
# Rank-finiteness

For each rank there are, up to equivalence, only finitely many modular categories over the
complex numbers, and only finitely many braided fusion categories over an algebraically closed
field `k` with `CharZero k`.  Finiteness up to equivalence is phrased by a bound: for some `N`,
among any `N + 1` categories of the kind considered two are equivalent.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- **Rank-finiteness for modular categories** (conjectured by Wang; Rowell–Wang 6.8).  For a
positive integer `n` some bound `N` exists such that whenever `N + 1` modular categories
over `ℂ` are given, each with twist `θ i` and with exactly `n` isomorphism classes of simple
objects, two of them are ribbon equivalent.

Catalogue: qt-thm-wang-s-conjecture
First proved or stated (we believe): Bruillard, Ng, Rowell, Wang (2016), Rank-finiteness for modular categories. -/
theorem rank_finiteness_modular (n : ℕ) (hn : 0 < n) :
    ∃ N : ℕ, ∀ (D : Fin (N + 1) → Type u) [∀ i, Category.{v} (D i)]
      [∀ i, Preadditive (D i)] [∀ i, Linear ℂ (D i)] [∀ i, MonoidalCategory (D i)]
      [∀ i, BraidedCategory (D i)] [∀ i, RightRigidCategory (D i)]
      (θ : ∀ i, 𝟭 (D i) ≅ 𝟭 (D i)),
      (∀ i, IsModular ℂ (θ i)) → (∀ i, rank (D i) = n) →
      ∃ i j, i ≠ j ∧ IsRibbonEquivalent ℂ (θ i) (θ j) :=
  sorry

/-- **Rank-finiteness for braided fusion categories** (Jones–Morrison–Nikshych–Rowell 4.6).
Let `k` be algebraically closed with `CharZero k` and let `r` be a positive integer.  Some bound
`N` exists such that whenever `N + 1` braided fusion categories over `k` are given, each with
exactly `r` isomorphism classes of simple objects, two of them are braided equivalent.

Catalogue: qt-thm-rank-finiteness-for-braided-fusion-categories
First proved or stated (we believe): Jones, Morrison, Nikshych, Rowell (2019), Rank-finiteness for G-crossed braided fusion categories. -/
theorem rank_finiteness_braided (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (r : ℕ)
    (hr : 0 < r) :
    ∃ N : ℕ, ∀ (D : Fin (N + 1) → Type u) [∀ i, Category.{v} (D i)]
      [∀ i, Preadditive (D i)] [∀ i, Linear k (D i)] [∀ i, MonoidalCategory (D i)]
      [∀ i, BraidedCategory (D i)] [∀ i, IsFusion k (D i)],
      (∀ i, rank (D i) = r) →
      ∃ i j, i ≠ j ∧ IsBraidedEquivalent k (D i) (D j) :=
  sorry

end TensorCat
