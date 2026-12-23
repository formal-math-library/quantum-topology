/-
Statements on Jones–Wenzl idempotents: the absorbing property of the elements given by Wenzl's
recursion, uniqueness of internal clasps, and existence at the loop values `2 cos (π / m)`.
-/
import Canon.TemperleyLieb.JonesWenzl
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace TemperleyLiebB

universe u

/-- **Defining property of the Jones–Wenzl idempotent** (Costantino–Lê, Proposition 3.7). Let
`δ` be an element of a commutative ring `k` such that `Δ 0, …, Δ (n - 1)` are invertible, where
`Δ j` is the value at `δ` of the `j`-th Chebyshev polynomial `S` (for `δ = -[2]` these are, up to
sign, the quantum integers `[1], …, [n]`). Then the `n`-th element of Wenzl's recursion has
coefficient `1` at the identity diagram, its products with any `x`, on either side, are the
coefficient of the identity diagram in `x` times itself, so it is annihilated on either side by
every basis diagram other than the identity, and it is an idempotent.

Catalogue: qt-prop-defining-property-of-the-jones-wenzl-idempotent-absorbing-un
First proved or stated (we believe): Wenzl (1987), On sequences of projections. -/
theorem jonesWenzl_absorbing {k : Type u} [CommRing k] (δ : k) (n : ℕ)
    (hΔ : ∀ j : ℕ, j < n → IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) :
    TL.eps k δ n (jonesWenzl k δ n) = 1 ∧
      (∀ x : TL k δ n, jonesWenzl k δ n * x = TL.eps k δ n x • jonesWenzl k δ n ∧
        x * jonesWenzl k δ n = TL.eps k δ n x • jonesWenzl k δ n) ∧
      (∀ D : Diagram n n, TL.basis k δ n D ≠ 1 →
        jonesWenzl k δ n * TL.basis k δ n D = 0 ∧ TL.basis k δ n D * jonesWenzl k δ n = 0) ∧
      jonesWenzl k δ n * jonesWenzl k δ n = jonesWenzl k δ n := sorry

/-- **Uniqueness of the internal clasp** (Kuperberg, Spiders for rank 2 Lie algebras, p. 8). An
internal clasp `P` of size `n` absorbs every element on the right and on the left, up to the
coefficient of the identity diagram; it also annihilates every other basis diagram from the
left; it is the only internal clasp of size `n`, it is a Jones–Wenzl idempotent, and it is an
idempotent.

Catalogue: qt-prop-uniqueness-of-the-jones-wenzl-idempotent
First proved or stated (we believe): Jones (1983), Index for subfactors [idempotent introduced]; Wenzl (1987), On sequences of projections [recursive construction]. -/
theorem isInternalClasp_absorbing_unique {k : Type u} [CommRing k] (δ : k) (n : ℕ)
    (P : TL k δ n) (hP : IsInternalClasp P) :
    (∀ x : TL k δ n, P * x = TL.eps k δ n x • P) ∧
      ((∀ D : Diagram n n, TL.basis k δ n D ≠ 1 → TL.basis k δ n D * P = 0) ∧
        ∀ x : TL k δ n, x * P = TL.eps k δ n x • P) ∧
      ((∀ P' : TL k δ n, IsInternalClasp P' → P' = P) ∧ IsJonesWenzlIdempotent P) ∧
      P * P = P := sorry

/-- **Existence of the Jones–Wenzl idempotents at `δ = 2 cos (π / m)`** (Wenzl). For `m ≥ 2`
and `n < m`, the complex Temperley–Lieb algebra on `n` strands with loop value
`2 cos (π / m)` has exactly one Jones–Wenzl idempotent.

Catalogue: qt-thm-newst-132
First proved or stated (we believe): Wenzl (1987), On sequences of projections. -/
theorem existsUnique_isJonesWenzlIdempotent (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hn : n < m) :
    ∃! f : TL ℂ ((2 * Real.cos (Real.pi / m) : ℝ) : ℂ) n, IsJonesWenzlIdempotent f := sorry

end TemperleyLiebB
