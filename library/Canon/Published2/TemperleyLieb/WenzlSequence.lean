/-
Wenzl's sequence of idempotents in one Temperley–Lieb algebra.
-/
import Canon.TemperleyLieb.Algebra
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Wenzl's sequence in a Temperley–Lieb algebra

## Main definitions

* `Published2.TemperleyLieb.wenzlSequence k δ n`: the sequence of the Jones–Wenzl idempotents on the
  first `0, 1, 2, …` of `n` strands.
-/

namespace Published2.TemperleyLieb

universe u

/-- **Wenzl's sequence of idempotents** `f₀, f₁, f₂, …` in the Temperley–Lieb algebra on `n`
strands. The element `f_j` is the Jones–Wenzl idempotent on the first `j` strands beside `n - j`
vertical strands. It is given by the recursion `f₀ = f₁ = 1` and
`f_{j+1} = f_j - (Δ_{j-1} / Δ_j) f_j e_j f_j`, where the generator `e_j` joins the strands `j` and
`j + 1`, and `Δ_j` is the value at the loop value `δ` of the `j`-th Chebyshev polynomial: `Δ₀ = 1`,
`Δ₁ = δ` and `Δ_{j+1} = δ Δ_j - Δ_{j-1}`.

See more: standard textbooks
Convention: the source adds a strand at each step, here all `n` strands are present from the start, and the sequence is constant from `f_n` on; the quotient is taken as `0` when `Δ_j` is not a unit; the generator with the index `j` of the docstring is `gen k δ (j - 1)`. -/
noncomputable def wenzlSequence (k : Type u) [CommRing k] (δ : k) (n : ℕ) :
    ℕ → TemperleyLiebB.TL k δ n
  | 0 => 1
  | 1 => 1
  | j + 2 =>
    if h : j + 1 < n then
      wenzlSequence k δ n (j + 1) -
        ((Polynomial.Chebyshev.S k j).eval δ *
            Ring.inverse ((Polynomial.Chebyshev.S k (j + 1)).eval δ)) •
          (wenzlSequence k δ n (j + 1) * TemperleyLiebB.TL.gen k δ j h *
            wenzlSequence k δ n (j + 1))
    else wenzlSequence k δ n (j + 1)

end Published2.TemperleyLieb
