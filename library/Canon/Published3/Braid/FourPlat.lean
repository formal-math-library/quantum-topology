/-
The four-strand braids of the 4-plats.
-/
import Mathlib.Data.Int.Order.Basic

/-!
# The braid words of 4-plats

The plat closure of a braid on four strands is a 4-plat, a two-bridge link.  Conway's normal form
writes every two-bridge link as the 4-plat of a braid in which bands of twists of the two middle
strands alternate with bands of twists of the first two strands; the numbers of half twists are the
entries of a continued fraction.

## Main definitions

* `Published3.fourPlatWord a`: the braid word with the bands `a_1, a_2, …, a_m`.
-/

namespace Published3

/-- The **braid word of the 4-plat** with the coefficients `a_1, a_2, …, a_m`, Conway's normal form
of a two-bridge link: the word `σ_2^{a_1} σ_1^{-a_2} σ_2^{a_3} σ_1^{-a_4} ⋯` on four strands.

Original citation: Burde, Zieschang, Knots.
See more: standard notion (Kwon, On the HOMFLY polynomial of 4-plat presentations of knots, arXiv:1309.5052,
§1, Theorem 1 and after)
Convention: a letter is the number of a generator, counted from `0`, with `true` for the generator and `false` for its inverse; the coefficients may be any integers, where the normal form has an odd number of positive ones. -/
def fourPlatWord : List ℤ → List (Fin 3 × Bool)
  | [] => []
  | [a] => List.replicate a.natAbs (1, decide (0 ≤ a))
  | a :: b :: l => List.replicate a.natAbs (1, decide (0 ≤ a)) ++
      List.replicate b.natAbs (0, decide (b ≤ 0)) ++ fourPlatWord l

end Published3
