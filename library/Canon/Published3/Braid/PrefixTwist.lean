/-
The full twist of the first strands, and its action on the tensor powers of an object.
-/
import Canon.BraidRep.Basic
import Canon.Published3.Braid.JucysMurphy

/-!
# The full twist of the first strands

In the full twist of `m` strands every strand runs once around every other one. On a tensor power of
an object of a braided monoidal category the full twist of the first `m` strands acts by the
braiding on the first `m` factors.

## Main definitions

* `Published3.Braid.prefixTwist n m`: the full twist of the first `m` of `n` strands.
* `Published3.Braid.prefixTwistAut X n m`: its action on the `n`-th tensor power of `X`.
-/

namespace Published3.Braid

open _root_.Braid

/-- The **full twist of the first `m` strands** in the braid group on `n` strands: the product of
the Young–Jucys–Murphy braids of the strands `0, …, m - 1`, in which one strand after the other runs
once around all the strands before it. The other strands stay where they are. For `m = n` it is the
full twist `Δ²`, the square of Garside's half twist.

Original citation: Garside, The braid group and other groups.
See more: standard notion (Francis and Jones, On the square root of the centre of the Hecke algebra of type A,
arXiv:0705.1567, §2, eq. (2.1) and the paragraph before (after Garside, 1969); Birman and Brendle,
Braids: a survey, arXiv:math/0409205)
Convention: for `m > n` it is the full twist of all the strands. -/
def prefixTwist (n m : ℕ) : BraidGroup n :=
  (((List.finRange n).take m).map jucysMurphy).prod

open CategoryTheory BraidRep

/-- The action of the full twist of the first `m` strands on the `n`-th tensor power of an object
`X` of a braided monoidal category. It is made of double crossings, the squares of the braiding of
`X` with itself, of the first `m` factors, and it is the identity on the other factors.

Original citation: Garside, The braid group and other groups; Turaev, Quantum Invariants of Knots and 3-Manifolds.
See more: standard notion (Bruguières, Double braidings, twists and tangle invariants, arXiv:math/0407217,
Section 2 (after Garside, 1969))
Convention: the tensor power is bracketed to the right and ends in the unit; for `m > n` all the factors are twisted. -/
def prefixTwistAut {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] (X : C)
    (n m : ℕ) : Aut (tensorPow X n) :=
  rep X n (prefixTwist n m)

end Published3.Braid
