import Canon.Hecke.BraidHom
import Canon.Hecke.JonesWenzl

/-!
# Jucys–Murphy elements of the Hecke algebras of type `A`

The Hecke algebra of type `A` on `n` strands has one Jucys–Murphy element, also called Murphy
operator, for each strand. It is a sum over the transpositions that exchange this strand with a
strand before it. The Jucys–Murphy elements commute with each other.

## Main definitions

* `Published.Hecke.jucysMurphy a b j`: the Jucys–Murphy element of the strand `j` in the Hecke algebra
  with the quadratic relation `T ^ 2 = a T + b`.
-/

noncomputable section

namespace Published.Hecke

/-- The *Jucys–Murphy element*, or *Murphy operator*, of the strand `j` in the Hecke algebra on `n`
strands with the quadratic relation `T ^ 2 = a T + b`, for an invertible `b`: the sum of the elements
`b ^ (i - j) T_{(i j)}` over all strands `i < j`. Here `T_{(i j)}` is the class of the positive braid
of the transposition of `i` and `j`, the product of the generators along a shortest word for it. For
`T ^ 2 = z T + 1` the element is just the sum of these positive braids.

See more: aiston-morton-idempotents-hecke p.22
Convention: strands are numbered from 0, and the first one has the element 0. The source's algebra `H_n(1, z)` has `a = z` and `b = 1`, where all weights are 1; for other `b` the weights are those of Dipper and James, who take `a = q - 1` and `b = q`. -/
def jucysMurphy {R : Type*} [CommRing R] (a b : R) [Invertible b] {n : ℕ} (j : Fin n) :
    HeckeAlgebraB R a b n :=
  ∑ i ∈ Finset.Iio j, ⅟b ^ (j - i : ℕ) •
    HeckeAlgebraB.braidHom a b n (Hecke.positivePermBraid (Equiv.swap i j))

end Published.Hecke
