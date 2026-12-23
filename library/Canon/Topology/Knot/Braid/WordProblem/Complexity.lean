import Canon.Computability.RandomAccessMachine
import Canon.Topology.Knot.Braid.Garside

namespace BraidGroup

/-- The RAM input format of a braid index `n` and a word `W` in the Artin generators: the cells
`n, |W|, c_1, …, c_{|W|}`, where the letter `(i, true) = σ_i` is written `i + 1` and the letter
`(i, false) = σ_i⁻¹` is written `-(i + 1)`.
The letters are the Artin generators only, with `i` counted from 0, so the absolute value of a
letter cell is the printed subscript among `σ_1, …, σ_{n−1}` (p. 2); the source's other
generators `a_ts`, which include the Artin generators as a subset (p. 2), have no code here.
At `n = 0` and `n = 1` the letter type is `Fin 0`, the only word is `[]` and the cells are
`[n, 0]`; `n = 0` is included, its only word being empty and representing `1`.
See more: Birman–Ko–Lee, their paper on band generators of braid groups,
§4, prose (p. 25).
Catalogue: qt-con-ram-input-format-for-artin-braid-words. -/
def encodeArtinWord (n : ℕ) (w : List (Fin (n - 1) × Bool)) : List ℤ :=
  (n : ℤ) :: (w.length : ℤ) ::
    w.map fun a => if a.2 then ((a.1 : ℕ) : ℤ) + 1 else -(((a.1 : ℕ) : ℤ) + 1)

end BraidGroup

namespace Computability

namespace RAM.Algorithm

/-- The magnitude clause of a braid word algorithm: there are `a, b, c` such that on every
encoded input `(n, W)`, every number stored after `s` executed instructions has absolute value at
most `a (n + |W| + s)^b + c`. The bound is in the braid index itself, not in the number of input
cells (as in `RAM.Algorithm.MagnitudeBounded`), since the cell holding `n` is arbitrarily large.
Not claimed: this clause is not a sentence of Birman–Ko–Lee; it is the library's addition, and
the `See more:` lines locate the complexity claim and the machine model it completes.
The word size `O(log (n + |W| + s))` is the library's asymptotic rendering of the source's
assumption that the braid index `n` fits in a single computer word; the source assumes this only
for `n`. The clause holds exactly when every stored number has bit length
`O(log (n + |W| + s))`
(`Computability.RAM.Algorithm.magnitudeBoundedOnArtinWords_iff_exists_bitLength_le`); every encoded
input meets it at `s = 0` (`Computability.RAM.Algorithm.magnitudeBound_at_zero`), and it is
satisfiable (`Computability.RAM.Algorithm.exists_magnitudeBoundedOnArtinWords`).
The source's braid groups start at `n = 1` (p. 1); `n = 0` is included here, its only word
being empty.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§1, prose (p. 2).
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§4, prose (p. 25).
Catalogue: qt-def-ram-algorithm-for-the-braid-word-problem-within-a-time-bound. -/
def MagnitudeBoundedOnArtinWords (A : RAM.Algorithm) : Prop :=
  ∃ a b c : ℕ, ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (s : ℕ) (q : RAM.State),
    RAM.exec A.program s
        (RAM.initState (BraidGroup.encodeArtinWord n w)) =
      some q →
      ∀ i, |q.mem i| ≤ ((a * (n + w.length + s) ^ b + c : ℕ) : ℤ)

end RAM.Algorithm

end Computability
