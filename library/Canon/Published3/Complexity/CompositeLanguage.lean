/-
The language of composite numbers.
-/
import Mathlib.Computability.Language
import Mathlib.Data.Nat.Bits

/-!
# The language of composite numbers

The decision problem "is the given positive integer composite?" as a formal language over the
alphabet `{0, 1}`: its words are the binary numerals of the composite numbers.

## Main definitions

* `Published3.compositeLanguage`: the language of composite numbers.
-/

namespace Published3

/-- The language of composite numbers: the words over `{0, 1}` that are the binary numeral
`Nat.bits n` of a number `n` which is the product of two integers greater than one. The numeral
of `n` lists its binary digits from the lowest to the highest and has no superfluous zero, so
each composite number has exactly one word in the language.

See more: shoup-computational-intro p.329
See more: lackenby-algorithms-3-manifold-theory p.4
Convention: binary numerals are written with the least significant digit first. -/
def compositeLanguage : Language Bool :=
  Nat.bits '' {n | ∃ a b, 1 < a ∧ 1 < b ∧ a * b = n}

end Published3
