/-
The positive and the negative braid word with given letters.
-/
import Canon.Published3.Braid.Word

/-!
# Positive and negative braid words

A braid is positive if it has an expression with overcrossings only, and negative if it has one with
undercrossings only.  A word in the simple transpositions `s_i` lifts to two such expressions with
the same letters in the same order: one in the generators `σ_i` and one in their inverses.

## Main definitions

* `Published3.positiveBraidWord w`: the word `σ_{i₁} ⋯ σ_{i_d}` for the letters `w = i₁ ⋯ i_d`.
* `Published3.negativeBraidWord w`: the word `σ_{i₁}⁻¹ ⋯ σ_{i_d}⁻¹`.
-/

namespace Published3

variable {n : ℕ}

/-- The **positive braid word** `σ_{i₁} ⋯ σ_{i_d}` with the letters `i₁, …, i_d`. These words are
the expressions with overcrossings only, and the braids with such an expression are the positive
ones. If `s_{i₁} ⋯ s_{i_d}` is a reduced expression of a permutation, the word represents the
positive braid lift of the permutation.

See more: elias-hogancamp-torus-link-homology p.14
See more: birman-brendle-braids-survey p.61
Convention: the letters are counted from zero; any word is lifted, reduced or not. -/
def positiveBraidWord (w : List (Fin (n - 1))) : Braid.Word n :=
  w.map fun i => (i, true)

/-- The **negative braid word** `σ_{i₁}⁻¹ ⋯ σ_{i_d}⁻¹` with the letters `i₁, …, i_d`, in the same
order. These words are the expressions with undercrossings only, and the braids with such an
expression are the negative ones. If `s_{i₁} ⋯ s_{i_d}` is a reduced expression of a permutation,
the word represents the negative braid lift of the permutation.

See more: elias-hogancamp-torus-link-homology p.14
Convention: the letters are counted from zero; any word is lifted, reduced or not. -/
def negativeBraidWord (w : List (Fin (n - 1))) : Braid.Word n :=
  w.map fun i => (i, false)

end Published3
