/-
Reduced words of permutations in the transpositions of neighbours.
-/
import Canon.Braid.Perm

/-!
# Reduced words in the symmetric group

A word in the transpositions `s_i = (i, i + 1)` is a reduced word of a permutation when it writes
that permutation and no shorter word does. The words are those of the Artin generators, and the
permutation of a word is the one of its positive braid.

## Main definitions

* `StandardForms.JimboHecke.IsReducedWord π w`: the word `w` is a reduced word of `π`.
-/

namespace StandardForms.JimboHecke

/-- The word `w = [i_1, …, i_l]` is a reduced word of the permutation `π` of `k` points:
`π = s_(i_1) ⋯ s_(i_l)`, where `s_i` is the transposition of `i` and `i + 1` and the product is
the composition of maps, and no word with product `π` has fewer letters, so `l` is the length of
`π`.

See more: standard textbooks
Convention: points and letters are numbered from `0`, and `s_i` is written as the permutation of the Artin generator `σ i`. -/
def IsReducedWord {k : ℕ} (π : Equiv.Perm (Fin k)) (w : List (Fin (k - 1))) : Prop :=
  Braid.BraidGroup.toPerm k (w.map Braid.BraidGroup.σ).prod = π ∧
    ∀ v : List (Fin (k - 1)),
      Braid.BraidGroup.toPerm k (v.map Braid.BraidGroup.σ).prod = π → w.length ≤ v.length

end StandardForms.JimboHecke
