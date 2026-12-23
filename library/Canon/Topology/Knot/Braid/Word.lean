import Canon.Topology.Knot.Braid.Group

namespace BraidGroup

/-- The braid of `B_n` that a word represents. A word is a list of letters; the letter `(i, true)`
stands for the Artin generator `σ_i` and `(i, false)` for its inverse, and the braid of the word
is the product of its letters, taken in order. The length of a word is the length of the list.

Convention: the generators are indexed by `Fin (n - 1)`, from `0`, so the letter `(i, true)` is the source's `σ_{i+1}`; `B_n` is the braid group of the Coxeter matrix of type `A` with `n - 1` generators, which is Artin's presentation.

See more: standard textbooks -/
def ofWord (n : ℕ) (w : List (Fin (n - 1) × Bool)) : BraidGroup n :=
  (w.map fun a => if a.2 then sigma a.1 else (sigma a.1)⁻¹).prod

/-- The word `w'` is a correct output of the shortest word problem for `B_n` on the input word
`w`: it lies in the word class of `w`, that is, the two words represent the same braid, and no
word of that class is shorter than `w'`.

See more: standard textbooks -/
def IsShortestWord (n : ℕ) (w w' : List (Fin (n - 1) × Bool)) : Prop :=
  ofWord n w' = ofWord n w ∧
    ∀ v : List (Fin (n - 1) × Bool), ofWord n v = ofWord n w → w'.length ≤ v.length

end BraidGroup
