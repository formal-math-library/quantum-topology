import Mathlib.Data.ZMod.Defs

/-!
# Arcs in a pair of pants

Disjoint arcs in a pair of pants, none of which can be pushed into the boundary, are determined up
to isotopy by the numbers `n 0`, `n 1` and `n 2` of their end points on the three boundary curves.
They form the canonical diagram with these numbers.

## Main definition

* `Published2.PantsDiagram.arcCount n i j`: the number of arcs that join the boundary curves `i` and
  `j`.
-/

namespace Published2.PantsDiagram

/-- The number of arcs that join the boundary curves `i` and `j` of a pair of pants, in the
canonical diagram that has `n i` end points on each boundary curve `i`. If no `n i` is larger than
the sum of the other two, then `(n i + n j - n k) / 2` arcs join `i` and the other curve `j`, where
`k` is the third one, and no arc joins a curve to itself. If `n i` is larger than `n j + n k`, then
`n j` arcs join `i` and `j`, no arc joins `j` and `k`, and `(n i - n j - n k) / 2` arcs join `i` to
itself.

See more: przytycki-sikora-skein-algebras-surfaces p.11
Convention: a diagram exists if the sum of the three numbers is even; otherwise halves are rounded down. -/
def arcCount (n : Fin 3 → ℕ) (i j : Fin 3) : ℕ :=
  let k := -(i + j)
  if i = j then (n i - (n (i + 1) + n (i + 2))) / 2
  else if n j + n k < n i then n j
  else if n i + n k < n j then n i
  else (n i + n j - n k) / 2

end Published2.PantsDiagram
