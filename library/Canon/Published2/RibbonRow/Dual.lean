import Mathlib.Data.List.Defs

/-!
# The dual of a row of signed colours

The objects of the category of coloured ribbon graphs in the strip are the finite rows of signed
colours `(X, ε)`.  A ribbon graph from the row `v` to the row `w` gives, after a rotation of the
strip by `π`, a ribbon graph from the dual of `w` to the dual of `v`.
-/

namespace Published2.RibbonRow

variable {C : Type*}

/-- The **dual** of a row of signed colours: the dual of `((X₁, ε₁), …, (Xₙ, εₙ))` is
`((Xₙ, -εₙ), …, (X₁, -ε₁))`.  The sign `+` is written as `true` and the sign `-` as `false`.

See more: geer-patureau-virelizier-traces-ideals p.11 -/
def dual (w : List (C × Bool)) : List (C × Bool) :=
  (w.map fun x => (x.1, !x.2)).reverse

end Published2.RibbonRow
