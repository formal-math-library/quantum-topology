import Mathlib.LinearAlgebra.Basis.Flag
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The big Bruhat cell of a crossing

The matrix of a crossing whose strands have the labels `i` and `j` has the size `i + j`. It lies in
the big Bruhat cell, if it takes the span of the first `j` coordinate vectors to a complement of the
span of the first `i` ones.

## Main definitions

* `WebsterWilliamson.bigCell i j A`: the big Bruhat cell.
-/

open Matrix

namespace WebsterWilliamson

/-- The big Bruhat cell `U` of the general linear group of rank `i + j`: the invertible matrices `g`
for which `V i` and `g (V j)` are complements. Here `V i` is the span of the first `i` coordinate
vectors. Over a field this means that `V i` and `g (V j)` meet in zero.

See more: webster-williamson-geometric-construction-colored p.15 -/
def bigCell (i j : ℕ) (A : Type) [CommRing A] : Set (GL (Fin (i + j)) A) :=
  let V := (Pi.basisFun A (Fin (i + j))).flag
  {g | IsCompl (V ⟨i, by lia⟩) ((V ⟨j, by lia⟩).map (toLin' g.1))}

end WebsterWilliamson
