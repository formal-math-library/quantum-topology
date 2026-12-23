import Canon.Other.Proofs.Manifold.GluedTriangulation
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Order.Interval.Finset.Nat

/-!
# Admissible colourings of triangulations

Colours at level `r` are the integers `0, …, r - 2`; a colouring of a triangulation assigns a
colour to every edge, and is admissible when the colours around every face of every tetrahedron
form an admissible triple.
-/

namespace Canon

/-- A triple of colours is admissible at level `r`: colours at most `r - 2`, triangle
inequalities, even sum, sum at most `2 (r - 2)`.


-/
def IsAdmissibleTriple (r i j k : ℕ) : Prop :=
  (i ≤ r - 2 ∧ j ≤ r - 2 ∧ k ≤ r - 2) ∧ (k ≤ i + j ∧ i ≤ j + k ∧ j ≤ k + i) ∧
    Even (i + j + k) ∧ i + j + k ≤ 2 * (r - 2)

/-- A six-tuple of colours is admissible at level `r`: the triples `(i,j,k)`, `(j,l,n)`,
`(i,m,n)` and `(k,l,m)` are admissible.

-/
def IsAdmissibleSextuple (r i j k l m n : ℕ) : Prop :=
  IsAdmissibleTriple r i j k ∧ IsAdmissibleTriple r j l n ∧ IsAdmissibleTriple r i m n ∧
    IsAdmissibleTriple r k l m

namespace GluedTriangulation

variable {M : Type*} [TopologicalSpace M] (T : GluedTriangulation M)

/-- A colouring of the edges is admissible at level `r` when the six colours on each tetrahedron
are: with the vertices numbered `0, 1, 2, 3` these are listed as the colours of the edges
`01, 02, 12, 23, 13, 03`, so that the triples are the four faces.

-/
def IsAdmissibleColoring (r : ℕ) (c : T.Edge → ℕ) : Prop :=
  (∀ e, c e ≤ r - 2) ∧ ∀ t, IsAdmissibleSextuple r (c (T.edge t 0 1)) (c (T.edge t 0 2))
    (c (T.edge t 1 2)) (c (T.edge t 2 3)) (c (T.edge t 1 3)) (c (T.edge t 0 3))

open Classical in
/-- The finite set `A_r` of admissible colourings at level `r`.

-/
noncomputable def admissibleColorings (r : ℕ) : Finset (T.Edge → ℕ) :=
  (Fintype.piFinset fun _ => Finset.Iic (r - 2)).filter (T.IsAdmissibleColoring r)

open Classical in
/-- The finite set `A'_r` of `SO(3)`-admissible colourings at level `r`: the admissible colourings
all of whose colours are even.


-/
noncomputable def so3AdmissibleColorings (r : ℕ) : Finset (T.Edge → ℕ) :=
  (T.admissibleColorings r).filter fun c => ∀ e, Even (c e)

end GluedTriangulation

end Canon
