/-
The isomorphism between the Khovanov homologies of two codes of one link diagram.
-/
import Canon.Lemmas.Links.Khovanov.Relabelling

/-!
# Khovanov homology does not depend on the order of the crossings

Two codes of one diagram, which may number its crossings in different orders, have isomorphic
Khovanov complexes (`Published.Khovanov.relabelChains`).  This file defines the isomorphism that
they induce on the homology of the Khovanov bracket in every height and degree.

## Main definition

* `Published.Khovanov.relabelHomology R h i j`: the isomorphism between the homologies in height
  `i` and degree `j`.
-/

namespace Published.Khovanov

open Diagram KhovanovB

universe u

variable {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}

/-- The isomorphism between the homologies of the Khovanov brackets of two codes `D` and `D'` of
one diagram, in height `i` and degree `j`, for a relabelling from `D` to `D'`.  It is induced by the
isomorphism `relabelChains R h` of the complexes: the class of a cycle `z` goes to the class of the
cycle `relabelChains R h z`.

See more: aps-categorification-kauffman-bracket p.7
See more: aps-categorification-kauffman-bracket p.13
Convention: the order of the crossings is part of the code of a diagram, so two orders of the crossings are two codes that differ by a relabelling; the homology is that of the bracket, before the shifts by the numbers of positive and negative crossings. -/
def relabelHomology (R : Type u) [CommRing R] (h : D.IsIsoVia D' e r) (i j : ℤ) :
    bracketHomology R D i j ≃ₗ[R] bracketHomology R D' i j :=
  Submodule.Quotient.equiv _ _ (relabelCycles R h i j) (map_relabelCycles R h i j)

end Published.Khovanov
