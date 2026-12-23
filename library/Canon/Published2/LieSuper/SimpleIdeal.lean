/-
Simple ideals of Lie superalgebras.
-/
import Canon.Lemmas.Links2.LieSuper.Ideal

/-!
# Simple ideals

A graded ideal of a Lie superalgebra is a Lie superalgebra itself, and it is called simple when
this Lie superalgebra is simple.

## Main definitions

* `Published2.LieSuper.IsSimpleIdeal g I`: the submodule `I` is a simple ideal of `g`.
-/

namespace Published2.LieSuper

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- A submodule `I` of a Lie superalgebra `g` is a **simple ideal** if it is a graded ideal of `g`
which, with the bracket of `g`, is a simple Lie superalgebra: the bracket is not identically zero
on `I`, and zero and `I` are the only graded submodules `J` of `I` with `[x, y] ∈ J` for all
`x ∈ I` and `y ∈ J`.

See more: standard textbooks -/
def IsSimpleIdeal (g : LieSuperalgebraB R L) (I : Submodule R L) : Prop :=
  ∃ h : g.IsIdeal I, (ofIdeal g h).IsSimple

end Published2.LieSuper
