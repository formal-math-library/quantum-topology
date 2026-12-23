/-
Connected elementary cobordisms of dimension two.
-/
import Canon.Bordism.Category
import Canon.Bordism.Morse
import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Connected elementary cobordisms of dimension two

A Morse function cuts a surface into pieces with one critical point each.  The component of such
a piece that contains the critical point is a connected surface with a Morse function that has a
single critical point: a disc if this point is a minimum or a maximum, and a pair of pants if it
is a saddle.

## Main definition

* `Published2.TwoDimBordism.IsConnectedElementary f`: the morphism `f` is represented by a
  connected surface that has a Morse function with exactly one critical point.
-/

open CategoryTheory BordismB
open scoped Manifold

namespace Published2.TwoDimBordism

/-- A morphism of the oriented bordism category of dimension two, between any two closed oriented
one-manifolds, is a **connected elementary cobordism** if it is the class of a connected surface
`W` on which there is a Morse function with exactly one critical point.  The Morse function is
smooth with values in `[0, 1]`, it takes the value `0` on the incoming boundary only and the value
`1` on the outgoing boundary only, and its critical point is non-degenerate and lies in the
interior of `W`.

See more: kock-frobenius-algebras-2d-tqft-notes p.15
Convention: the condition is put on one surface of the class; every other surface of the class then satisfies it too. -/
def IsConnectedElementary : MorphismProperty (ClosedOrientedManifold 1) := fun M N f =>
  ∃ (W : BordismB M N) (F : AdaptedMorseFunction W), ConnectedSpace W.carrier ∧
    (∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) F.toFun x) ∧ Hom.mk W = f

end Published2.TwoDimBordism
