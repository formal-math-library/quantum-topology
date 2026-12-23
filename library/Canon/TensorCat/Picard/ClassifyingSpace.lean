/-
The classifying space of the Brauer–Picard 3-groupoid at a fusion category, as a pointed space.
-/
import Canon.AlgebraicTopology.BasedRealization
import Canon.TensorCat.Picard.BrauerPicard

/-!
# The classifying space of the Brauer–Picard 3-groupoid at `C`

* `TensorCat.brauerPicardSpace C`: the classifying space `BBrPic(C)`, the realization of
  `TensorCat.brauerPicardSSet C`, based at the vertex of the unit.
-/

noncomputable section

universe w

namespace TensorCat

/-- The classifying space `BBrPic(C)`: the component at `C` of the classifying space of the
Brauer–Picard 3-groupoid, that is, of the one-object 3-groupoid with the invertible `C`-bimodule
categories as 1-morphisms, all their equivalences as 2-morphisms and all isomorphisms of these as
3-morphisms, nothing being truncated. It is the realization of the nerve, based at the vertex
that carries the unit bimodule category `C`.

See more: egno-tensor-categories p.282
Convention: the model is the unnormalised nerve, defined up to homotopy equivalence. -/
def brauerPicardSpace {k : Type w} [Field k] (C : FinTensorCat.{w, w, w + 1} k) :
    PointedTopCat.{w + 2} :=
  SSet.pointedRealization (X := brauerPicardSSet C) (brauerPicardVertex C)

end TensorCat

end
