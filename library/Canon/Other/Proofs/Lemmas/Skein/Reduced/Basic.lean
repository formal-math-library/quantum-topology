import Canon.Other.Proofs.Lemmas.Skein.Stated.Relators
import Canon.Other.Proofs.Skein.Stated.Reduced

/-!
# Classes in the reduced stated skein algebra

The quotient map is surjective, classes depend on the isotopy class only, and the class of the
empty tangle is one.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.ReducedStatedSkeinAlgebra

variable {S : MarkedSurface} {R : Type*} [CommRing R] {u : Rˣ}
  {α β : StatedTangle S.punctured}

variable (S u) in
lemma quotientMap_surjective : Function.Surjective (quotientMap S u) :=
  RingQuot.mkAlgHom_surjective R (badArcRelation S u)

lemma mk_congr (h : α.IsIsotopic β) : mk S u α = mk S u β := by
  have e : freeClass R α = freeClass R β := by
    rw [freeClass, freeClass, show TangleClass.mk α = TangleClass.mk β from Quotient.sound h]
  exact congrArg (quotientMap S u)
    (congrArg (Ideal.Quotient.mk (relatorIdeal
      (isStackClosed_statedRelators S.puncturedOrientation u))) e)

variable (S u) in
lemma mk_empty : mk S u (StatedTangle.empty S.punctured) = 1 := by
  rw [mk, ← map_one (quotientMap S u)]
  rfl

end Canon.Skein.ReducedStatedSkeinAlgebra
