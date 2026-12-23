import Canon.Tangle.Higher.Evaluation
import Canon.TangleGeneral.Assembly.Proofs.Monoidal
import Canon.TangleGeneral.Assembly.Proofs.Targets

/-!
# The pointed form in one dimension

What is proved by induction on the dimension, with the codimension fixed, is the pointed form over
the common targets of the two forms of the tangle hypothesis.  It gives both forms in the same
dimension.

## Main definitions

* `TangleGeneral.EvOriginEquivalence k n`: the pointed form for every target in one dimension.

## Main results

* `TangleGeneral.EvOriginEquivalence.evalAt_point`, `TangleGeneral.EvOriginEquivalence.evOrigin`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherTangle

noncomputable section

namespace TangleGeneral

/-- **The pointed form in dimension `n` and codimension `k`**: for every target and every object,
evaluation at the origin is a weak equivalence from the pointed maps out of the framed tangles to
the endomorphisms of the object in dimension `k`. -/
def EvOriginEquivalence (k n : ℕ) : Prop :=
  ∀ C : NUpleSimplicialSpace.{0} (k + n), IsTangleTarget k C → ∀ x : C.Obj,
    IsWeakEquivalence (evOrigin k n C x)

/-- The monoidal form in one dimension follows from the pointed one. -/
theorem EvOriginEquivalence.evalAt_point {k n : ℕ} (h : EvOriginEquivalence k n)
    {X : NUpleSimplicialSpace.{0} (k + n)} (hX : IsKMonoidal k 0 X) (hd : AdmitsAdjoints k X)
    (ha : ∀ j : ℕ, k < j → j < k + n → AdmitsAdjoints j X) (x : X.Obj) :
    IsWeakEquivalence (pointedMapSpace.evalAt (Tang.empty 0 k n) X x
      (op fun i : Fin (k + n) => if (i : ℕ) < k then ⦋1⦌ else ⦋0⦌) (Tang.point 0 k n)) :=
  isWeakEquivalence_evalAt_point_of_evOrigin hX x
    (h X (isTangleTarget_of_isKMonoidal hX hd ha) x)

/-- The pointed form for complete targets with adjoints follows. -/
theorem EvOriginEquivalence.evOrigin {k n : ℕ} (h : EvOriginEquivalence k n)
    {C : NUpleSimplicialSpace.{0} (k + n)} (hC : IsCompleteNFoldSegal C) (hA : HasAdjoints C)
    (x : C.Obj) : IsWeakEquivalence (evOrigin k n C x) :=
  h C (isTangleTarget_of_isCompleteNFoldSegal hC hA) x

end TangleGeneral
