/-
Tests of the relation of being cobordant and of the class of a manifold.
-/
import Canon.Bordism.PositivePoint.Sanity
import Canon.Lemmas.Bordism.BordismGroup
import Canon.Published3.Bordism.Cobordant
import Canon.Published3.Bordism.SignedCount.Sanity

/-!
# Cobordant manifolds: tests

Being cobordant is an equivalence relation, and two closed oriented manifolds have the same class in
`Ω_d` exactly when they are cobordant; every element of `Ω_d` is a class.  In dimension zero two
manifolds are cobordant exactly when they have the same signed count of points.

## Main results

* `Published3.equivalence_areCobordant`: being cobordant is an equivalence relation.
* `Published3.bordismClass_eq_iff`: manifolds with the same class are those which are cobordant.
* `Published3.surjective_bordismClass`: every element of the bordism group is a class.
-/

namespace Published3

open BordismB

variable {d : ℕ}

/-- Being cobordant is an equivalence relation. -/
theorem equivalence_areCobordant : Equivalence (AreCobordant (d := d)) :=
  ⟨nonempty_bordism_refl, nonempty_bordism_symm, nonempty_bordism_trans⟩

/-- The positive point is cobordant to itself. -/
theorem areCobordant_point : AreCobordant point point :=
  nonempty_bordism_refl point

/-- The positive point is not cobordant to the negative point. -/
theorem not_areCobordant_point_reverse : ¬ AreCobordant point point.reverse :=
  not_nonempty_iff.2 isEmpty_bordism_point_reverse

/-- The positive point is not the boundary of a compact oriented manifold. -/
theorem not_areCobordant_point_empty : ¬ AreCobordant point (ClosedOrientedManifold.empty 0) :=
  not_nonempty_iff.2 isEmpty_bordism_point_empty

/-- Closed oriented manifolds of dimension zero are cobordant exactly when they have the same signed
count. -/
theorem areCobordant_iff_signedCount_eq (M N : ClosedOrientedManifold 0) :
    AreCobordant M N ↔ signedCount M = signedCount N :=
  nonempty_bordism_iff_signedCount_eq M N

/-- Two manifolds have the same class exactly when they are cobordant. -/
theorem bordismClass_eq_iff (M N : ClosedOrientedManifold d) :
    bordismClass M = bordismClass N ↔ AreCobordant M N :=
  BordismGroup.mk_eq_mk_iff

/-- Every element of the bordism group is the class of a manifold. -/
theorem surjective_bordismClass : Function.Surjective (bordismClass (d := d)) := fun x =>
  (BordismGroup.exists_eq_mk x).imp fun _ h => h.symm

/-- The class of a disjoint union is the sum of the classes. -/
theorem bordismClass_sum (M N : ClosedOrientedManifold d) :
    bordismClass (M.sum N) = bordismClass M + bordismClass N :=
  BordismGroup.mk_sum M N

/-- The class of the empty manifold is zero. -/
theorem bordismClass_empty : bordismClass (ClosedOrientedManifold.empty d) = 0 :=
  BordismGroup.mk_empty d

/-- The class of the manifold with the opposite orientation is the opposite class. -/
theorem bordismClass_reverse (M : ClosedOrientedManifold d) :
    bordismClass M.reverse = -bordismClass M :=
  BordismGroup.mk_reverse M

/-- The class of the positive point is the generator of this name in the presentation of the
group. -/
theorem bordismClass_point : bordismClass point = QuotientAddGroup.mk (FreeAbelianGroup.of point) :=
  rfl

end Published3
