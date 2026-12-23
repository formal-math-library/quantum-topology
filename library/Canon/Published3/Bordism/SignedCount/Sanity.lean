/-
Tests of the signed count of the points of a closed oriented manifold of dimension zero.
-/
import Canon.Bordism.Witnesses.SignedCount
import Canon.Bordism.Witnesses.SignedCountInvariant
import Canon.Published3.Bordism.SignedCount

/-!
# The signed count: tests

The positive point counts `1`, the negative point `-1` and the sphere `S⁰`, the boundary of an
interval, `0`.  The count is additive and changes its sign with the orientation.  Two closed
oriented manifolds of dimension zero have the same count exactly when there is an oriented bordism
between them, and every integer is a count: this is the isomorphism `Ω₀ = ℤ`.

## Main results

* `Published3.signedCount_eq_card_sub_card`: the count is the number of positive points minus the
  number of negative points.
* `Published3.nonempty_bordism_iff_signedCount_eq`: two manifolds are cobordant exactly when their
  counts agree.
-/

namespace Published3

open BordismB

/-- The sign is the one which the lemmas on bordisms of dimension one use. -/
theorem pointSign_eq_witness : pointSign = BordismB.pointSign :=
  rfl

/-- The signed count is the one which the lemmas on bordisms of dimension one use. -/
theorem signedCount_eq_witness : signedCount = BordismB.signedCount :=
  rfl

/-- The sign of a point is `1` or `-1`. -/
theorem pointSign_eq_one_or_neg_one (M : ClosedOrientedManifold 0) (x : M.carrier) :
    pointSign M x = 1 ∨ pointSign M x = -1 :=
  pointSign_eq_one_or M x

/-- The positive point is positive. -/
theorem pointSign_positivePoint : ∀ x : point.carrier, pointSign point x = 1 :=
  pointSign_point

/-- The sign of a point changes when the orientation is reversed. -/
theorem pointSign_reverse (M : ClosedOrientedManifold 0) (x : M.carrier) :
    pointSign M.reverse x = -pointSign M x :=
  pointSign_neg M x

/-- The positive point counts `1`. -/
theorem signedCount_positivePoint : signedCount point = 1 :=
  signedCount_point

/-- The negative point counts `-1`. -/
theorem signedCount_negativePoint : signedCount point.reverse = -1 :=
  signedCount_negPoint

/-- The empty manifold counts `0`. -/
theorem signedCount_empty : signedCount (ClosedOrientedManifold.empty 0) = 0 :=
  signedCount_of_isEmpty _

/-- The manifold of `k` positive points counts `k`. -/
theorem signedCount_natPoints (k : ℕ) : signedCount (positivePoints k) = k :=
  signedCount_positivePoints k

/-- The sphere `S⁰`, oriented as the boundary of the disc, has a positive and a negative point, and
counts `0`. -/
theorem signedCount_zeroSphere : signedCount (unitSphere 0) = 0 :=
  signedCount_unitSphere_zero

/-- The signed count of a disjoint union is the sum of the signed counts. -/
theorem signedCount_disjointUnion (M N : ClosedOrientedManifold 0) :
    signedCount (M.sum N) = signedCount M + signedCount N :=
  signedCount_sum M N

/-- The signed count changes its sign when the orientation is reversed. -/
theorem signedCount_reverse (M : ClosedOrientedManifold 0) :
    signedCount M.reverse = -signedCount M :=
  signedCount_neg M

/-- A closed oriented manifold of dimension zero has finitely many points, and its signed count is
the number of positive points minus the number of negative points. -/
theorem signedCount_eq_card_sub_card (M : ClosedOrientedManifold 0) : Finite M.carrier ∧
    signedCount M = (Nat.card {x : M.carrier // pointSign M x = 1} : ℤ) -
      Nat.card {x : M.carrier // pointSign M x = -1} := by
  refine ⟨Manifold.finite_of_chartedSpace_euclidean_zero _,
    (signedCount_eq_natCard_sub_natCard M).trans ?_⟩
  have h : ∀ x : M.carrier, ¬ BordismB.pointSign M x = 1 ↔ pointSign M x = -1 := fun x => by
    rcases pointSign_eq_one_or_neg_one M x with hx | hx
    · simp [hx, ← pointSign_eq_witness]
    · simp [hx, ← pointSign_eq_witness]
  rw [Nat.card_congr (Equiv.subtypeEquivRight h)]
  rfl

/-- Two closed oriented manifolds of dimension zero are cobordant exactly when their signed counts
agree. -/
theorem nonempty_bordism_iff_signedCount_eq (M N : ClosedOrientedManifold 0) :
    Nonempty (BordismB M N) ↔ signedCount M = signedCount N :=
  ⟨fun ⟨W⟩ => signedCount_eq_of_bordism W, nonempty_bordism_of_signedCount_eq⟩

/-- Every integer is the signed count of a closed oriented manifold of dimension zero. -/
theorem signedCount_surjective : Function.Surjective signedCount :=
  exists_signedCount_eq

end Published3
