import Canon.Bordism.SigmaManifold.Sanity
import Canon.Lemmas.Links3.Bordism.ClosedBounded
import Canon.Published3.Bordism.UnionClass

/-!
# Tests for the union of two manifolds along their boundary

Every union of representatives gives the class, which is the value of the universal pairing on the
two basis vectors.  Exchanging the two manifolds reverses the union.  Two discs make a sphere, and
the union with the empty manifold changes nothing, not even the orientation.
-/

namespace Published3.Bordism.UnionClassSanity

open BordismB
open BordismB.SigmaManifoldSanity (ofBordism closedGlue isUnionAlong_closedGlue isUnion_disc_disc)

variable {m : ℕ} {S : ClosedOrientedManifold m}

/-- The union is computed by any representatives and any collars. -/
theorem unionClass_mk {A B : SigmaManifold S} {X : ClosedOrientedManifold (m + 1)}
    (h : A.IsUnion B X) :
    unionClass (SigmaManifold.Class.mk A) (SigmaManifold.Class.mk B) = DiffeoClass.mk X :=
  (A.exists_isUnion B).choose_spec.mk_eq_mk rfl rfl h

/-- The union is the value of the universal pairing on two basis vectors. -/
theorem isUniversalPairing_apply_single
    {f : (SigmaManifold.Class S →₀ ℂ) →ₗ[ℂ]
      (SigmaManifold.Class S →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass (m + 1) →₀ ℂ)}
    (hf : IsUniversalPairing S f) (P Q : SigmaManifold.Class S) :
    f (Finsupp.single P 1) (Finsupp.single Q 1) = Finsupp.single (unionClass P Q) 1 := by
  obtain ⟨A, rfl⟩ : ∃ A, SigmaManifold.Class.mk A = P := Quotient.exists_rep P
  obtain ⟨B, rfl⟩ : ∃ B, SigmaManifold.Class.mk B = Q := Quotient.exists_rep Q
  obtain ⟨X, hX⟩ := A.exists_isUnion B
  rw [unionClass_mk hX, hf A B X hX]

/-- Exchanging the two manifolds reverses the orientation of their union. -/
theorem unionClass_swap (P Q : SigmaManifold.Class S) :
    unionClass Q P = (unionClass P Q).reverse := by
  obtain ⟨A, rfl⟩ : ∃ A, SigmaManifold.Class.mk A = P := Quotient.exists_rep P
  obtain ⟨B, rfl⟩ : ∃ B, SigmaManifold.Class.mk B = Q := Quotient.exists_rep Q
  obtain ⟨X, hX⟩ := A.exists_isUnion B
  rw [unionClass_mk hX, unionClass_mk hX.symm_reverse, DiffeoClass.reverse_mk]

/-- Two discs make a sphere. -/
theorem unionClass_disc_disc :
    unionClass (SigmaManifold.Class.mk (ofBordism disc)) (SigmaManifold.Class.mk (ofBordism disc)) =
      DiffeoClass.mk (ClosedOrientedManifold.sphere 2) := by
  have h : (ofBordism disc).IsUnion (ofBordism disc) (closedGlue disc disc) :=
    ⟨_, _, _, _, isUnionAlong_closedGlue disc disc⟩
  rw [unionClass_mk h, DiffeoClass.mk_eq_mk.2 (isUnion_disc_disc h)]

/-- The union of a closed manifold and the empty manifold is the closed manifold. -/
theorem unionClass_empty (M : ClosedOrientedManifold (m + 1)) :
    unionClass (SigmaManifold.Class.mk (ofClosed M))
      (SigmaManifold.Class.mk (ofClosed (ClosedOrientedManifold.empty (m + 1)))) =
        DiffeoClass.mk M :=
  unionClass_mk (isUnion_ofClosed_empty M)

/-- The order matters: the union of the empty manifold and the projective plane is the projective
plane with the opposite orientation, which is another manifold. -/
theorem unionClass_empty_projectivePlane :
    unionClass (SigmaManifold.Class.mk (ofClosed (ClosedOrientedManifold.empty 4)))
      (SigmaManifold.Class.mk (ofClosed (m := 3) projectivePlane)) ≠
        DiffeoClass.mk projectivePlane := by
  rw [unionClass_swap, unionClass_empty, DiffeoClass.reverse_mk]
  exact mk_projectivePlane_ne_reverse.symm

end Published3.Bordism.UnionClassSanity
