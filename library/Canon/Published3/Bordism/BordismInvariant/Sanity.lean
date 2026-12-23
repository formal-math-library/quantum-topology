/-
Tests of the homomorphism of a bordism invariant.
-/
import Canon.Published3.Bordism.BordismInvariant
import Canon.Published3.Bordism.Cobordant.Sanity
import Canon.Lemmas.BordismPresentation.Signature.FourBound.SignatureHom

/-!
# Bordism invariants: tests

A bordism invariant gives one homomorphism with the values of the invariant at the classes of
manifolds, and every homomorphism from the bordism group is given in this way.  The signature gives
homomorphisms to the integers in the dimensions zero and four; the first one is the signed count of
points, an isomorphism.

## Main results

* `Published3.existsUnique_hom_bordismInvariant`: the homomorphism of a bordism invariant is the one
  with the right values at the classes.
* `Published3.signatureHom_bordismClass`: the signature is a homomorphism from `Ω₄` to `ℤ`.
* `Published3.bijective_signedCountHom`: `Ω₀` is the group of integers.
-/

namespace Published3

open BordismB
open BordismPresentation.Signature (signature signature_eq_of_bordism signature_sum)

variable {d : ℕ} {A : Type*} [AddCommGroup A]

section Invariant

variable (f : ClosedOrientedManifold d → A) (hf : ∀ M N, AreCobordant M N → f M = f N)
  (hsum : ∀ M N, f (M.sum N) = f M + f N)

/-- The homomorphism of a bordism invariant sends the class of a manifold to its invariant. -/
theorem bordismInvariantHom_bordismClass (M : ClosedOrientedManifold d) :
    bordismInvariantHom f hf hsum (bordismClass M) = f M :=
  FreeAbelianGroup.lift_apply_of f M

include hf hsum in
/-- The homomorphism of a bordism invariant is the only one with the values of the invariant at the
classes of manifolds. -/
theorem existsUnique_hom_bordismInvariant :
    ∃! φ : BordismGroup d →+ A, ∀ M, φ (bordismClass M) = f M := by
  refine ⟨bordismInvariantHom f hf hsum, bordismInvariantHom_bordismClass f hf hsum, fun φ h => ?_⟩
  ext x
  obtain ⟨M, rfl⟩ := surjective_bordismClass x
  rw [h, bordismInvariantHom_bordismClass]

/-- The homomorphism of a bordism invariant is that of the universal property of the bordism
group. -/
theorem bordismInvariantHom_eq_lift :
    bordismInvariantHom f hf hsum = BordismGroup.lift f hf hsum :=
  rfl

end Invariant

/-- Every homomorphism from the bordism group is that of a bordism invariant. -/
theorem bordismInvariantHom_comp_bordismClass (φ : BordismGroup d →+ A) :
    bordismInvariantHom (fun M => φ (bordismClass M))
      (fun M N h => congrArg φ ((bordismClass_eq_iff M N).2 h))
      (fun M N => by rw [bordismClass_sum, map_add]) = φ := by
  ext x
  obtain ⟨M, rfl⟩ := surjective_bordismClass x
  rw [bordismInvariantHom_bordismClass]

/-- **The signature is a homomorphism from `Ω₄` to the integers**: it is equal on cobordant
4-manifolds and additive under disjoint union, and its value at the class of `M` is the signature
of `M`. -/
theorem signatureHom_bordismClass (M : ClosedOrientedManifold 4) :
    bordismInvariantHom signature (fun _ _ ⟨W⟩ => signature_eq_of_bordism W) signature_sum
      (bordismClass M) = signature M :=
  bordismInvariantHom_bordismClass _ _ _ M

/-- The homomorphism `Ω₀ → ℤ` of the signed count sends the class of the positive point to `1`. -/
theorem signedCountHom_point
    (h : ∀ M N : ClosedOrientedManifold 0, AreCobordant M N → signedCount M = signedCount N)
    (h' : ∀ M N : ClosedOrientedManifold 0, signedCount (M.sum N) = signedCount M + signedCount N) :
    bordismInvariantHom signedCount h h' (bordismClass point) = 1 :=
  (bordismInvariantHom_bordismClass _ _ _ point).trans signedCount_positivePoint

/-- The signed count of points, which is the signature in dimension zero, gives an isomorphism from
`Ω₀` onto the group of integers. -/
theorem bijective_signedCountHom :
    Function.Bijective (bordismInvariantHom signedCount
      (fun M N => (areCobordant_iff_signedCount_eq M N).1) signedCount_disjointUnion) := by
  refine ⟨fun x y h => ?_, fun n => ?_⟩
  · obtain ⟨M, rfl⟩ := surjective_bordismClass x
    obtain ⟨N, rfl⟩ := surjective_bordismClass y
    rw [bordismInvariantHom_bordismClass, bordismInvariantHom_bordismClass] at h
    exact (bordismClass_eq_iff M N).2 ((areCobordant_iff_signedCount_eq M N).2 h)
  · obtain ⟨M, rfl⟩ := signedCount_surjective n
    exact ⟨bordismClass M, bordismInvariantHom_bordismClass _ _ _ M⟩

end Published3
