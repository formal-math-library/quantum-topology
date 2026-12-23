/-
The closed manifold made of two manifolds with the same boundary.
-/
import Canon.Lemmas.UniversalPairing.WellDefined

/-!
# The union of two manifolds along their boundary

Two compact oriented manifolds whose boundaries are identified with `S` make up a closed oriented
manifold, the second one with its orientation reversed.  Up to diffeomorphism it depends only on the
classes of the two, and it is the value of the universal pairing on these two basis vectors.

## Main definitions

* `Published3.Bordism.unionClass P Q`: the diffeomorphism class of this closed manifold.
-/

namespace Published3.Bordism

open BordismB

/-- The diffeomorphism class of the closed manifold `AB` which is glued along `S` from an
`S`-manifold `A` of the class `P` and an `S`-manifold `B` of the class `Q` with the opposite
orientation.

See more: cfw-positivity-universal-pairing p.8
Convention: any dimension; the manifold is given up to orientation-preserving diffeomorphism, as the smooth structure along `S` depends on collars. -/
noncomputable def unionClass {m : ℕ} {S : ClosedOrientedManifold m} (P Q : SigmaManifold.Class S) :
    DiffeoClass (m + 1) :=
  Quotient.liftOn₂ P Q (fun A B => DiffeoClass.mk (A.exists_isUnion B).choose)
    fun A B A' B' hA hB => (A.exists_isUnion B).choose_spec.mk_eq_mk
      (Quotient.sound hA) (Quotient.sound hB) (A'.exists_isUnion B').choose_spec

end Published3.Bordism
