import Canon.Other.Proofs.QuantumGroup.RootDatum

/-!
# The root datum of `sl₂`

The root datum of type `A₁` on the weight lattice of `sl₂`, identified with the integers.
-/

noncomputable section

namespace Canon

/-- The root datum of `sl₂` with the integers as weight lattice: the simple root is `2` and the
simple coroot is the identity.


-/
def sl2RootDatum : RootDatum (CartanDatum.typeA 1) ℤ where
  root _ := 2
  coroot _ := LinearMap.id
  coroot_root i j := by
    rw [Subsingleton.elim j i]
    simp [CartanDatum.typeA, CartanMatrix.A]

end Canon

end
