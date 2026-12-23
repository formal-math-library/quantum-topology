import Canon.Other.Proofs.QuantumGroup.WeylCharacter
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Data.ZMod.Basic

/-!
# The representation ring of SL(n)

Dominant weights of `SL(n)`, their restriction to the centre, and the representation ring as the
ring of Weyl invariants in the group ring of the weight lattice of type `A (n - 1)`.

## Main definitions

* `Canon.DominantWeightSL n`, `Canon.centralWeight n l`;
* `Canon.representationRingSL n`.
-/

noncomputable section

namespace Canon

/-- The dominant weights of `SL(n)`, written in fundamental weights.


-/
abbrev DominantWeightSL (n : ℕ) : Type :=
  { l : Fin (n - 1) → ℤ // (CartanDatum.typeA (n - 1)).weightLattice.IsDominant l }

/-- The restriction of a weight of `SL(n)` to the centre `ℤ/n`: the class of `∑ (i + 1) lᵢ`, so
that the `i`th fundamental weight restricts to `i`.


-/
def centralWeight (n : ℕ) (l : Fin (n - 1) → ℤ) : Multiplicative (ZMod n) :=
  Multiplicative.ofAdd ((∑ i : Fin (n - 1), ((i : ℕ) + 1 : ℤ) * l i : ℤ) : ZMod n)

open CartanDatum in
/-- The representation ring of `SL(n)`: the elements of the group ring of the weight lattice of
type `A (n - 1)` that are fixed by the Weyl group, a representation being recorded by its
character.


-/
def representationRingSL (n : ℕ) : Subring (AddMonoidAlgebra ℤ (Fin (n - 1) → ℤ)) :=
  ⨅ w : (typeA (n - 1)).weightLattice.weylGroup,
    RingHom.eqLocus (AddMonoidAlgebra.mapDomainRingHom ℤ w.1.toAddMonoidHom) (RingHom.id _)

open CartanDatum in
theorem mem_representationRingSL {n : ℕ} {f : AddMonoidAlgebra ℤ (Fin (n - 1) → ℤ)} :
    f ∈ representationRingSL n ↔ ∀ w ∈ (typeA (n - 1)).weightLattice.weylGroup,
      AddMonoidAlgebra.mapDomainRingHom ℤ w.toAddMonoidHom f = f := by
  simp only [representationRingSL, Subring.mem_iInf, Subtype.forall]
  rfl

end Canon

end
