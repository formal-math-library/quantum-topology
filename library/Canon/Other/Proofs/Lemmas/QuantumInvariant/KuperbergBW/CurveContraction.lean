import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.CrossingData
import Canon.Other.Proofs.QuantumInvariant.Kuperberg.Invariant

/-!
# Kuperberg's contraction of lists of crossings

The lists and signs of the crossings of two families of circles give a contraction for an
involutory Hopf algebra. The families may have different sizes: this allows redundant circles,
as in the diagram of a triangulation.

## Main definitions

* `circleContraction`: `kuperbergContraction` for families of any sizes.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Canon.Kuperberg

universe u v

variable (k : Type u) [Field k] (H : Type v) [Ring H] [HopfAlgebra k H]

/-- The contraction of the tensors of all circles, for `g` upper and `g'` lower circles. -/
def circleContraction {ι : Type*} [Fintype ι] (b : Basis ι k H) {g g' n : ℕ}
    (upper : Fin g → List (Fin n)) (lower : Fin g' → List (Fin n))
    (isPositive : Fin n → Bool) : k :=
  ∑ f : Fin n → ι,
    (∏ i, regularTrace k H
        (((upper i).map fun p => signedElement k H (isPositive p) (b (f p))).prod)) *
      ∏ j, regularTrace k (DualHopf k H)
        (((lower j).map fun p => DualHopf.toDual.symm (b.coord (f p))).prod)

end Canon.Kuperberg

end
