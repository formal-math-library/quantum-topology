/-
The vectors of a Weyl module given by the divided powers of a generator.
-/
import Canon.Tilting.WeylModule

/-!
# Divided powers on the highest weight vector of a Weyl module

The divided powers `F_i^(j)` of one generator of the restricted quantum group move the highest
weight vector of a Weyl module through the weights `x, x - α_i, x - 2 α_i, …`. For the quantum group
of rank one they give the standard basis of the Weyl module.

* `Published3.QuantumGroup.weylDividedVector C B ζ x i j`: the vector `F_i^(j) v`.
-/

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

/-- The vector **`F_i^(j) v`** of the Weyl module of highest weight `x` of the restricted quantum
group at a unit `ζ` of a commutative ring `B`: the image of the highest weight vector `v` under the
divided power `F_i^(j)` of the generator `F_i`. In rank one the vectors
`v, F v, F^(2) v, …, F^(n) v` are the standard basis of the Weyl module of highest weight `n`.

See more: standard notion (Lusztig, Quantum groups at roots of 1) -/
def weylDividedVector {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ) (x : I → ℤ)
    (i : I) (j : ℕ) : Tilting.WeylModule C B ζ x :=
  RestrictedUq.F (RootDatum.rootLattice C) B ζ i j • Tilting.WeylModule.highestWeightVector C B ζ x

end Published3.QuantumGroup

end
