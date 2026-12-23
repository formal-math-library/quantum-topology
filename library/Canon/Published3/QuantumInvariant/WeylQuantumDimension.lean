/-
The quantum dimension of a Weyl module at a value of the quantum parameter.
-/
import Canon.QuantumInvariant.WeightForm
import Canon.Tilting.WeylModule
import Mathlib.LinearAlgebra.Trace

/-!
# The quantum dimension of a Weyl module

Let `C` be a Cartan datum of finite type and `ζ` a unit of a commutative ring, the value of the
quantum parameter.  On the Weyl module of a dominant weight at `ζ`, which is free of finite rank,
the element `K_{2ρ}` of the restricted quantum group has a trace, the quantum dimension.

## Main definitions

* `Published3.weylQuantumDim C ζ x`: the quantum dimension of the Weyl module of highest weight
  `x` at `ζ`.
-/

namespace Published3

open QuantumGroup

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The quantum dimension at the value `ζ` of the quantum parameter of the Weyl module of highest
weight `x`: the trace of `K_{2ρ}` on it, where `2ρ` is the sum of the positive roots.

See more: sawin-roots-of-unity p.9
See more: habiro-le-unified-simple-lie p.91
Convention: `ζ` is a unit of any commutative ring; the source's weights are the dominant ones of a datum of finite type, for which the module is free of finite rank; for a module that is not, the value is `0`, as the trace in Mathlib. -/
noncomputable def weylQuantumDim {k : Type*} [CommRing k] (ζ : kˣ) (x : I → ℤ) : k :=
  LinearMap.trace k (Tilting.WeylModule C k ζ x)
    (Tilting.WeylModule.action C k ζ x (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho))

end Published3
