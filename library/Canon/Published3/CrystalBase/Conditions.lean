/-
The conditions of a crystal base on operators and on weights.
-/
import Canon.Crystal.Lattice

/-!
# The conditions of a crystal base on operators and on weights

Let `V` be a vector space over `ℚ(q)`, `L` a submodule over the ring `A₀` of the rational functions
regular at `q = 0`, and `B` a subset of `L / q L`.  Two of the conditions in Kashiwara's definition
of a crystal base make sense for any operator and any subspaces of `V`; they are stated here on
their own.  The whole definition, for the operators `ẽ_i`, `f̃_i` and the weight spaces of a module
over a quantum group, is `QuantumGroup.IsCrystalBasis`.

## Main definitions

* `Published3.CrystalBase.InducesOnBase L B T`: the operator `T` preserves `L` and induces a map
  from `B` to `B ∪ {0}`.
* `Published3.CrystalBase.IsWeightCompatible L B W`: `L` and `B` are the sums of their parts in the
  subspaces `W ν`.
-/

namespace Published3.CrystalBase

open Crystal
open scoped Pointwise

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V] (L : Submodule regularAtZero V)
variable (B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)))

/-- **The condition on an operator** `T` in the definition of a crystal base `(L, B)`, where it is
asked of all `ẽ_i` and `f̃_i`: `T` maps `L` into itself, and the map that it induces on `L / q L`
sends `B` into `B ∪ {0}`.

See more: kashiwara-saito-geometric-crystal p.4 -/
structure InducesOnBase (T : Module.End (RatFunc ℚ) V) : Prop where
  /-- `T` maps `L` into `L`. -/
  mapsTo : ∀ x ∈ L, T x ∈ L
  /-- The class of `T x` lies in `B ∪ {0}` if that of `x` lies in `B`. -/
  maps_base : ∀ x y : L, (y : V) = T x → Submodule.Quotient.mk x ∈ B →
    Submodule.Quotient.mk y ∈ insert 0 B

/-- **The weight condition** in the definition of a crystal base `(L, B)` of a space with weight
spaces `W ν`: `L` is the direct sum of its parts `L_ν = L ∩ W ν`, and `B` is the union of its parts
`B_ν`, the classes in `B` of the elements of `L_ν`.

See more: kashiwara-saito-geometric-crystal p.4
Convention: that the union is disjoint is not asked; as the sum is direct, two parts have at most the class `0` in common, which no base contains. -/
structure IsWeightCompatible {ω : Type*} (W : ω → Submodule (RatFunc ℚ) V) : Prop where
  /-- The parts `L_ν` are independent. -/
  indep : iSupIndep fun ν => L ⊓ (W ν).restrictScalars regularAtZero
  /-- `L` is the sum of the parts `L_ν`. -/
  iSup_eq : ⨆ ν, L ⊓ (W ν).restrictScalars regularAtZero = L
  /-- Every member of `B` is the class of an element of some `L_ν`. -/
  base : ∀ b ∈ B, ∃ ν, ∃ x : L, (x : V) ∈ W ν ∧ Submodule.Quotient.mk x = b

end Published3.CrystalBase
