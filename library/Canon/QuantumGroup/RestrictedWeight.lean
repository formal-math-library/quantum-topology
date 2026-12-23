/-
Weight spaces and type 1 representations of the restricted quantum group at a value of the
parameter.
-/
import Canon.QuantumGroup.Restricted
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Order.CompleteLattice.Basic

/-!
# Weight spaces at a value of the parameter

Let `U` be the restricted quantum group of the root lattice datum of a Cartan datum `C`, at a
unit `ζ` of a commutative ring `B`, and let `ρ` be a representation of `U` on a `B`-module `V`.
Weights are integer vectors `x : I → ℤ`, read in fundamental weight coordinates:
`x i = ⟨x, α_i^∨⟩`.  Write `ζ_i = ζ ^ d i`.

On a vector of weight `x` the element `K_i` acts as `ζ_i ^ x i` and Lusztig's binomial element
`[K_i; 0 choose t]` acts as the Gaussian binomial coefficient `[x i choose t]` at `ζ_i`.  When
`ζ` is a root of unity the `K_i` alone do not separate the weights; the binomial elements do.

## Main definitions

* `QuantumGroup.qBinomialInt v m t`: the Gaussian binomial coefficient with an integer upper
  argument `m`.
* `QuantumGroup.RestrictedUq.weightSpace ρ x`: the weight space of weight `x`.
* `QuantumGroup.RestrictedUq.IsTypeOne ρ`: `V` is the sum of its weight spaces.
-/

namespace QuantumGroup

/-- The Gaussian binomial coefficient `[m choose t]_v` for an integer upper argument `m`: for
`m ≥ 0` it is `qBinomial v m t`, and for `m < 0` it is `(-1)^t [t - m - 1 choose t]_v`.  Over a
field in which no `[j]_v`, `1 ≤ j ≤ t`, vanishes it equals
`∏ j = 1, …, t of [m - j + 1]_v / [j]_v`. -/
def qBinomialInt {R : Type*} [CommRing R] (v : Rˣ) (m : ℤ) (t : ℕ) : R :=
  if 0 ≤ m then qBinomial v m.toNat t else (-1) ^ t * qBinomial v ((-m).toNat + t - 1) t

namespace RestrictedUq

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ}
variable {V : Type*} [AddCommGroup V] [Module B V]

/-- The weight space of weight `x` of a representation `ρ` of the restricted quantum group at
`ζ` on a `B`-module `V`: the vectors on which, for every index `i`, the element `K_i` acts as
the scalar `ζ_i ^ x i` and every binomial element `[K_i; 0 choose t]` acts as the Gaussian
binomial coefficient `[x i choose t]` at `ζ_i`, where `ζ_i = ζ ^ d i`.  The weight `x` is an
integer vector in fundamental weight coordinates, `x i = ⟨x, α_i^∨⟩`.

See more: standard textbooks
Convention: the weight is an integer vector in fundamental weight coordinates; as in Lusztig and in Andersen, Polo and Wen, a weight vector is one on which each K_i and its binomial elements act by the values of the character of that weight, which tells weights apart also at roots of unity. -/
def weightSpace (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V)
    (x : I → ℤ) : Submodule B V where
  carrier := {v | ∀ i : I,
    ρ (K (RootDatum.rootLattice C) B ζ ((RootDatum.rootLattice C).root i)) v =
        (((ζ ^ C.d i) ^ x i : Bˣ) : B) • v ∧
      ∀ t : ℕ, ρ (kBinomial (RootDatum.rootLattice C) B ζ i 0 t) v =
        qBinomialInt (ζ ^ C.d i) (x i) t • v}
  add_mem' := by
    intro a b ha hb i
    refine ⟨?_, fun t => ?_⟩
    · rw [map_add, (ha i).1, (hb i).1, smul_add]
    · rw [map_add, (ha i).2 t, (hb i).2 t, smul_add]
  zero_mem' := by
    intro i
    refine ⟨?_, fun t => ?_⟩
    · rw [map_zero, smul_zero]
    · rw [map_zero, smul_zero]
  smul_mem' := by
    intro c v hv i
    refine ⟨?_, fun t => ?_⟩
    · rw [map_smul, (hv i).1, smul_comm]
    · rw [map_smul, (hv i).2 t, smul_comm]

/-- A representation of the restricted quantum group at `ζ` is of type 1 when the underlying
module is the sum of its weight spaces, the weights running over all integer vectors.

See more: standard textbooks
Convention: type 1 is taken in the sense of Lusztig and of Andersen, Polo and Wen: a module with a weight decomposition over the integer weights; directness of the sum is not asked, it holds when distinct weights have distinct systems of eigenvalues. -/
def IsTypeOne (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V) : Prop :=
  ⨆ x : I → ℤ, weightSpace ρ x = ⊤

end RestrictedUq

end QuantumGroup
