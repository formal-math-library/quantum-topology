/-
The braid group representation on the tensor powers of a Verma module of a quantum group.
-/
import Canon.Braid.Basic
import Canon.LinearAlgebra.TensorPowerSite
import Canon.QuantumGroup.VermaRMatrix

/-!
# The braid group representation on the tensor powers of a Verma module

Let `M(λ)` be the Verma module of highest weight `λ` of the quantized enveloping algebra
`U_q(𝔤)`, and let `B = R σ` be its braiding with itself, an operator on `M(λ) ⊗ M(λ)`.  The braid
group on `m` strands acts on the tensor power `M(λ)^{⊗m}`: an Artin generator acts by `B` on two
neighbouring tensor factors and by the identity on the other factors.

## Main definition

* `QuantumGroup.VermaModuleB.IsBraidGroupRepresentation s hq hw x m τ`: the homomorphism `τ` from
  the braid group on `m` strands to the automorphisms of `M(λ)^{⊗m}` is this representation.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace VermaModuleB

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]

/-- The braid group representation on the tensor powers of a Verma module.  A homomorphism `τ`
from the braid group `B_m` on `m` strands to the group of linear automorphisms of the tensor
power `M(λ)^{⊗m}`, for the Verma module `M(λ)` of highest weight `λ` of the quantized enveloping
algebra `U_q(𝔤)`, is the representation defined by the braiding `B = R σ` of `M(λ)` with itself
when it sends every Artin generator `σ_i` to `id^{⊗(i-1)} ⊗ B ⊗ id^{⊗(m-i-1)}`: the operator
that is `B` on the `i`-th and the `(i+1)`-th tensor factor and the identity on the other factors.
The Artin generators generate `B_m`, so that at most one `τ` is this representation; there is
one if and only if these operators satisfy the relations of Artin's presentation of `B_m`.

See more: garoufalidis-le-q-holonomic p.31
See more: garoufalidis-le-q-holonomic p.31
Convention: numbering from 0: the source's σ_i is `σ` at i-1, on factors i-1, i; any m (m ≤ 1, outside the source's m ≥ 2: no generator, every τ qualifies); λ = ∑ x i • ϖ_i, q = s ^ C.index, B is `braiding` with its conventions; τ is unique, given by these values; its existence (braid relations) is not built. -/
def IsBraidGroupRepresentation (s : kˣ) (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    {w : List I} (hw : C.IsLongestWord w) (x : I → ℤ) (m : ℕ)
    (τ : Braid.BraidGroup m →* (Module.End k (⨂[k]^m
      (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))))ˣ) : Prop :=
  ∀ i : Fin (m - 1), (τ (Braid.BraidGroup.σ i)).val =
    TensorPower.adjacentOperator k
      (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x)) m i
      (braiding s hq hw x)

end VermaModuleB

end QuantumGroup
