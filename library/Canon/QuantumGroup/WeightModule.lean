/-
Weight spaces, type 1 modules, highest weight modules and formal characters of `U_q(𝔤)`.
-/
import Canon.QuantumGroup.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Weight modules of the quantum group `U_q(𝔤)`

Throughout, `V` is a module over `QuantumGroup.Uq k q R` which is also a `k`-vector space, the two
actions being compatible (`IsScalarTower k (Uq k q R) V`).

A *weight* is an additive map `wt : Λ →+ ℤ` on the lattice `Λ` that indexes the group-like
generators: on a vector of weight `wt` the generator `K μ` acts as the scalar `q ^ (wt μ)`.  For
the root lattice a classical weight `λ` is read as the map `μ ↦ (μ | λ)`; its value on `R.root i`
is `d i * ⟨λ, α_i^∨⟩`.

## Main definitions

* `QuantumGroup.weightSpace q R V wt`: the weight space of weight `wt`.
* `QuantumGroup.LatticeDatum.IsDominant R wt`: `wt` is a dominant integral weight.
* `QuantumGroup.CartanDatum.weight C x`: the weight of the root lattice datum with coordinates `x`
  in the basis of fundamental weights.
* `QuantumGroup.IsTypeOne q R V`: `V` is spanned by its weight vectors of integral weight.
* `QuantumGroup.IsHighestWeightVector q R V wt v`, `QuantumGroup.IsHighestWeightModule q R V wt`.
* `QuantumGroup.character q R V`: the formal character of a finite-dimensional module `V`, for
  `q` not a root of unity.
-/

namespace QuantumGroup

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}

/-- A weight of the lattice datum is an additive map `wt : Λ →+ ℤ`: the exponents by which the
generators `K μ` act.  It is dominant integral when, for every `i`, its value on `R.root i` is
the symmetrizer `d i` times a natural number; that number is `⟨λ, α_i^∨⟩` in the classical
theory.

See more: sawin-roots-of-unity p.6
See more: garoufalidis-le-q-holonomic p.26
Convention: `Λ` indexes the `K`s, as the sources' root lattice does, and is arbitrary, generalising them: a weight is any additive map `Λ → ℤ`. A weight `λ` is given by `μ ↦ (μ | λ)`, of value `d i * ⟨λ, α_i^∨⟩` on `R.root i`, which is such a map only where it is integral. -/
def LatticeDatum.IsDominant (R : LatticeDatum C Λ) (wt : Λ →+ ℤ) : Prop :=
  ∀ i, ∃ n : ℕ, wt (R.root i) = (C.d i : ℤ) * n

/-- The weight with coordinates `x` in the fundamental weights, as an additive map on the root
lattice `I →₀ ℤ`: the weight `λ = ∑ i, x i • ϖ_i`, for which `⟨λ, α_i^∨⟩ = x i`, is recorded by the
map `μ ↦ (μ, λ)`, where `( , )` is the invariant form of the Cartan datum,
`(α_i, α_j) = d i * a i j`.  As `(α_i, ϖ_j)` is `d i` for `i = j` and `0` otherwise, the value on
the `i`-th simple root is `d i * x i`, so that `K_i` acts on a vector of this weight as
`q_i ^ (x i)`, where `q_i = q ^ (d i)`.

The sources treat a simple Lie algebra and normalise the form so that short roots have square
length `2`: there `d i = (α_i, α_i) / 2` is `1` at the short roots, the case of the minimal
symmetrizers.  For other symmetrizers and for any Cartan datum the same formula is taken; it is
the form on which the quantum group `Uq` of the datum is built.

See more: garoufalidis-le-q-holonomic p.25
See more: sawin-roots-of-unity p.5
Convention: the weight `λ = ∑ x i • ϖ_i` is recorded by `μ ↦ (μ, λ)` on the root lattice: its value on `α_i` is `d i * x i`, `d i = (α_i, α_i) / 2` the symmetrizers of `C`. The sources have a simple Lie algebra and `min d = 1`, so `(α, α) = 2` at short roots; for other `C` the same formula is taken. -/
noncomputable def CartanDatum.weight (C : CartanDatum I) (x : I → ℤ) : (I →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun i => zmultiplesHom ℤ ((C.d i : ℤ) * x i)

variable {k : Type*} [Field k] (q : kˣ) (R : LatticeDatum C Λ)
variable (V : Type*) [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- The weight space of weight `wt` of a `U_q(𝔤)`-module `V`: the vectors on which every
group-like generator `K μ` acts as multiplication by `q ^ (wt μ)`.  It is a `k`-subspace.

See more: garoufalidis-le-q-holonomic p.25
See more: sawin-roots-of-unity p.6
Convention: a weight `λ` is given by the additive map `μ ↦ (μ | λ)` on `Λ`; for the root lattice datum the condition reads `K_i v = q_i ^ ⟨λ, α_i^∨⟩ v` for all `i`. -/
def weightSpace (wt : Λ →+ ℤ) : Submodule k V where
  carrier := {v | ∀ μ : Λ, Uq.K k q R μ • v = ((q ^ wt μ : kˣ) : k) • v}
  add_mem' := by
    intro a b ha hb μ
    rw [smul_add, smul_add, ha μ, hb μ]
  zero_mem' := by
    intro μ
    rw [smul_zero, smul_zero]
  smul_mem' := by
    intro c v hv μ
    rw [smul_comm, hv μ, smul_comm]

/-- A `U_q(𝔤)`-module is of type 1 when it is spanned by its weight vectors of integral weight:
the vectors that lie in the weight space of some weight `wt` whose value on each `R.root i` is
divisible by `d i`.  Equivalently, it is the sum of its weight spaces at these weights.  For the
root lattice datum this says that `V` is spanned by vectors on which each `K_i` acts as a power
`q_i ^ m_i` of `q_i = q ^ (d i)`.

See more: egno-tensor-categories p.121
See more: garoufalidis-le-q-holonomic p.26
Convention: Jantzen's form, for any module: `V` is spanned by weight vectors on which every `K_i = K (R.root i)` acts as a power `q_i ^ m_i` of `q_i = q ^ (d i)`, that is, with `d i ∣ wt (R.root i)`; for a simple finite-dimensional module and generic `q` this says that all signs `ε_i` of the source are `1`. -/
def IsTypeOne : Prop :=
  Submodule.span k {v : V | ∃ wt : Λ →+ ℤ, (∀ i, (C.d i : ℤ) ∣ wt (R.root i)) ∧
    v ∈ weightSpace q R V wt} = ⊤

/-- A highest weight vector of weight `wt` in a `U_q(𝔤)`-module: a non-zero vector of weight `wt`
that is killed by every `E i`.

See more: egno-tensor-categories p.121
See more: garoufalidis-le-q-holonomic p.25
Convention: the weight enters as the additive map `wt` of exponents, as for `weightSpace`: `K μ • v = q ^ (wt μ) • v` for all `μ` in `Λ`; a weight `λ` of the weight lattice has `wt (R.root i) = (α_i | λ) = d i * ⟨λ, α_i^∨⟩`, so that `K_i v = q_i ^ ⟨λ, α_i^∨⟩ v` with `q_i = q ^ (d i)`. -/
def IsHighestWeightVector (wt : Λ →+ ℤ) (v : V) : Prop :=
  v ≠ 0 ∧ v ∈ weightSpace q R V wt ∧ ∀ i, Uq.E k q R i • v = 0

/-- A highest weight module of highest weight `wt`: a `U_q(𝔤)`-module generated, as a module over
`U_q(𝔤)`, by a highest weight vector of weight `wt`.  These are the non-zero quotients of the
Verma module of weight `wt`; the module need not be simple or finite-dimensional.

See more: standard textbooks -/
def IsHighestWeightModule (wt : Λ →+ ℤ) : Prop :=
  ∃ v : V, IsHighestWeightVector q R V wt v ∧ Submodule.span (Uq k q R) {v} = ⊤

/-- The formal character of a finite-dimensional `U_q(𝔤)`-module when `q` is not a root of unity:
the element `∑ (dim V_wt) e^wt` of the group ring `ℤ[Λ →+ ℤ]` of the group of weights.  Such a
module has only finitely many non-zero weight spaces, so the sum is finite and the coefficient
at `wt` is `dim V_wt`.  A character with infinitely many terms, such as that of a Verma module,
is not an element of the group ring and is not defined here: see the Convention.

See more: egno-tensor-categories p.121
See more: sawin-roots-of-unity p.7
Convention: the domain is that of the sources, finite-dimensional modules for `q` not a root of unity; outside it the formula is given the default values of its parts, the sum `0` when infinitely many weight spaces are non-zero and the dimension `0` for an infinite-dimensional weight space. -/
noncomputable def character : AddMonoidAlgebra ℤ (Λ →+ ℤ) :=
  ∑ᶠ wt : Λ →+ ℤ, AddMonoidAlgebra.single wt (Module.finrank k (weightSpace q R V wt) : ℤ)

end QuantumGroup
