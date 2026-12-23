import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Lie.Basis.Basic
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Canon.QuantumGroup.Verma
import Canon.QuantumGroup.WeightModule

/-!
# The quantum deformation of a module of a simple Lie algebra

Let `𝔤` be a simple complex Lie algebra of finite dimension with Chevalley generators `h i`,
`e i`, `f i` (a `LieAlgebra.Basis` of Mathlib), and `V` a `𝔤`-module of finite dimension. The
primitive vectors of `V` of weight `x` are the vectors killed by all `e i` on which each `h i`
acts by the integer `x i`. By Weyl's theorem `V` is the direct sum of simple modules of highest
weights `x`, and the multiplicity of the one of highest weight `x` is the dimension of the space
of primitive vectors of weight `x`.

For `q` not a root of unity the modules of finite dimension and type 1 of the quantum group
`U_q(𝔤)` are direct sums of the simple modules `L_q(x)` of dominant highest weights `x`, which
have the weights of the simple `𝔤`-modules with the same multiplicities. The quantum deformation
of `V` is the module over the quantum group with the highest weights and multiplicities of `V`:
the direct sum of the modules `L_q(x)`, each taken as many times as the dimension of the space
of primitive vectors of weight `x` in `V`. It is given with its action of the quantum group, as
an object of the category of modules of `U_q(𝔤)`, and it is defined for `q` not a root of unity
only.

## Main definitions

* `LieAlgebra.Basis.primitiveVectorSpace`: the space of primitive vectors of weight `x`.
* `QuantumGroup.deformation`: the quantum deformation `V_q` of `V`, a module of `U_q(𝔤)`.
-/

namespace LieAlgebra.Basis

variable {ι K L : Type*} [Finite ι] [CommRing K] [LieRing L] [LieAlgebra K L]
  {H : LieSubalgebra K L} (b : LieAlgebra.Basis ι H)
  (V : Type*) [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]

/-- The space of primitive vectors of weight `x` of a module `V` over a Lie algebra with
Chevalley generators `h i`, `e i`, `f i`: the vectors `v` with `e i · v = 0` and
`h i · v = x i • v` for all `i`. The weight is given by its integer values `x i` on the
coroots `h i`, and the zero vector is included, so that this is a subspace. -/
def primitiveVectorSpace (x : ι → ℤ) : Submodule K V where
  carrier := {v | (∀ i, ⁅b.e i, v⁆ = 0) ∧ ∀ i, ⁅b.h i, v⁆ = (x i : K) • v}
  add_mem' := by
    rintro v w ⟨hv, hv'⟩ ⟨hw, hw'⟩
    exact ⟨fun i => by rw [lie_add, hv i, hw i, add_zero],
      fun i => by rw [lie_add, hv' i, hw' i, smul_add]⟩
  zero_mem' := ⟨fun i => lie_zero _, fun i => by rw [lie_zero, smul_zero]⟩
  smul_mem' := by
    rintro c v ⟨hv, hv'⟩
    exact ⟨fun i => by rw [lie_smul, hv i, smul_zero],
      fun i => by rw [lie_smul, hv' i, smul_comm]⟩

end LieAlgebra.Basis

namespace QuantumGroup

variable {ι L : Type*} [Finite ι] [LieRing L] [LieAlgebra ℂ L]
  {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H)
  (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  {k : Type*} [Field k]

noncomputable section

/-- The quantum deformation `V_q` of a module `V` of finite dimension over a simple complex Lie
algebra `𝔤` of finite dimension with Chevalley generators `b`, for `q` not a root of unity: a
module of the quantum group `U_q(𝔤)` of the root lattice datum of `C`, given as an object of the
category of modules of `U_q(𝔤)`. Here `C` is the Cartan datum of `𝔤`: it has the Cartan matrix
of `𝔤`, and its symmetrizers `d i` are the least ones, one of them being `1`, so that `U_q(𝔤)`
is the quantum group at `q`, with `q_i = q ^ (d i)`, and not at a power of `q`.
The module `V` is a direct sum of simple modules, and the simple module of highest weight `x`
occurs in it `m x` times, where `m x` is the dimension of the space of primitive vectors of
weight `x` in `V`. The modules `L_q(x)` of the quantum group are the deformations of the simple
modules of `𝔤`, so the deformation of `V` is the module of the quantum group with the same
highest weights and multiplicities: the direct sum over the weights `x` of `m x` copies of the
simple module `L_q(x)` of highest weight `x`, with the action of the quantum group on each copy.
A weight is given by its integer values `x i` on the coroots `h i`, and `K_i` multiplies the
highest weight vector of `L_q(x)` by `q ^ (d i * x i)`, with the symmetrizers `d i` of `C`: on
a module of finite dimension the relations of the quantum group allow only powers of
`q_i = q ^ (d i)` there, up to sign, and this is the power of `q` that the source prints when
every `d i` is `1`.

See more: egno-tensor-categories p.286
See more: egno-tensor-categories p.121
Convention: `b : LieAlgebra.Basis ι H` (Mathlib) is Chevalley generators `(h i, e i, f i)` of `𝔤`, `H` the span of the `h i`. The source gives no `V_q`: here the sum of the `V_λ` of p.121 with the multiplicities of `V`; `K_i v_λ = q_i ^ (λ, α_i^∨) v_λ`, `q_i = q ^ d_i` (p.121 prints `q`); any field. -/
def deformation [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ V]
    (C : CartanDatum ι) (_hC : ∀ i j, C.cartan i j = b.A j i) (_hd : ∃ i, C.d i = 1) (q : kˣ)
    (_hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) : ModuleCat (Uq k q (RootDatum.rootLattice C)) :=
  ModuleCat.of (Uq k q (RootDatum.rootLattice C)) (DirectSum (ι → ℤ) fun x =>
    Fin (Module.finrank ℂ (b.primitiveVectorSpace V x)) →
      SimpleModule q (RootDatum.rootLattice C) (C.weight x))

end

end QuantumGroup
