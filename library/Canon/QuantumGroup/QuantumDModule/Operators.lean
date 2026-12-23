/-
The quantum moment map, invariants and the loop operators on `V^{⊗n} ⊗ M`.
-/
import Canon.QuantumGroup.QuantumDModule.EllipticDouble
import Canon.QuantumGroup.QuantumDModule.LocallyFinitePart
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# Operators on `V^{⊗n} ⊗ M`

Let `M` be a module over an algebra of quantum differential operators of a ribbon Hopf algebra `U`,
with canonical elements `A_W`, `B_W`.  The locally finite part `U'` of `U` acts on `M` by the
adjoint action.  Following Jordan, this file gives the action of `U'` on `V^{⊗n} ⊗ M`, its
invariants, and the operators on `V^{⊗n} ⊗ M` that build representations of elliptic braid groups.

## Main definitions

* `Hopf.RibbonCompletion.tensorPower`: the module `V^{⊗n}`.
* `Hopf.RibbonCompletion.momentMatrix`: the matrix `ν_W² B_W A_W⁻¹ B_W⁻¹ A_W` of the quantum moment
  map.
* `Hopf.RibbonCompletion.momentAction`: the action of `U'` on `Z ⊗ M`.
* `Hopf.RibbonCompletion.momentInvariants`: its invariants.
* `Hopf.RibbonCompletion.braidOperator`, `Hopf.RibbonCompletion.lastFactorOperator`: the
  operators `T_i`, and `∂` on the last factor and `M`.
-/

universe u v w x

open TensorProduct

noncomputable section

namespace Hopf

namespace RibbonCompletion

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

/-- The tensor power `V^{⊗n}` of a module, with the factors numbered from the left: `V^{⊗0}` is
the trivial module and `V^{⊗(n+1)} = V^{⊗n} ⊗ V`, so that the factor `n` is the last one.

See more: jordan-quantum-d-modules p.11
Convention: the factors are numbered from the left, so that the last is next to `M`; the source numbers them from the right. -/
def tensorPower (V : FDRep k U) : ℕ → FDRep k U
  | 0 => FDRep.trivial k U
  | n + 1 => (tensorPower V n).tensor V

variable (𝓡 : RibbonCompletion k U)

/-- A tensor power of a module of the class is in the class. -/
theorem tensorPower_mem {V : FDRep k U} (hV : 𝓡.category V) :
    ∀ n, 𝓡.category (tensorPower V n)
  | 0 => 𝓡.trivial_mem
  | n + 1 => 𝓡.tensor_mem _ _ (tensorPower_mem hV n) hV

/-- The quantum moment map of a pair of matrices `a = A_W`, `b = B_W` over an algebra: the
element `ν_W² B_W A_W⁻¹ B_W⁻¹ A_W` of `End W ⊗ X`.  If `U` is factorizable of finite dimension,
these elements are the values of a homomorphism from `U'`, the moment map, at the matrices
`(ρ_W ⊗ id)(R₂₁ R)`: this is `Hopf.RibbonCompletion.exists_momentMap_of_isFactorizable`.

See more: gjs-finiteness-skein-modules p.33
See more: jordan-quantum-d-modules p.10
Convention: the source's group-valued commutator, in the order B A⁻¹ B⁻¹ A, times ν² (ν the ribbon element) to respect product and unit; an inverse of a non-unit is read as 0; the canonical elements of a quantum D-module are units. -/
def momentMatrix {X : Type*} [Ring X] [Algebra k X] (W : FDRep k U) (hW : 𝓡.category W)
    (a b : Module.End k W.V ⊗[k] X) : Module.End k W.V ⊗[k] X :=
  (((𝓡.ribbon W hW : Module.End k W.V) * (𝓡.ribbon W hW : Module.End k W.V)) ⊗ₜ[k] 1) *
    (b * Ring.inverse a * Ring.inverse b * a)

variable {X : Type w} [Ring X] [Algebra k X] {M : Type x} [AddCommGroup M] [Module k M]

/-- The action of the locally finite part `U'` on `Z ⊗ M`, for a module `Z` over `U` and a module
`M` over `U'`: `x` acts as `x₍₁₎ ⊗ x₍₂₎`, with `x₍₁₎` in `U` acting on `Z` and `x₍₂₎` in `U'` on
`M`. On a quantum D-module `M` the algebra `U'` acts by the adjoint action.

See more: jordan-quantum-d-modules p.11
See more: standard notion (the tensor product of a module over a Hopf algebra and a module over a left coideal subalgebra, as a module over the coideal subalgebra)
Convention: any module M over U', given by its action σ; the source's M is a quantum D-module with the adjoint action. -/
def momentAction (σ : (locallyFinitePart k U).1 →ₐ[k] Module.End k M) (Z : FDRep k U) :
    (locallyFinitePart k U).1 →ₐ[k] Module.End k (Z.V ⊗[k] M) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    ((Algebra.TensorProduct.map Z.ρ σ).comp (locallyFinitePart k U).2.1.coact)

/-- The invariants `(Z ⊗ M)^{inv} = Hom(1, Z ⊗ M)` for a module `Z` over `U` and a module `M` over
the locally finite part `U'`: the vectors `z` with `x z = ε(x) z` for every `x` in `U'`, where `x`
acts as `x₍₁₎ ⊗ x₍₂₎`. For a quantum D-module `M` with the adjoint action of `U'` they are the
invariants on which elliptic braid groups act.

See more: jordan-quantum-d-modules p.11
See more: standard notion (the invariants of an action of a left coideal subalgebra: the vectors on which it acts by the counit)
Convention: any module M over U', given by its action σ; the source's M is a quantum D-module with the adjoint action. -/
def momentInvariants (σ : (locallyFinitePart k U).1 →ₐ[k] Module.End k M) (Z : FDRep k U) :
    Submodule k (Z.V ⊗[k] M) where
  carrier := {z | ∀ x : (locallyFinitePart k U).1,
    momentAction σ Z x z = (Coalgebra.counit (x : U) : k) • z}
  add_mem' hy hz x := by rw [map_add, hy x, hz x, smul_add]
  zero_mem' x := by rw [map_zero, smul_zero]
  smul_mem' c z hz x := by rw [map_smul, hz x, smul_comm]

/-- The braiding `c_{V,V}` on the tensor factors `i + 1` and `i + 2` of `V^{⊗n}`, counted from
the left starting at `1`; the identity if there are no such factors. -/
def powerBraiding (V : FDRep k U) (hV : 𝓡.category V) :
    ∀ n : ℕ, ℕ → Module.End k (tensorPower V n).V
  | 0, _ => 1
  | 1, _ => 1
  | n + 2, i =>
    if i = n then
      (TensorProduct.assoc k (tensorPower V n).V V.V V.V).symm.conj
        ((𝓡.braiding V V hV hV).lTensor (tensorPower V n).V)
    else (powerBraiding V hV (n + 1) i).rTensor V.V

/-- The operator `T_{i+1}` on `V^{⊗n} ⊗ M`: the braiding `c_{V,V} = τ ∘ R` on the factors `i + 1`
and `i + 2` of `V^{⊗n}`, counted from the left starting at `1`, and the identity on the other
factors and on `M`.

See more: jordan-quantum-d-modules p.12
See more: egno-tensor-categories p.215
Convention: sources differ: EGNO number the factors from the left, as here, the last next to M; Jordan from M: his T_j on n factors is braidOperator n (n - 1 - j). If i + 2 > n, the identity. Defined on all of V^{⊗n} ⊗ M for any space M; Jordan's T_i on W is its restriction to momentInvariants, which it keeps. -/
def braidOperator (M : Type x) [AddCommGroup M] [Module k M] (V : FDRep k U)
    (hV : 𝓡.category V) (n i : ℕ) : Module.End k ((tensorPower V n).V ⊗[k] M) :=
  (𝓡.powerBraiding V hV n i).rTensor M

variable (α : X →ₐ[k] Module.End k M)

/-- The operator `∂` on `V^{⊗(n+1)} ⊗ M` given by an element of `End V ⊗ X`: that element acting
on the last tensor factor `V` and on `M`, and the identity on the other factors. At `e = A_V`
and `e = B_V` these are the operators that the source writes `X_1` and `Y_1`.

See more: jordan-quantum-d-modules p.12
Convention: the factors are numbered from the left, so the last one is the source's factor 1, next to M; e may be any element of End V ⊗ X. -/
def lastFactorOperator (V : FDRep k U) (n : ℕ) (e : Module.End k V.V ⊗[k] X) :
    Module.End k ((tensorPower V (n + 1)).V ⊗[k] M) :=
  (TensorProduct.assoc k (tensorPower V n).V V.V M).symm.conj
    ((actOn k V.V X α e).lTensor (tensorPower V n).V)

end RibbonCompletion

end Hopf

end
