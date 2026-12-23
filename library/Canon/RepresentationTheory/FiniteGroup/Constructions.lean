import Canon.RepresentationTheory.FiniteGroup.Linear
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.RepresentationTheory.Invariants

noncomputable section

open scoped TensorProduct

universe u v w

namespace Representation

variable {R : Type u} {G : Type v} {V : Type w} [CommRing R] [Group G] [AddCommGroup V]
  [Module R V]

section Conjugate

/-- The conjugate representation `ᵍV` of the conjugate subgroup `ᵍH = g H g⁻¹`, for `ρ` a
representation of a subgroup `H` and `g ∈ G`. It has the same space `V`, and `ᵍh` acts as `h` does:
it is defined as the composite `ᵍH → H → GL(V)` of `c_{g⁻¹} : x ↦ g⁻¹ x g` with `ρ`.
See more: webb-finite-group-rep-theory, §5.2, unnumbered, p. 76.
Catalogue: rt-def-conjugate-representation. -/
def conjugate {H : Subgroup G} (g : G) (ρ : Representation R H V) :
    Representation R (H.map (MulAut.conj g : G →* G)) V :=
  ρ.comp (MulEquiv.subgroupMap (MulAut.conj g) H).symm.toMonoidHom

end Conjugate

section Exterior

/-- The `n`-th exterior power `Λⁿ(V)` of a representation `ρ`. Here `g` acts on `Λⁿ(V)` by linear
substitution, `g · (v₁ ∧ ⋯ ∧ vₙ) = g v₁ ∧ ⋯ ∧ g vₙ`, that is, by `Λⁿ(ρ g)`. This action
is induced by the diagonal action on `V^{⊗n}`, which preserves the relations defining `Λⁿ(V)`.
See more: webb-finite-group-rep-theory, p. 64, prose.
Catalogue: rt-def-exterior-power-representation. -/
def exteriorPower (n : ℕ) (ρ : Representation R G V) : Representation R G (⋀[R]^n V) where
  toFun g := _root_.exteriorPower.map n (ρ g)
  map_one' := by
    rw [map_one, Module.End.one_eq_id, _root_.exteriorPower.map_id]
    rfl
  map_mul' g h := by
    rw [map_mul, Module.End.mul_eq_comp, _root_.exteriorPower.map_comp]
    rfl

end Exterior

section Tensor

variable (R V) (ι : Type*)

/-- The action of the symmetric group `Sym(ι)` on the tensor power `V^{⊗ι} = ⨂[R] i : ι, V` by
place permutation. A permutation `σ` moves the vector in position `i` to position `σ i`:
`σ (⨂ᵢ vᵢ) = ⨂ᵢ v_{σ⁻¹ i}`, so `(1 2)(α ⊗ β ⊗ γ) = β ⊗ α ⊗ γ`. Webb's `Sₙ` acting on `V^{⊗n}`
corresponds to `ι = Fin n`.
See more: webb-finite-group-rep-theory, p. 64, prose.
Catalogue: rt-con-symmetric-group-action-tensor-powers-place-permutation. -/
def placePermutation : Representation R (Equiv.Perm ι) (⨂[R] _ : ι, V) where
  toFun σ := (PiTensorProduct.reindex R (fun _ : ι ↦ V) σ).toLinearMap
  map_one' := congrArg LinearEquiv.toLinearMap
    (PiTensorProduct.reindex_refl (R := R) (s := fun _ : ι ↦ V))
  map_mul' σ τ := congrArg LinearEquiv.toLinearMap
    (PiTensorProduct.reindex_trans (R := R) (s := fun _ : ι ↦ V) τ σ).symm

/-- The symmetric tensors, also called divided powers, in `V^{⊗ι}`. They are defined as the fixed
points `(V^{⊗ι})^{Sym(ι)}` of the place-permutation action, `{w | σ w = w for all σ}`.
See more: webb-finite-group-rep-theory, p. 65, prose.
Catalogue: rt-def-symmetric-tensors. -/
def symmetricTensors : Submodule R (⨂[R] _ : ι, V) :=
  (placePermutation R V ι).invariants

variable [Fintype ι] [DecidableEq ι]

/-- The skew-symmetric tensors in `V^{⊗ι}`: `{w | σ w = sign(σ) w for all σ ∈ Sym(ι)}`, with
`sign(σ) = ±1 ∈ R`. It contains every submodule on which `Sym(ι)` acts through the sign
character and is itself one, a sum of copies of the sign representation over a field. It is defined over
any commutative ring. Webb works over a field `k` and assumes further that its characteristic is
not `2`; no such hypothesis is taken here, and in characteristic `2` it equals `symmetricTensors`.
See more: webb-finite-group-rep-theory, p. 65, prose.
Catalogue: rt-def-skew-symmetric-tensors. -/
def skewSymmetricTensors : Submodule R (⨂[R] _ : ι, V) where
  carrier := {w | ∀ σ : Equiv.Perm ι, placePermutation R V ι σ w =
    ((Equiv.Perm.sign σ : ℤ) : R) • w}
  add_mem' {a b} ha hb σ := by
    rw [map_add, ha σ, hb σ, smul_add]
  zero_mem' σ := by
    rw [map_zero, smul_zero]
  smul_mem' r w hw σ := by
    rw [map_smul, hw σ, smul_comm]

end Tensor

end Representation
