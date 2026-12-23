import Mathlib.Algebra.Azumaya.Defs
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# The multiplication map of a ring over its centre

For a ring `R` with centre `Z(R)`, left and right multiplication make `R` a module over
`R ⊗[Z(R)] Rᵐᵒᵖ`; the action is the map `Ψ : R ⊗[Z(R)] Rᵐᵒᵖ → End_{Z(R)} R`.
-/

open scoped TensorProduct

/-- The multiplication map `Ψ : R ⊗[Z(R)] Rᵐᵒᵖ → End_{Z(R)} R` of a ring `R` with centre `Z(R)`,
where `Rᵐᵒᵖ` is the opposite ring: the homomorphism of `Z(R)`-algebras, in particular of rings,
that sends `α ⊗ β` to the endomorphism `γ ↦ α * γ * β` of `R`, the products being taken in `R`.

See more: fkl-unicity p.7
See more: fkl-unicity p.8 -/
noncomputable def Ring.centerMulLeftRight (R : Type*) [Ring R] :
    R ⊗[Subring.center R] Rᵐᵒᵖ →ₐ[Subring.center R] Module.End (Subring.center R) R :=
  AlgHom.mulLeftRight (Subring.center R) R

/-- On an elementary tensor `α ⊗ β` the multiplication map is `γ ↦ α * γ * β`. -/
@[simp]
theorem Ring.centerMulLeftRight_tmul_apply (R : Type*) [Ring R] (a : R) (b : Rᵐᵒᵖ) (x : R) :
    Ring.centerMulLeftRight R (a ⊗ₜ b) x = a * x * b.unop :=
  AlgHom.mulLeftRight_apply _ _ a b x
