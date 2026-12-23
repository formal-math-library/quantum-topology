/-
The cocycles of a group in the Lie algebra of an algebraic group, twisted by the adjoint action.
-/
import Canon.LinearAlgebraicGroup.LieAlgebra

/-!
# Cocycles twisted by the adjoint action

A representation `ρ` of a group `Γ` in an algebraic group `G` lets `Γ` act on the Lie algebra of `G`
by conjugation with the matrices of `ρ`.

## Main definitions

* `Published3.adjointCocycles ρ`: the space `Z¹(Γ, Ad ρ)` of 1-cocycles for this action.
-/

open LinearAlgebraicGroup Matrix

namespace Published3

variable {Γ n : Type*} [Group Γ] [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}

attribute [local instance] LieRing.ofAssociativeRing

/-- The space `Z¹(Γ, Ad ρ)` of 1-cocycles of a group `Γ` in the Lie algebra of an algebraic group
`G`, twisted by the adjoint action of a representation `ρ` of `Γ` in `G`: the functions `u` with
`u(gh) = u(g) + ρ(g) u(h) ρ(g)⁻¹`.

See more: sikora-character-varieties p.15; sikora-character-varieties p.14
Convention: the complex algebraic group `G` is embedded in `GL n ℂ`; the formula makes sense for every subgroup. -/
def adjointCocycles (ρ : Γ →* G) : Submodule ℂ (Γ → lieAlgebra G) where
  carrier := {u | ∀ g h, (u (g * h)).1 = (u g).1 + (ρ g).1.1 * (u h).1 * (ρ g)⁻¹.1.1}
  add_mem' {u v} hu hv g h := by
    simp only [Pi.add_apply, AddMemClass.coe_add, hu g h, hv g h, mul_add, add_mul]
    abel
  zero_mem' g h := by simp
  smul_mem' c u hu g h := by
    simp only [Pi.smul_apply, SetLike.val_smul, hu g h, smul_add, mul_smul_comm, smul_mul_assoc]

end Published3
