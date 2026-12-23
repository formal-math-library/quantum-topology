/-
First-order deformations of representations in algebraic groups.
-/
import Canon.Lemmas.LinearAlgebraicGroup.Adjoint
import Canon.Published3.CharacterVariety.AdjointCocycles
import Mathlib.Algebra.DualNumber

/-!
# First-order deformations of representations

The tangent vectors at a representation `ρ` of a group in an algebraic group `G` are the
representations in `G` over the dual numbers that reduce to `ρ` for `ε = 0`. They are the products
`(1 + ε u) ρ` for the 1-cocycles `u` in the Lie algebra of `G` twisted by `Ad ρ`.

## Main definitions

* `Published3.dualNumberPoints G`: the group `G(ℂ[ε])`.
* `Published3.firstOrderDeformation u`: the representation `(1 + ε u) ρ` in `G(ℂ[ε])`.
-/

open LinearAlgebraicGroup Matrix
open scoped DualNumber

namespace Published3

variable {Γ n : Type*} [Group Γ] [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}

attribute [local instance] LieRing.ofAssociativeRing

/-- The matrix `(1 + ε X) g` over the dual numbers. -/
def dualNumberPoint (X : Matrix n n ℂ) (g : GL n ℂ) : Matrix n n ℂ[ε] :=
  (1 + (ε : ℂ[ε]) • X.map (algebraMap ℂ ℂ[ε])) * g.1.map (algebraMap ℂ ℂ[ε])

theorem dualNumberPoint_mul (X Y : Matrix n n ℂ) (g h : GL n ℂ) :
    dualNumberPoint X g * dualNumberPoint Y h =
      dualNumberPoint (X + g.1 * Y * g⁻¹.1) (g * h) := by
  have hg := congrArg (algebraMap ℂ ℂ[ε]).mapMatrix g.inv_mul
  simp only [dualNumberPoint, ← RingHom.mapMatrix_apply, map_add, map_mul, map_one,
    Units.val_mul] at hg ⊢
  simp only [add_mul, mul_add, smul_add, one_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
    DualNumber.eps_mul_eps, zero_smul, add_zero, mul_assoc]
  rw [← mul_assoc ((algebraMap ℂ ℂ[ε]).mapMatrix g⁻¹.1), hg, one_mul, add_assoc]

theorem dualNumberPoint_zero_one : dualNumberPoint (0 : Matrix n n ℂ) 1 = 1 := by
  simp [dualNumberPoint]

/-- The group `G(ℂ[ε])` of the points of an algebraic group `G` with values in the dual numbers: the
matrices `(1 + ε X) g` with `X` in the Lie algebra of `G` and `g` in `G`. -/
def dualNumberPoints (G : Subgroup (GL n ℂ)) : Subgroup (GL n ℂ[ε]) where
  carrier := {P | ∃ X ∈ lieAlgebra G, ∃ g ∈ G, P.1 = dualNumberPoint X g}
  one_mem' := ⟨0, zero_mem _, 1, one_mem G, dualNumberPoint_zero_one.symm⟩
  mul_mem' := by
    rintro P Q ⟨X, hX, g, hg, hP⟩ ⟨Y, hY, h, hh, hQ⟩
    exact ⟨_, add_mem hX (conj_mem_lieAlgebra_of_mem G hg hY), _, mul_mem hg hh, by
      rw [Units.val_mul, hP, hQ, dualNumberPoint_mul]⟩
  inv_mem' := by
    rintro P ⟨X, hX, g, hg, hP⟩
    refine ⟨_, conj_mem_lieAlgebra_of_mem G (inv_mem hg) (neg_mem hX), _, inv_mem hg, ?_⟩
    have h0 : X + g.1 * (g⁻¹.1 * -X * g⁻¹⁻¹.1) * g⁻¹.1 = 0 := by
      simp [← mul_assoc]
    rw [← mul_one P⁻¹.1, Units.inv_mul_eq_iff_eq_mul, hP, dualNumberPoint_mul, h0, mul_inv_cancel,
      dualNumberPoint_zero_one]

/-- The **first-order deformation** `g ↦ (1 + ε u(g)) ρ(g)` of a representation `ρ` in an algebraic
group `G`, determined by a 1-cocycle `u` in the Lie algebra of `G`: a representation in `G(ℂ[ε])`.

See more: sikora-character-varieties p.15
Convention: the complex algebraic group `G` is embedded in `GL n ℂ`; the formula makes sense for every subgroup. -/
def firstOrderDeformation {ρ : Γ →* G} (u : adjointCocycles ρ) : Γ →* dualNumberPoints G :=
  MonoidHom.codRestrict (MonoidHom.toHomUnits
    { toFun g := dualNumberPoint (u.1 g).1 (ρ g).1
      map_one' := by
        have h : (u.1 1).1 = 0 := by simpa using u.2 1 1
        rw [h, map_one, Subgroup.coe_one, dualNumberPoint_zero_one]
      map_mul' g h := by
        rw [dualNumberPoint_mul, u.2 g h, map_mul]
        rfl }) _ fun g => ⟨_, (u.1 g).2, _, (ρ g).2, rfl⟩

end Published3
