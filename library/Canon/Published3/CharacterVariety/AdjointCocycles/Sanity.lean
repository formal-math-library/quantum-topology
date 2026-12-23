/-
Tests of the cocycles twisted by the adjoint action.
-/
import Canon.Lemmas.LinearAlgebraicGroup.Adjoint
import Canon.Lemmas.LinearAlgebraicGroup.OneParameter
import Canon.Published3.CharacterVariety.AdjointCocycles
import Canon.SU2Rep.Cohomology
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Cocycles twisted by the adjoint action, tested

* The group acts on the Lie algebra by conjugation, and the cocycles are those of Mathlib's group
  cohomology for this action. For unitary representations they are the official `SU2Rep.cocycles`.
* The coboundaries are cocycles. A constant function is none. Only zero is a cocycle for a finite
  algebraic group.
-/

namespace Published3.AdjointCocyclesSanity

open LinearAlgebraicGroup Matrix
open Matrix.SpecialLinearGroup (toGL)

attribute [local instance] LieRing.ofAssociativeRing

variable {Γ n : Type*} [Group Γ] [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} (ρ : Γ →* G)

/-- The adjoint action of a group on the Lie algebra, by conjugation. -/
def adjointRep (ρ : Γ →* G) : Representation ℂ Γ (lieAlgebra G) where
  toFun g :=
    { toFun X := ⟨_, conj_mem_lieAlgebra_of_mem G (ρ g).2 X.2⟩
      map_add' X Y := Subtype.ext (by simp [mul_add, add_mul])
      map_smul' c X := Subtype.ext (by simp) }
  map_one' := LinearMap.ext fun X => Subtype.ext (by simp)
  map_mul' g h := LinearMap.ext fun X => Subtype.ext (by simp [mul_assoc])

theorem coe_adjointRep (g : Γ) (X : lieAlgebra G) :
    (adjointRep ρ g X).1 = (ρ g).1.1 * X.1 * (ρ g)⁻¹.1.1 :=
  rfl

/-- The cocycles are those of group cohomology for the adjoint action. -/
theorem mem_adjointCocycles_iff {Γ n : Type} [Group Γ] [Fintype n] [DecidableEq n]
    {G : Subgroup (GL n ℂ)} (ρ : Γ →* G) (u : Γ → lieAlgebra G) :
    u ∈ adjointCocycles ρ ↔ u ∈ groupCohomology.cocycles₁ (Rep.of (adjointRep ρ)) := by
  refine Iff.trans (forall₂_congr fun g h => ?_) (groupCohomology.mem_cocycles₁_iff _).symm
  change _ ↔ u (g * h) = adjointRep ρ g (u h) + u g
  rw [add_comm, Subtype.ext_iff, AddMemClass.coe_add, coe_adjointRep]

/-- For a unitary representation the cocycles with values in `su(2)` are the official ones. -/
theorem mem_cocycles_iff (σ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ) (h : ∀ g, (ρ g).1 = (σ g).1)
    (u : Γ → lieAlgebra (toGL (n := Fin 2) (R := ℂ)).range) (hu : ∀ g, (u g).1 ∈ SU2Rep.su2) :
    u ∈ adjointCocycles (toGL.rangeRestrict.comp ρ) ↔ (fun g => (u g).1) ∈ SU2Rep.cocycles σ := by
  have h' : ∀ g, (ρ g)⁻¹.1 = (σ g)⁻¹.1 := fun g => by rw [← map_inv, ← map_inv, h]
  have h1 : u ∈ adjointCocycles (toGL.rangeRestrict.comp ρ) ↔
      ∀ g k, (u (g * k)).1 = (u g).1 + (ρ g).1 * (u k).1 * (ρ g)⁻¹.1 := Iff.rfl
  simp only [h1, h, h']
  exact ⟨fun H => ⟨hu, H⟩, fun H => H.2⟩

/-- For the trivial representation the cocycles are the additive functions. -/
theorem mem_adjointCocycles_one_iff (u : Γ → lieAlgebra G) :
    u ∈ adjointCocycles (1 : Γ →* G) ↔ ∀ g h, u (g * h) = u g + u h := by
  refine forall₂_congr fun g h => ?_
  rw [Subtype.ext_iff, AddMemClass.coe_add]
  simp

/-- Every element `X` of the Lie algebra has a coboundary `g ↦ X - ρ(g) X ρ(g)⁻¹`, a cocycle. -/
theorem exists_coboundary (X : lieAlgebra G) :
    ∃ u ∈ adjointCocycles ρ, ∀ g, (u g).1 = X.1 - (ρ g).1.1 * X.1 * (ρ g)⁻¹.1.1 := by
  refine ⟨fun g => ⟨_, sub_mem X.2 (conj_mem_lieAlgebra_of_mem G (ρ g).2 X.2)⟩, fun g h => ?_,
    fun g => rfl⟩
  simp only [map_mul, _root_.mul_inv_rev, Subgroup.coe_mul, InvMemClass.coe_inv, Units.val_mul]
  noncomm_ring

/-- A constant function other than zero is not a cocycle. -/
theorem eq_zero_of_const_mem {X : lieAlgebra G} (hX : (fun _ => X) ∈ adjointCocycles ρ) :
    X = 0 := by
  have h := hX 1 1
  rw [left_eq_add, map_one] at h
  apply Subtype.ext
  simpa using h

/-- A finite algebraic group has only the cocycle zero. -/
theorem adjointCocycles_eq_bot [Finite G] : adjointCocycles ρ = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun u _ => funext fun g => eq_zero_of_finite (u g)

end Published3.AdjointCocyclesSanity
