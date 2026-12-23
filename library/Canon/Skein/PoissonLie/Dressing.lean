import Mathlib.GroupTheory.Complement
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.LinearCombination

noncomputable section

open scoped MatrixGroups

namespace Subgroup

variable {D : Type*} [Group D]

/-- A group is the exact product of two subgroups, in both orders: the condition on the groups of
points which a factorizable Poisson-Lie group gives. -/
def IsExactFactorization (G Gs : Subgroup D) : Prop :=
  G.IsComplement' Gs ∧ Gs.IsComplement' G

namespace IsExactFactorization

variable {G Gs : Subgroup D} (h : G.IsExactFactorization Gs)

def dressingEquiv : G × Gs ≃ Gs × G :=
  (Equiv.ofBijective _ ((isComplement_iff_bijective G Gs).1 h.1)).trans
    (Equiv.ofBijective _ ((isComplement_iff_bijective Gs G).1 h.2)).symm

@[simp]
theorem dressingEquiv_mul (g : G) (x : Gs) :
    ((h.dressingEquiv (g, x)).1 : D) * (h.dressingEquiv (g, x)).2 = (g : D) * x :=
  Equiv.apply_symm_apply (Equiv.ofBijective _ ((isComplement_iff_bijective Gs G).1 h.2)) _

@[simp]
theorem dressingEquiv_eq_iff {p : G × Gs} {q : Gs × G} :
    h.dressingEquiv p = q ↔ (p.1 : D) * p.2 = (q.1 : D) * q.2 :=
  Equiv.symm_apply_eq (Equiv.ofBijective _ ((isComplement_iff_bijective Gs G).1 h.2))
    (x := (p.1 : D) * p.2) (y := q)

end IsExactFactorization

end Subgroup

namespace Matrix.SpecialLinearGroup

variable (R : Type*) [CommRing R]

def dualSubgroup : Subgroup (SL(2, R) × SL(2, R)) where
  carrier := {p | (p.1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧
    (p.2 : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 ∧
    (p.1 : Matrix (Fin 2) (Fin 2) R) 0 0 = (p.2 : Matrix (Fin 2) (Fin 2) R) 1 1}
  mul_mem' := by
    rintro p q ⟨hp₁, hp₂, hp⟩ ⟨hq₁, hq₂, hq⟩
    show ((p * q).1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧
      ((p * q).2 : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 ∧
      ((p * q).1 : Matrix (Fin 2) (Fin 2) R) 0 0 = ((p * q).2 : Matrix (Fin 2) (Fin 2) R) 1 1
    simp only [Prod.fst_mul, Prod.snd_mul, coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨?_, ?_, ?_⟩
    · rw [hp₁, hq₁]; ring
    · rw [hp₂, hq₂]; ring
    · rw [hq₁, hq₂, hp, hq]; ring
  one_mem' := by simp
  inv_mem' := by
    rintro p ⟨hp₁, hp₂, hp⟩
    have d₁ := p.1.det_coe
    have d₂ := p.2.det_coe
    rw [Matrix.det_fin_two, hp₁, hp] at d₁
    rw [Matrix.det_fin_two, hp₂] at d₂
    have key : (p.1 : Matrix (Fin 2) (Fin 2) R) 1 1 = (p.2 : Matrix (Fin 2) (Fin 2) R) 0 0 := by
      linear_combination (p.2 : Matrix (Fin 2) (Fin 2) R) 0 0 * d₁ -
        (p.1 : Matrix (Fin 2) (Fin 2) R) 1 1 * d₂
    show ((p⁻¹).1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧
      ((p⁻¹).2 : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 ∧
      ((p⁻¹).1 : Matrix (Fin 2) (Fin 2) R) 0 0 = ((p⁻¹).2 : Matrix (Fin 2) (Fin 2) R) 1 1
    simp [Matrix.adjugate_fin_two, hp₁, hp₂, key]

end Matrix.SpecialLinearGroup
