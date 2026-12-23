import Canon.Published3.Changemaker.LinearLattice.Sanity
import Canon.Published3.Changemaker.LinearModel
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for identifications with sums of linear lattices

* The complement of `(1, 2)` is the linear lattice with the single weight `5`, and the complement of
  `(1, 1, 2)` is a sum of two linear lattices, with the weights `2` and `3`.
* A lattice with a vector of norm one, such as `ℤ` itself, has no such identification.
-/

namespace Published3.LinearModelSanity

open Matrix LinearLatticeSumSanity

/-- The orthogonal complement of an integer vector. -/
def perp {κ : Type*} [Fintype κ] (σ : κ → ℤ) : Submodule ℤ (κ → ℤ) where
  carrier := {x | x ⬝ᵥ σ = 0}
  add_mem' {x y} hx hy := by
    change (x + y) ⬝ᵥ σ = 0
    rw [add_dotProduct, show x ⬝ᵥ σ = 0 from hx, show y ⬝ᵥ σ = 0 from hy, add_zero]
  zero_mem' := zero_dotProduct σ
  smul_mem' c x hx := by
    change (c • x) ⬝ᵥ σ = 0
    rw [smul_dotProduct, show x ⬝ᵥ σ = 0 from hx, smul_zero]

/-- Non-example: `ℤ` with its standard scalar product is not a sum of linear lattices, since it has
a vector of norm one. -/
theorem isEmpty_linearModel_int : IsEmpty (LinearModel (⊤ : Submodule ℤ (Fin 1 → ℤ))) := by
  refine ⟨fun M => ?_⟩
  have h := M.toLinearEquiv.finrank_eq
  rw [finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, eq_comm, Fintype.card_eq_one_iff] at h
  obtain ⟨⟨k, i⟩, hi⟩ := h
  have h1 := M.inner_eq ⟨1, trivial⟩ ⟨1, trivial⟩
  set c := M.toLinearEquiv ⟨1, trivial⟩
  have h2 : c ⬝ᵥ linearLatticeSum M.weight *ᵥ c = M.weight k i * (c ⟨k, i⟩ * c ⟨k, i⟩) := by
    simp only [dotProduct, mulVec]
    rw [Fintype.sum_eq_single ⟨k, i⟩ fun x hx => absurd (hi x) hx,
      Fintype.sum_eq_single ⟨k, i⟩ fun x hx => absurd (hi x) hx, linearLatticeSum_same,
      Lisca.LinearLatticeSanity.linearLattice_apply, if_pos rfl]
    ring
  rw [h2] at h1
  have h3 : M.weight k i * (c ⟨k, i⟩ * c ⟨k, i⟩) = 1 := h1.trans (by simp)
  have h4 := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h3)
  have h5 := M.two_le_weight k i
  omega

/-- The complement of `(1, 2)` is spanned by `(2, -1)`, of norm `5`: it is the linear lattice with
the weight `5`. -/
def oneTwo : LinearModel (perp ![1, 2]) where
  summands := 1
  rank _ := 1
  weight _ _ := 5
  two_le_weight _ _ := by norm_num
  toLinearEquiv :=
    { toFun x _ := -x.1 1
      map_add' x y := by
        funext i
        simp [add_comm]
      map_smul' c x := by
        funext i
        simp
      invFun y := ⟨![2 * y ⟨0, 0⟩, -y ⟨0, 0⟩], by
        change ![2 * y ⟨0, 0⟩, -y ⟨0, 0⟩] ⬝ᵥ ![1, 2] = 0
        simp
        ring⟩
      left_inv x := by
        have h : x.1 ⬝ᵥ ![1, 2] = 0 := x.2
        simp only [dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one] at h
        refine Subtype.ext (funext fun i => ?_)
        fin_cases i <;> simp
        linarith
      right_inv y := by
        funext ⟨k, i⟩
        fin_cases k
        fin_cases i
        simp }
  inner_eq x y := by
    have hx : x.1 ⬝ᵥ ![1, 2] = 0 := x.2
    have hy : y.1 ⬝ᵥ ![1, 2] = 0 := y.2
    simp only [dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one] at hx hy
    simp only [dotProduct, mulVec, Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_two,
      linearLatticeSum_same, Lisca.LinearLatticeSanity.linearLattice_apply, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [show x.1 0 = -(x.1 1 * 2) by linarith, show y.1 0 = -(y.1 1 * 2) by linarith]
    simp
    ring

/-- The complement of `(1, 1, 2)` is spanned by the orthogonal vectors `(1, -1, 0)` and
`(1, 1, -1)`: it is the sum of the linear lattices with the weights `2` and `3`. -/
def oneOneTwo : LinearModel (perp ![1, 1, 2]) where
  summands := 2
  rank _ := 1
  weight k _ := ![2, 3] k
  two_le_weight k _ := by fin_cases k <;> simp
  toLinearEquiv :=
    { toFun x i := ![-x.1 1 - x.1 2, -x.1 2] i.1
      map_add' x y := by
        funext ⟨k, i⟩
        fin_cases k
        · simp
          ring
        · simp
          ring
      map_smul' c x := by
        funext ⟨k, i⟩
        fin_cases k
        · simp
          ring
        · simp
      invFun y := ⟨![y ⟨0, 0⟩ + y ⟨1, 0⟩, -y ⟨0, 0⟩ + y ⟨1, 0⟩, -y ⟨1, 0⟩], by
        change ![y ⟨0, 0⟩ + y ⟨1, 0⟩, -y ⟨0, 0⟩ + y ⟨1, 0⟩, -y ⟨1, 0⟩] ⬝ᵥ ![1, 1, 2] = 0
        simp [dotProduct, Fin.sum_univ_three]
        ring⟩
      left_inv x := by
        have h : x.1 ⬝ᵥ ![1, 1, 2] = 0 := x.2
        simp only [dotProduct, Fin.sum_univ_three, cons_val] at h
        refine Subtype.ext (funext fun i => ?_)
        fin_cases i <;> simp
        linarith
      right_inv y := by
        funext ⟨k, i⟩
        fin_cases i
        fin_cases k <;> simp }
  inner_eq x y := by
    have hx : x.1 ⬝ᵥ ![1, 1, 2] = 0 := x.2
    have hy : y.1 ⬝ᵥ ![1, 1, 2] = 0 := y.2
    simp only [dotProduct, Fin.sum_univ_three, cons_val] at hx hy
    simp only [dotProduct, mulVec, Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_two,
      Fin.sum_univ_three, linearLatticeSum_same, Lisca.LinearLatticeSanity.linearLattice_apply,
      linearLatticeSum_ne _ zero_ne_one, linearLatticeSum_ne _ one_ne_zero, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [show x.1 0 = -x.1 1 - x.1 2 * 2 by linarith, show y.1 0 = -y.1 1 - y.1 2 * 2 by linarith]
    simp
    ring

end Published3.LinearModelSanity
