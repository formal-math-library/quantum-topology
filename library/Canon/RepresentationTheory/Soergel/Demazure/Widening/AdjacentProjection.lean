import Canon.RepresentationTheory.Soergel.Demazure
import Mathlib.Data.ZMod.Basic

open Polynomial

namespace AdjacentProjectionWidening

theorem not_isDomain_zmod_four : ¬ IsDomain (ZMod 4) := by
  intro h
  have h22 : (2 : ZMod 4) * 2 = 0 := by decide
  rcases mul_eq_zero.mp h22 with h2 | h2 <;> exact absurd h2 (by decide)

theorem adjacentProjection_zmod_four :
    MvPolynomial.adjacentProjection (ZMod 4) 1 0 (MvPolynomial.X 1) =
        MvPolynomial.X 0 + MvPolynomial.X 1 ∧
      MvPolynomial.rename (Equiv.swap 0 1)
        (MvPolynomial.adjacentProjection (ZMod 4) 1 0 (MvPolynomial.X 1)) =
        MvPolynomial.adjacentProjection (ZMod 4) 1 0 (MvPolynomial.X 1) := by
  have hX : divX (X : (MvPolynomial (Fin (1 + 1)) (ZMod 4))[X]) = 1 := by
    simpa using divX_X_pow (R := MvPolynomial (Fin (1 + 1)) (ZMod 4)) (n := 1)
  have hD : MvPolynomial.adjacentDemazure (ZMod 4) 1 0 (MvPolynomial.X 1) = -1 := by
    simp only [MvPolynomial.adjacentDemazure, LinearMap.coe_comp, Function.comp_apply,
      AlgHom.toLinearMap_apply, LinearMap.coe_restrictScalars, MvPolynomial.aeval_X]
    rw [if_neg (show (1 : Fin (1 + 1)) ≠ Fin.castSucc 0 by decide),
      if_pos (show (1 : Fin (1 + 1)) = Fin.succ 0 from rfl), add_zero]
    show Polynomial.aeval _ (divX _) = _
    have e : (C (MvPolynomial.X 1) - X : (MvPolynomial (Fin (1 + 1)) (ZMod 4))[X]) =
        C (MvPolynomial.X 1) + C (-1) * X := by
      rw [C_neg, C_1]; ring
    rw [e, divX_add, divX_C, divX_C_mul, hX, mul_one, zero_add, aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply]
  have hP : MvPolynomial.adjacentProjection (ZMod 4) 1 0 (MvPolynomial.X 1) =
      MvPolynomial.X 0 + MvPolynomial.X 1 := by
    simp only [MvPolynomial.adjacentProjection, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, LinearMap.mulLeft_apply, hD]
    show MvPolynomial.X 1 - MvPolynomial.X 0 * -1 = _
    ring
  refine ⟨hP, ?_⟩
  rw [hP, map_add, MvPolynomial.rename_X, MvPolynomial.rename_X, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  exact add_comm _ _

theorem zmod_four_not_isField : ¬ IsField (ZMod 4) := fun hF ↦
  not_isDomain_zmod_four (@Field.isDomain _ hF.toField)

end AdjacentProjectionWidening
