import Canon.Published3.Braid.AlexanderQuandle
import Canon.Skein.Quandle.Basic
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Prod

/-!
# Tests for Alexander quandles

* A point acts on the others by moving them along the lines through it, and it acts backwards with
  the inverse scalar.
* The scalar `1` gives the trivial quandle, the scalar `-1` on `ℤ / n` the dihedral quandle, and the
  variable of the Laurent polynomials the quandles of their quotients.
* The dihedral quandle of order four is the Alexander quandle of `(ℤ / 2)[T, T⁻¹] / (T² + 1)`.
* Affine maps whose linear part commutes with the scalar are homomorphisms.
-/

namespace Published3.AlexanderQuandleTest

open Quandles LaurentPolynomial

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The point `x` moves `y` along the line through `x` and `y`. -/
theorem act_eq_add_smul_sub (t : Rˣ) (x y : M) :
    (alexanderQuandle M t).act x y = x + (t : R) • (y - x) := by
  change (t : R) • y + (1 - (t : R)) • x = _
  rw [sub_smul, one_smul, smul_sub]
  abel

/-- Acting backwards is acting in the quandle of the inverse scalar. -/
theorem invAct_eq (t : Rˣ) (x y : M) :
    (alexanderQuandle M t).invAct x y = x + ((t⁻¹ : Rˣ) : R) • (y - x) :=
  act_eq_add_smul_sub t⁻¹ x y

/-- For the scalar `1` nothing moves. -/
theorem act_one (x y : M) : (alexanderQuandle M (1 : Rˣ)).act x y = y := by
  rw [act_eq_add_smul_sub, Units.val_one, one_smul, add_sub_cancel]

/-- For the scalar `-1` on `ℤ / n` the quandle is the dihedral quandle. -/
theorem act_neg_one (n : ℕ) (x y : ZMod n) :
    (alexanderQuandle (ZMod n) (-1 : (ZMod n)ˣ)).act x y = Quandle.dihedralAct n x y := by
  rw [act_eq_add_smul_sub, Units.val_neg, Units.val_one, Quandle.dihedralAct, smul_eq_mul]
  ring

/-- The Alexander quandle of the quotient of the Laurent polynomials by an ideal. -/
theorem act_laurent (J : Ideal ℤ[T;T⁻¹]) (x y : ℤ[T;T⁻¹] ⧸ J) :
    (alexanderQuandle (ℤ[T;T⁻¹] ⧸ J) (unitOfInvertible (T 1 : ℤ[T;T⁻¹]))).act x y =
      (Quandle.Alexander.instQuandle J).act x y := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rfl

/-- A numbering of the four vectors of `(ℤ / 2)²`. -/
def vectorEquiv : ZMod 4 ≃ ZMod 2 × ZMod 2 where
  toFun i := if i = 0 then (0, 0) else if i = 1 then (1, 0) else if i = 2 then (1, 1) else (0, 1)
  invFun v := if v = (0, 0) then 0 else if v = (1, 0) then 1 else if v = (1, 1) then 2 else 3
  left_inv i := by
    revert i
    decide
  right_inv v := by
    revert v
    decide

/-- On the space `(ℤ / 2)²`, where the exchange of the coordinates is an automorphism `T` with
`T² + 1 = 0`, the Alexander quandle is isomorphic to the dihedral quandle of order four. -/
theorem exists_equiv_dihedral_four :
    ∃ t : (Module.End (ZMod 2) (ZMod 2 × ZMod 2))ˣ, t.val ^ 2 + 1 = 0 ∧
      ∀ i j, vectorEquiv (Quandle.dihedralAct 4 i j) =
        (alexanderQuandle (ZMod 2 × ZMod 2) t).act (vectorEquiv i) (vectorEquiv j) := by
  refine ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv (LinearEquiv.prodComm _ _ _), ?_, ?_⟩
  · refine LinearMap.ext fun v => ?_
    revert v
    decide
  · decide

/-- An affine map whose linear part commutes with the scalar respects the action. -/
theorem map_act {N : Type*} [AddCommGroup N] [Module R N] (t : Rˣ) (f : M →+ N)
    (hf : ∀ x, f ((t : R) • x) = (t : R) • f x) (c : N) (x y : M) :
    f ((alexanderQuandle M t).act x y) + c = (alexanderQuandle N t).act (f x + c) (f y + c) := by
  rw [act_eq_add_smul_sub, act_eq_add_smul_sub, map_add, hf, map_sub, add_sub_add_right_eq_sub]
  abel

end Published3.AlexanderQuandleTest
