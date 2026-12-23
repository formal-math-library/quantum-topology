import Canon.CategoryTheory.Monoidal.Traced.Braided
import Canon.CategoryTheory.Monoidal.Traced.Braided.Sanity

namespace QT.Witnesses.CategoryTheory.Monoidal.Traced.Braided

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
open _root_.CategoryTheory.TracedBraidedModel

attribute [local instance] TracedBraidedModel.scalarMonoidal TracedBraidedModel.braidedOfAdd

/-- Witness: the balanced traced structure on the graded model over `Multiplicative ℤ` with the
non-symmetric braiding `t^{deg X · deg Y}`, `t = ofAdd 1`: the dimension-one right trace
`Tr^X f = f` with the twist `θ_X = t^{(deg X)²}` (Selinger §5.6; `θ` is not the identity, the
braiding is not symmetric).
Catalogue: qt-def-balanced-traced-category. -/
def balTr : BalancedTrace (Model (Multiplicative ℤ)) where
  toRightTrace := rightTrace 1
  twist X := scalarAut (Multiplicative.ofAdd 1 ^ (deg X * deg X)) X
  twist_naturality f := sc_ext (by
    simp only [sc_comp, sc_scalarAut_hom, deg_eq f]; ac_rfl)
  twist_unit := sc_ext (by simp only [sc_scalarAut_hom, sc_id, deg_unit, mul_zero, pow_zero])
  twist_tensor X Y := sc_ext (by
    simp only [sc_comp, sc_tensorHom, sc_scalarAut_hom, sc_braiding_hom, deg_tensor]
    rw [show (deg X + deg Y) * (deg X + deg Y) =
        deg X * deg X + deg Y * deg Y + deg X * deg Y + deg Y * deg X by ring]
    simp only [pow_add]
    simp only [mul_comm, mul_left_comm])
  yanking X := sc_ext (by
    simp only [sc_rightTrace, sc_braiding_hom, sc_scalarAut_hom, one_pow, mul_one])
  yanking_inv X := sc_ext (by
    simp only [sc_rightTrace, sc_braiding_inv, sc_scalarAut_inv, one_pow, mul_one])

/-- Non-degeneracy of `balTr`: the twist of the degree-one object is `t = ofAdd 1 ≠ 1`. -/
theorem sc_balTr_twist_obj_one :
    sc (balTr.twist (obj (Multiplicative ℤ) 1)).hom = Multiplicative.ofAdd 1 := by
  show Multiplicative.ofAdd (1 : ℤ) ^ (1 * 1) = _
  rw [Nat.mul_one, pow_one]

/-- Non-degeneracy of `balTr`: the twist is not the identity. -/
theorem balTr_twist_ne_id :
    (balTr.twist (obj (Multiplicative ℤ) 1)).hom ≠ 𝟙 _ := by
  intro h
  have h' := congrArg sc h
  rw [sc_balTr_twist_obj_one, sc_id] at h'
  exact absurd h' (by decide)

end QT.Witnesses.CategoryTheory.Monoidal.Traced.Braided
