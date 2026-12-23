/-
The quandle of a module with an invertible scalar.
-/
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Quandle
import Mathlib.Tactic.Abel

/-!
# Alexander quandles

A module over a ring becomes a quandle once an invertible scalar `t` is chosen: `x` acts on `y` by
moving it along the line through the two points, to the point `x + t (y - x)`.

## Main definitions

* `Published3.alexanderQuandle M t`: the Alexander quandle on the module `M`.
-/

namespace Published3

/-- The Alexander quandle on a module `M` for an invertible scalar `t`: the element `x` acts on `y`
by `x ◃ y = t y + (1 - t) x`.  Modules over the Laurent polynomials `ℤ[t, t⁻¹]` are the general
case, as the scalar only enters through the automorphism `y ↦ t y` of the additive group `M`.

See more: kamada-knot-invariants-derived p.3
Convention: the operation `a * b = T a + (1 - T) b` of the source is `b ◃ a`; any ring with an invertible element is allowed in the place of `ℤ[T, T⁻¹]`. -/
@[implicit_reducible]
def alexanderQuandle {R : Type*} [Ring R] (M : Type*) [AddCommGroup M] [Module R M] (t : Rˣ) :
    Quandle M where
  act x y := (t : R) • y + (1 - (t : R)) • x
  self_distrib := by
    intros
    simp only [sub_smul, one_smul, smul_add, smul_sub]
    abel
  invAct x y := ((t⁻¹ : Rˣ) : R) • y + (1 - ((t⁻¹ : Rˣ) : R)) • x
  left_inv x y := by
    simp only [sub_smul, one_smul, smul_add, smul_sub, smul_smul, Units.inv_mul]
    abel
  right_inv x y := by
    simp only [sub_smul, one_smul, smul_add, smul_sub, smul_smul, Units.mul_inv]
    abel
  fix := by
    intros
    simp only [sub_smul, one_smul]
    abel

end Published3
