import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced.Sanity

open CategoryTheory CategoryTheory.RibbonBalancedSanity

namespace QT.Witnesses.CategoryTheory.Monoidal.Ribbon.Balanced

/-- `ℤ`-graded complex lines braided by `b(a, c) = 2 ^ (a c)`, balanced by the quadratic form
`θ_a = 2 ^ (a a)` (EGNO Remark 8.10.4). -/
@[instance_reducible] noncomputable def balancedZ : _root_.CategoryTheory.BalancedCategory (Ln ℤ) :=
  ribbonZ.toBalancedCategory

/-- The twist of `balancedZ` on the line of degree `a` is the scalar `2 ^ (a a)`. -/
theorem balancedZ_twist (X : Ln ℤ) :
    v (balancedZ.twist X).hom = (2 : ℂ) ^ (X.as * X.as) := rfl

/-- The twist of `balancedZ` is not the identity: on the line of degree `1` it is `2`. -/
theorem balancedZ_twist_one : v (balancedZ.twist (⟨1⟩ : Ln ℤ)).hom = 2 := by
  rw [balancedZ_twist]; norm_num

end QT.Witnesses.CategoryTheory.Monoidal.Ribbon.Balanced

