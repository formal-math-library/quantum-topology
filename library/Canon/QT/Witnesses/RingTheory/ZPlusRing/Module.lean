import Canon.RingTheory.ZPlusRing.Module
import Canon.RingTheory.ZPlusRing.Module.Sanity
import Mathlib.Algebra.Group.TypeTags.Basic

noncomputable section

namespace QT.Witnesses.RingTheory.ZPlusRing.Module

open ZPlusModuleSanity

/-- The cyclic group of order two, written multiplicatively. -/
abbrev C₂ : Type := Multiplicative (ZMod 2)

/-- The regular Z₊-module of the group ring `ℤ[ℤ/2]`: `ℤ[ℤ/2]` over itself with the basis of
group elements (EGNO Definition 3.4.1). -/
def regularZTwo : ZPlusModule (monoidRing C₂) C₂ (MonoidAlgebra ℤ C₂) :=
  regular (monoidRing C₂)

/-- Right translation `x ↦ x b_g` by a group element, as a left `ℤG`-linear automorphism of the
regular Z₊-module of `ℤG`, carrying `b_h` to `b_{hg}`. -/
def rightTranslate (G : Type) [Group G] (g : G) :
    ZPlusModule.Equiv (regular (monoidRing G)) (regular (monoidRing G)) where
  toLinearEquiv :=
    { toFun := fun x => x * (monoidRing G).basis g
      invFun := fun x => x * (monoidRing G).basis g⁻¹
      map_add' := fun x y => add_mul x y _
      map_smul' := fun a x => mul_assoc a x _
      left_inv := fun x => by
        simp only [mul_assoc, monoidRing_basis_mul, mul_inv_cancel]
        simp [monoidRing, MonoidAlgebra.basis_apply, ← MonoidAlgebra.one_def]
      right_inv := fun x => by
        simp only [mul_assoc, monoidRing_basis_mul, inv_mul_cancel]
        simp [monoidRing, MonoidAlgebra.basis_apply, ← MonoidAlgebra.one_def] }
  indexEquiv := _root_.Equiv.mulRight g
  map_basis l := monoidRing_basis_mul G l g

/-- The automorphism of the regular Z₊-module of `ℤ[ℤ/2]` swapping the basis vectors
`b_1 ↔ b_g`: right translation by the generator `g`. -/
def swapZTwo : ZPlusModule.Equiv regularZTwo regularZTwo :=
  rightTranslate C₂ (Multiplicative.ofAdd 1)

/-- The swap moves the basis: it sends `b_1` to `b_g ≠ b_1`. -/
theorem swapZTwo_indexEquiv_one : swapZTwo.indexEquiv 1 = Multiplicative.ofAdd 1 ∧
    swapZTwo.indexEquiv 1 ≠ 1 := by
  refine ⟨by simp [swapZTwo, rightTranslate], ?_⟩
  simp [swapZTwo, rightTranslate]
  decide

end QT.Witnesses.RingTheory.ZPlusRing.Module

end
