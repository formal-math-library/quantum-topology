import Canon.RingTheory.HopfAlgebra.Weak.Basic
import Canon.RingTheory.HopfAlgebra.Weak.Basic.Sanity

open Coalgebra TensorProduct WeakHopfAlgebra WeakHopfAlgebra.Sanity

namespace QT.Witnesses.RingTheory.HopfAlgebra.Weak.Basic

/-- The swap `(a, b) ↦ (b, a)` of `ℚ × ℚ` as a bialgebra map (it exchanges the two objects of the
discrete groupoid). -/
noncomputable def swapBialgHom : (ℚ × ℚ) →ₐc[ℚ] (ℚ × ℚ) where
  toFun x := (x.2, x.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  counit_comp := by
    ext <;> simp
  map_comp_comul := by
    ext <;> simp

/-- The swap of `ℚ × ℚ` (discrete groupoid on two objects) is a morphism of weak Hopf algebras;
it is not the identity (`swapHom_apply_ne`). -/
noncomputable def swapHom : WeakHopfAlgHom ℚ (ℚ × ℚ) (ℚ × ℚ) :=
  { swapBialgHom with map_antipode := fun _ => rfl }

/-- The swap moves `(1, 0)` to `(0, 1)`, so it is not the identity morphism. -/
theorem swapHom_apply_ne :
    swapHom.toBialgHom ((1, 0) : ℚ × ℚ) ≠ (1, 0) := by
  intro h
  have := congrArg Prod.fst h
  simp [swapHom, swapBialgHom] at this

end QT.Witnesses.RingTheory.HopfAlgebra.Weak.Basic

