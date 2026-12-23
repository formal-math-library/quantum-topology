/-
The left quantum trace as a linear map.
-/
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The left quantum trace

An object `X` of a rigid monoidal category need not be isomorphic to its double dual `X**`, but each
morphism `a : X ⟶ X**` has a trace, an endomorphism of the unit object.

## Main definition

* `Published3.leftQuantumTrace k X`: the left quantum trace, as a linear map.
-/

open CategoryTheory MonoidalCategory HasRightDual

namespace Published3

/-- The **left quantum trace** `Tr^L(a) : 𝟙 ⟶ X ⊗ X* ⟶ X** ⊗ X* ⟶ 𝟙` of a morphism
`a : X ⟶ X**`: the coevaluation of `X`, then `a`, then the evaluation of `X*`.  In a `k`-linear
monoidal category it is linear in `a`.

See more: egno-tensor-categories p.90
Convention: the source's left dual `X*`, evaluated by `X* ⊗ X ⟶ 𝟙`, is Mathlib's right dual. -/
def leftQuantumTrace (k : Type*) [CommRing k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (X : C) [HasRightDual X]
    [HasRightDual (rightDual X)] : (X ⟶ rightDual (rightDual X)) →ₗ[k] (𝟙_ C ⟶ 𝟙_ C) where
  toFun a := η_ X (rightDual X) ≫ a ▷ rightDual X ≫ ε_ (rightDual X) (rightDual (rightDual X))
  map_add' a b := by
    rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c a := by
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, RingHom.id_apply]

end Published3
