/-
Categorical Morita equivalence of tensor categories.
-/
import Canon.TensorCat.ModuleEnd
import Canon.TensorCat.Functor

/-!
# Categorical Morita equivalence

* `TensorCat.IsMoritaEquivalent k C D`: `C` and `D` are tensor categories, `C` is finite, and
  some exact `C`-module category `M` has dual category `C*_M` tensor equivalent to `D` with the
  reversed tensor product.

The dual category `C*_M` is `TensorCat.ModuleEnd k C M`, the monoidal category of module
endofunctors of `M`, and the reversed tensor product is Mathlib's monoidal opposite.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v₁ u₁ v₂ u₂

/-- Two `k`-linear monoidal categories `C` and `D` are categorically Morita equivalent when
both are tensor categories over `k`, `C` is finite, and there is an exact `C`-module category
`M` whose dual category `C*_M`, the monoidal category `ModuleEnd k C M` of module endofunctors of `M`, is
tensor equivalent to `D` with the opposite tensor product. The equivalence is written from
`D` to the monoidal opposite of the dual category, which is the same thing as an
equivalence from the monoidal opposite of `D` to the dual category.

Convention: `C` is a finite tensor category, the setting of exact module categories and their duals (without projective objects exactness would ask nothing). The module category `M` is in the universes of `C` (objects in that of objects, morphisms in that of morphisms); `C` acting on itself is one.

See more: egno-tensor-categories p.174 -/
def IsMoritaEquivalent (k : Type w) [Field k]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D] :
    Prop :=
  (IsTensor k C ∧ IsFiniteAbelian k C) ∧ IsTensor k D ∧
    ∃ (M : Type u₁) (_ : Category.{v₁} M) (_ : Preadditive M) (_ : Linear k M)
      (_ : MonoidalLeftAction C M) (_ : IsExactModuleCategory k C M),
      IsTensorEquivalent k D (ModuleEnd k C M)ᴹᵒᵖ

end TensorCat
