import Canon.TensorCat.Condensable
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Completely anisotropic braided categories

A braided fusion category is completely anisotropic when the unit object is its only connected
étale algebra, up to isomorphism of algebras.

* `TensorCat.IsCompletelyAnisotropic k C`: the braided category `C` is completely anisotropic.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- A braided `k`-linear monoidal category `C` is completely anisotropic when every connected
étale algebra `A` of `C` (`TensorCat.IsCondensable`) is isomorphic to the unit object as an
algebra: some isomorphism `A ≅ 𝟙` respects the units and the multiplications.

Convention: non-trivial étale algebras are read as connected ones other than the unit, as in Davydov–Müger–Nikshych–Ostrik (`𝟙 ⊕ 𝟙` is étale in every braided fusion category); stated for every braided `k`-linear monoidal category, the source's being fusion.

See more: egno-tensor-categories p.280 -/
def IsCompletelyAnisotropic (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] : Prop :=
  ∀ (A : C) [MonObj A], IsCondensable k A → ∃ e : A ≅ 𝟙_ C, IsMonHom e.hom

end TensorCat
