import Canon.TensorCat.Basic
import Canon.TensorCat.Deligne
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# The algebra that glues two braided extensions

Two braided extensions `M` and `N` of a braided fusion category `B` have a product over `B`: in the
Deligne product of `M` and of `N` with the reversed braiding one condenses an algebra that
identifies the two images of `B`.

## Main definitions

* `Published3.IsGluingAlgebra`: the algebra that is condensed.
-/

universe v' v u' u

namespace Published3

open CategoryTheory MonoidalCategory Functor TensorCat
open scoped Obj

/-- The algebra `A` of the monoidal category `P` is the **gluing algebra** `L_B` of the braided
fusion category `B` for the monoidal functor `F : B × B ⥤ P`.

Let `D : B × B ⥤ Q` be the Deligne product of `B` with itself, let `t : Q ⥤ B` be the tensor product
functor, that is, the linear monoidal functor with `t (D (x, y)) = x ⊗ y`, and let `R` be its right
adjoint. The value `R 𝟙` at the unit object is an algebra, as `R` is lax monoidal. This is the
algebra `L_B` of `B ⊠ B`. The functor `F` induces a linear monoidal functor `G : Q ⥤ P` with
`G (D (x, y)) = F (x, y)`, and the algebra `A` is the image `G (R 𝟙)`.

For braided extensions `ι : B ⥤ M` and `κ : B ⥤ N` of `B` and the functor `F (x, y) = ι x ⊠ κ y` to
the Deligne product of `M` and of `N` with the reversed braiding, this is the algebra
`⨁ ι i ⊠ κ i*`, the sum being over the simple objects `i` of `B`.

Convention: the source's algebra is the value at the unit object of the right adjoint of the tensor product `C ⊠ C ⥤ C`. This is the case that `F` is the functor from `C × C` to `C ⊠ C`; any other `F` carries the algebra from `C ⊠ C` to `P`, as the source does for `L_E` and `M ⊠ N` on p. 15.

See more: lan-kong-wen-modular-extensions p.12 -/
def IsGluingAlgebra {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] {P : Type u'} [Category.{v'} P] [Preadditive P]
    [Linear ℂ P] [MonoidalCategory P] (F : B × B ⥤ P) [F.Monoidal] (A : P) [MonObj A] : Prop :=
  IsFusion ℂ B ∧
  ∃ (Q : Type (max 1 u)) (_ : Category.{v} Q) (_ : Preadditive Q) (_ : Linear ℂ Q)
    (_ : MonoidalCategory Q) (D : B × B ⥤ Q) (_ : D.Monoidal)
    (t : Q ⥤ B) (_ : t.Monoidal) (e : D ⋙ t ≅ tensor B)
    (R : B ⥤ Q) (_ : R.LaxMonoidal) (adj : t ⊣ R)
    (G : Q ⥤ P) (_ : G.Monoidal) (e' : D ⋙ G ≅ F) (i : G.obj (R.obj (𝟙_ B)) ≅ A),
    IsDeligneProduct ℂ D ∧ t.Linear ℂ ∧ NatTrans.IsMonoidal e.hom ∧ adj.IsMonoidal ∧
      G.Additive ∧ G.Linear ℂ ∧ NatTrans.IsMonoidal e'.hom ∧ IsMonHom i.hom

end Published3
