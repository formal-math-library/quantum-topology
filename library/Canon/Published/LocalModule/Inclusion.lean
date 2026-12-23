/-
The inclusion of the local modules over an algebra into its right modules.
-/
import Canon.TensorCat.RightModule

/-!
# The inclusion of local modules into right modules

Let `A` be an algebra in a braided monoidal category. A right module over `A` is local (dyslectic)
if its action does not change when it is preceded by the double braiding. The local modules form a
full subcategory of the category of right modules, and `Published.LocalModule.inclusion A` is the
inclusion functor.

The functor is full and faithful, and strict monoidal if `A` is commutative: see
`Canon.Published.LocalModule.MonoidalInclusion`.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published.LocalModule

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The *inclusion of the local modules* over an algebra `A` into the category of all right modules
over `A`. It keeps the underlying object and the action of a module, and the underlying morphism of
a morphism of modules.

See more: dmno-witt-group-non p.13
See more: kirillov-ostrik-ade p.8
Convention: `A` is any algebra in a braided monoidal category; the sources take a commutative algebra in a fusion category. -/
def inclusion (A : C) [MonObj A] : LocalMod A ⥤ RightMod A where
  obj M :=
    { X := M.X
      act := M.act
      act_one := M.act_one
      act_mul := M.act_mul }
  map f := ⟨f.1, f.2⟩

end Published.LocalModule
