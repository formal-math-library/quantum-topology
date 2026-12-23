/-
Free local modules over a commutative algebra.
-/
import Canon.Published3.TensorCat.LocalModuleSection

/-!
# Free local modules

Over a commutative algebra `A` of a braided monoidal category the free module `X ⊗ A` is local for
the objects `X` that centralize `A`.  If `A` is separable as well, a local module is a direct
summand of the free module on its underlying object, when this object centralizes `A`.

## Main definitions

* `Published3.freeLocalModule A`: the functor that takes an object `X` of the centralizer of `A` to
  the free module `X ⊗ A`.
* `Published3.localModRetractFree s hs hl hr M h`: the local module `M` as a retract of `M ⊗ A`, by
  means of a section `s` of the multiplication of `A`.
-/

universe v u

namespace Published3

open CategoryTheory MonoidalCategory MonObj TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The **free module functor** to the local modules over a commutative algebra `A` in a braided
monoidal category. It is defined on the centralizer of `A`, the full subcategory of the objects that
centralize `A`, since only these have local free modules. It takes an object `X` to `X ⊗ A`, on
which `A` acts by multiplication, and a morphism `f` to `f ⊗ A`.

See more: standard textbooks
See more: dmno-witt-group-non p.12
See more: dmno-witt-group-non p.14 -/
def freeLocalModule (A : C) [MonObj A] [IsCommMonObj A] :
    (centralizer (.singleton A)).FullSubcategory ⥤ LocalMod A where
  obj X := LocalMod.free A X.obj (X.property A ⟨()⟩)
  map f := ⟨f.hom ▷ A, by
    change ((α_ _ A A).hom ≫ _ ◁ μ[A]) ≫ f.hom ▷ A = f.hom ▷ A ▷ A ≫ (α_ _ A A).hom ≫ _ ◁ μ[A]
    rw [Category.assoc, whisker_exchange, associator_naturality_left_assoc]⟩
  map_id X := Subtype.ext (id_whiskerRight X.obj A)
  map_comp f g := Subtype.ext (comp_whiskerRight f.hom g.hom A)

/-- A local module `M` over a separable commutative algebra `A` as a **retract of the free module**
on its underlying object, which has to centralize `A`. The retraction `M ⊗ A ⟶ M` is the action, and
`localModSection s hs hl hr M` is its section. -/
def localModRetractFree {A : C} [MonObj A] [IsCommMonObj A] (s : A ⟶ A ⊗ A)
    (hs : s ≫ μ[A] = 𝟙 A) (hl : A ◁ s ≫ (α_ A A A).inv ≫ μ[A] ▷ A = μ[A] ≫ s)
    (hr : s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = μ[A] ≫ s) (M : LocalMod A)
    (h : Centralize M.X A) : Retract M (LocalMod.free A M.X h) where
  i := ⟨(localModSection s hs hl hr M).1, (localModSection s hs hl hr M).2.1⟩
  r := ⟨M.act, by
    change ((α_ M.X A A).hom ≫ M.X ◁ μ[A]) ≫ M.act = M.act ▷ A ≫ M.act
    rw [Category.assoc, M.act_mul, Iso.hom_inv_id_assoc]⟩
  retract := Subtype.ext (localModSection s hs hl hr M).2.2

end Published3
