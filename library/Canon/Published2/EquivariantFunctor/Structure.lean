/-
Equivariant functors between categories with an action of a group.
-/
import Canon.TensorCat.CategoryGroupAction

/-!
# Equivariant functors

Let a group `G` act on two categories `C` and `D`, by functors `T_g` and `T'_g` with composition
isomorphisms `γ` and `γ'`. A `G`-equivariant functor from `C` to `D` is a functor `F` with
isomorphisms `s_g : F T_g ≅ T'_g F` that are compatible with `γ` and `γ'`.

## Main definitions

* `Published2.IsEquivariant T T' F s`: the isomorphisms `s` are compatible with `γ` and `γ'`.
* `Published2.EquivariantFunctor T T'`: the `G`-equivariant functors.
-/

namespace Published2

open CategoryTheory TensorCat

universe w v v' u u'

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- Let `T` and `T'` be actions of a group `G` on categories `C` and `D`, let `F : C ⥤ D` be a
functor and let `s g` be an isomorphism from `F T_g` to `T'_g F` for every `g`. The isomorphisms
make `F` a `G`-equivariant functor when, for all `g` and `h` and every object `X`, the two
morphisms from `F (T_g (T_h X))` to `T'_{gh} (F X)` agree: the image under `F` of the composition
isomorphism of `T` followed by `s (g * h)`, and `s g` at `T_h X` followed by `T'_g` applied to
`s h` at `X` and by the composition isomorphism of `T'`.

See more: dgno-braided-fusion-i p.34
See more: egno-tensor-categories p.151 -/
def IsEquivariant (T : CategoryGroupAction G C) (T' : CategoryGroupAction G D) (F : C ⥤ D)
    (s : ∀ g, T.F g ⋙ F ≅ F ⋙ T'.F g) : Prop :=
  ∀ (g h : G) (X : C),
    F.map ((T.γ g h).hom.app X) ≫ (s (g * h)).hom.app X =
      (s g).hom.app ((T.F h).obj X) ≫ (T'.F g).map ((s h).hom.app X) ≫
        (T'.γ g h).hom.app (F.obj X)

/-- A `G`-equivariant functor between two categories with actions `T` and `T'` of a group `G`: a
functor with an isomorphism `iso g` for every `g`, from `T_g` followed by the functor to the
functor followed by `T'_g`, such that these are compatible with the composition isomorphisms of
the two actions.

See more: dgno-braided-fusion-i p.34
See more: egno-tensor-categories p.151
Convention: this is a module functor for the discrete monoidal category of `G`; `G` is any group, and the categories and the functor need not be linear. -/
structure EquivariantFunctor (T : CategoryGroupAction G C) (T' : CategoryGroupAction G D) where
  /-- The underlying functor. -/
  functor : C ⥤ D
  /-- The isomorphism between the two ways of translating by `g` along the functor. -/
  iso (g : G) : T.F g ⋙ functor ≅ functor ⋙ T'.F g
  /-- The isomorphisms are compatible with the composition isomorphisms of the actions. -/
  isEquivariant : IsEquivariant T T' functor iso

end Published2
