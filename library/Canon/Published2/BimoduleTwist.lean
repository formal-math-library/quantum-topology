/-
Twists of bimodule categories: an action is precomposed with a monoidal functor.
-/
import Canon.TensorCat.BimoduleStructure
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# Twists of bimodule categories

An action of a monoidal category `C` on a category `M` may be restricted along a monoidal
functor `F : C' ⥤ C`: an object `c` of `C'` acts as `F c` does. If `M` is a `C`–`D`-bimodule
category, then the restricted left action still commutes with the right action of `D`, and `M`
becomes a `C'`–`D`-bimodule category, the twist of `M` by `F`. The right action is twisted in the
same way.

* `Published2.BimoduleTwist.restrictLeft F M`, `Published2.BimoduleTwist.restrictRight G M`: the
  restriction of a left, or right, action on `M` along a monoidal functor.
* `Published2.BimoduleTwist.twistLeft F B`, `Published2.BimoduleTwist.twistRight G B`: the twists
  of a bimodule category structure `B`.
-/

namespace Published2.BimoduleTwist

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.OplaxMonoidal TensorCat

attribute [local instance] endofunctorMonoidalCategory

universe v₁ u₁ v₂ u₂ v₃ u₃

section Restriction

variable {C' : Type u₁} [Category.{v₁} C'] [MonoidalCategory C']
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]

/-- The restriction of a left module category `M` over `C` along a monoidal functor
`F : C' ⥤ C`: the left module category over `C'` given by the monoidal functor from `C'` to the
endofunctors of `M` that is `F` followed by the action of `C`. So `c` sends `m` to `F c ⊙ₗ m`, and
the associator and the unit isomorphism are those of the action of `C`, preceded by the
isomorphisms `F (c ⊗ c') ≅ F c ⊗ F c'` and `F 𝟙 ≅ 𝟙` of `F`.

See more: egno-tensor-categories p.187
See more: egno-tensor-categories p.153 -/
@[instance_reducible]
def restrictLeft (F : C' ⥤ C) [F.Monoidal] (M : Type u₃) [Category.{v₃} M]
    [MonoidalLeftAction C M] : MonoidalLeftAction C' M :=
  actionOfMonoidalFunctorToEndofunctorMop (F ⋙ curriedActionMop C M)

/-- The restriction of a right module category `M` over `C` along a monoidal functor
`F : C' ⥤ C`: the right module category over `C'` given by the monoidal functor from `C'` to the
endofunctors of `M` that is `F` followed by the action of `C`, so that `c` sends `m` to
`m ⊙ᵣ F c`.

See more: dsps-dualizable-tensor-categories p.47 -/
@[instance_reducible]
def restrictRight (F : C' ⥤ C) [F.Monoidal] (M : Type u₃) [Category.{v₃} M]
    [MonoidalRightAction C M] : MonoidalRightAction C' M :=
  actionOfMonoidalFunctorToEndofunctor (F ⋙ MonoidalRightAction.curriedAction C M)

end Restriction

variable {C C' D D' : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Category.{v₁} C']
  [MonoidalCategory C'] [Category.{v₁} D] [MonoidalCategory D] [Category.{v₁} D']
  [MonoidalCategory D'] {M : Type u₂} [Category.{v₂} M]

/-- The twist `⟨F⟩M` of a `C`–`D`-bimodule category `M` by a monoidal functor `F : C' ⥤ C`: the
`C'`–`D`-bimodule category on `M` in which the left action is precomposed with `F`, so that
`c · m · d` is `F c · m · d`, and the middle constraint at `c`, `m`, `d` is that of `M` at `F c`,
`m`, `d`.

Convention: the monoidal categories, the functor and the actions need not be linear.

See more: dsps-dualizable-tensor-categories p.47 -/
def twistLeft (F : C' ⥤ C) [F.Monoidal] (B : BimoduleStructure C D M) :
    BimoduleStructure C' D M where
  leftAction := @restrictLeft C' _ _ C _ _ F _ M _ B.leftAction
  rightAction := B.rightAction
  middle c m d := B.middle (F.obj c) m d
  middle_hom_naturality f g h := by
    let := B.leftAction
    let := B.rightAction
    have e := B.middle_hom_naturality (F.map f) g h
    rwa [MonoidalLeftAction.actionHom_def, MonoidalLeftAction.actionHom_def] at e
  pentagon_left c c' m d := by
    let := B.leftAction
    let := B.rightAction
    have e := B.middle_hom_naturality (δ F c c') (𝟙 m) (𝟙 d)
    simp only [MonoidalLeftAction.actionHom_id, MonoidalRightAction.actionHom_id,
      MonoidalRightAction.id_actionHomLeft] at e
    have e' := congrArg ((δ F c c' ⊵ₗ m) ⊵ᵣ d ≫ ·) (B.pentagon_left (F.obj c) (F.obj c') m d)
    rwa [reassoc_of% e, ← MonoidalRightAction.comp_actionHomLeft_assoc] at e'
  pentagon_right c m d d' := B.pentagon_right (F.obj c) m d d'

/-- The twist `M⟨G⟩` of a `C`–`D`-bimodule category `M` by a monoidal functor `G : D' ⥤ D`: the
`C`–`D'`-bimodule category on `M` in which the right action is precomposed with `G`, so that
`c · m · d` is `c · m · G d`, and the middle constraint at `c`, `m`, `d` is that of `M` at `c`,
`m`, `G d`.

Convention: the monoidal categories, the functor and the actions need not be linear.

See more: dsps-dualizable-tensor-categories p.47 -/
def twistRight (G : D' ⥤ D) [G.Monoidal] (B : BimoduleStructure C D M) :
    BimoduleStructure C D' M where
  leftAction := B.leftAction
  rightAction := @restrictRight D' _ _ D _ _ G _ M _ B.rightAction
  middle c m d := B.middle c m (G.obj d)
  middle_hom_naturality f g h := by
    let := B.leftAction
    let := B.rightAction
    have e := B.middle_hom_naturality f g (G.map h)
    rwa [MonoidalRightAction.actionHom_def, MonoidalRightAction.actionHom_def] at e
  pentagon_left c c' m d := B.pentagon_left c c' m (G.obj d)
  pentagon_right c m d d' := by
    let := B.leftAction
    let := B.rightAction
    have e := B.middle_hom_naturality (𝟙 c) (𝟙 m) (δ G d d')
    simp only [MonoidalLeftAction.id_actionHom, MonoidalRightAction.id_actionHom,
      MonoidalLeftAction.actionHomRight_id] at e
    have e' := congrArg ((c ⊙ₗ m) ⊴ᵣ δ G d d' ≫ ·) (B.pentagon_right c m (G.obj d) (G.obj d'))
    rw [reassoc_of% e, ← MonoidalLeftAction.actionHomRight_comp] at e'
    exact e'.trans (Category.assoc _ _ _).symm

end Published2.BimoduleTwist
