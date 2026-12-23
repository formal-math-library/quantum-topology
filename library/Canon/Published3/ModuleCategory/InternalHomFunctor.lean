/-
Internal Homs out of an object as a module functor.
-/
import Canon.Lemmas.Links3.ModuleCategory.InternalHomAction
import Canon.Lemmas.Links3.ModuleCategory.ModuleFunctorAction
import Canon.Lemmas.TensorCat.Dual.ActionMonad
import Canon.Lemmas.TensorCat.LaxLineator
import Canon.Published3.ModuleCategory.InternalHomComparison

/-!
# The internal Hom functor as a module functor

Let a monoidal category `C` act on a category `L` and let `g` be an object of `L` with internal Homs
`Hom(g, l)`. The comparison maps `c ⊗ Hom(g, l) ⟶ Hom(g, c ⊙ₗ l)` are isomorphisms if the objects
of `C` have duals. Then `Hom(g, -)` is a module functor from `L` to `C`, and composition with it
describes the module functors with values in `L` by module functors with values in `C` on which the
algebra `Hom(g, g)` acts.

## Main definitions

* `Published3.internalHomModuleFunctor ih h`: the module functor `Hom(g, -)`.
* `Published3.internalHomAlgebraFunctor ih h`: the functor `F ↦ Hom(g, F -)` from module functors
  `M → L` to right `Hom(g, g)`-modules in the category of module functors `M → C`.
-/

noncomputable section

namespace Published3

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction TensorCat
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L : Type u} [Category.{v} L]
  [MonoidalLeftAction C L] {g : L}

/-- The **module functor** `Hom(g, -)` from a `C`-module category `L` to `C`, for internal Homs `ih`
out of the object `g` whose comparison maps `c ⊗ Hom(g, l) ⟶ Hom(g, c ⊙ₗ l)` are isomorphisms: these
are its structure isomorphisms.

See more: egno-tensor-categories p.165
Convention: `C` is any monoidal category; if `C` is rigid, as in the source, then all comparison maps are isomorphisms. -/
def internalHomModuleFunctor (ih : ∀ l : L, InternalHom C g l)
    (h : ∀ (c : C) (l : L), IsIso (internalHomComparison ih c l)) : ModuleFunctor C L C where
  toFunctor := Ostrik.ihom ih
  leftLinear := leftLinearOfLaxLineator (Ostrik.ihom ih)
    (fun c l => @asIso _ _ _ _ (internalHomComparison ih c l) (h c l))
    (fun f l => Ostrik.tau_naturality_left ih f l)
    (fun c _ _ f => Ostrik.tau_naturality_right ih c f)
    (fun c c' l => Ostrik.tau_associativity ih c c' l) (fun l => Ostrik.tau_unitality ih l)

variable {M : Type u} [Category.{v} M] [MonoidalLeftAction C M]

attribute [local instance] ModuleFunctorAction.rightAction

/-- Let `Hom(g, -)` be a module functor from `L` to `C` through its comparison maps. A module
functor `F` from `M` to `L` gives the module functor `Hom(g, F -)` from `M` to `C`, with the right
action of the algebra `Hom(g, g)` by composition of internal Homs. This is the functor from the
category `Fun_C(M, L)` to the category of right `Hom(g, g)`-modules in `Fun_C(M, C)`, that is, of
algebras over the monad `G ↦ G ⊙ᵣ Hom(g, g)`.

See more: standard textbooks -/
def internalHomAlgebraFunctor (ih : ∀ l : L, InternalHom C g l)
    (h : ∀ (c : C) (l : L), IsIso (internalHomComparison ih c l)) :
    ModuleFunctor C M L ⥤ (rightActionMonad (ModuleFunctor C M C) (Ostrik.endMon ih).X).Algebra :=
  letI : (Ostrik.ihom ih).LeftLinear C := (internalHomModuleFunctor ih h).leftLinear
  { obj := fun F =>
      { A := ⟨F.toFunctor ⋙ Ostrik.ihom ih⟩
        a := ⟨{ app := fun m => Ostrik.ract ih (F.toFunctor.obj m)
                naturality := fun _ _ f => (Ostrik.ract_ihomMap ih (F.toFunctor.map f)).symm },
          fun c m => by
            have : IsIso (Ostrik.tau ih c (F.toFunctor.obj m)) := h c (F.toFunctor.obj m)
            change Ostrik.ract ih (F.toFunctor.obj (c ⊙ₗ m)) ≫
                Ostrik.ihomMap ih (δₗ F.toFunctor c m) ≫
                  inv (Ostrik.tau ih c (F.toFunctor.obj m)) =
              ((Ostrik.ihomMap ih (δₗ F.toFunctor c m) ≫
                inv (Ostrik.tau ih c (F.toFunctor.obj m))) ▷ (ih g).obj ≫ (α_ _ _ _).hom) ≫
                  c ◁ Ostrik.ract ih (F.toFunctor.obj m)
            rw [Ostrik.ract_ihomMap_assoc, InternalHomAction.ract_inv_tau, comp_whiskerRight]
            simp only [Category.assoc]⟩
        unit := by
          ext m
          change ((ρ_ _).inv ≫ _ ◁ (ih g).unit) ≫ Ostrik.ract ih (F.toFunctor.obj m) = 𝟙 _
          rw [Category.assoc, Iso.inv_comp_eq, Category.comp_id]
          exact InternalHom.comp_unit (ih g) (ih (F.toFunctor.obj m))
        assoc := by
          ext m
          change ((α_ (ih (F.toFunctor.obj m)).obj (ih g).obj (ih g).obj).hom ≫
              (ih (F.toFunctor.obj m)).obj ◁ InternalHom.comp (ih g) (ih g) (ih g)) ≫
                Ostrik.ract ih (F.toFunctor.obj m) =
            Ostrik.ract ih (F.toFunctor.obj m) ▷ (ih g).obj ≫ Ostrik.ract ih (F.toFunctor.obj m)
          rw [Category.assoc]
          exact (InternalHom.comp_assoc (ih g) (ih g) (ih (F.toFunctor.obj m)) (ih g)
            (ih (F.toFunctor.obj m)) (ih (F.toFunctor.obj m))).symm }
    map := fun {F G} η =>
      { f := ⟨Functor.whiskerRight η.natTrans (Ostrik.ihom ih), fun c m => by
          have : IsIso (Ostrik.tau ih c (F.toFunctor.obj m)) := h c (F.toFunctor.obj m)
          have : IsIso (Ostrik.tau ih c (G.toFunctor.obj m)) := h c (G.toFunctor.obj m)
          change Ostrik.ihomMap ih (η.natTrans.app (c ⊙ₗ m)) ≫
              Ostrik.ihomMap ih (δₗ G.toFunctor c m) ≫
                inv (Ostrik.tau ih c (G.toFunctor.obj m)) =
            (Ostrik.ihomMap ih (δₗ F.toFunctor c m) ≫
              inv (Ostrik.tau ih c (F.toFunctor.obj m))) ≫ c ◁ Ostrik.ihomMap ih (η.natTrans.app m)
          rw [← Category.assoc, ← Ostrik.ihomMap_comp, η.comm, Ostrik.ihomMap_comp, Category.assoc,
            Category.assoc, InternalHomAction.ihomMap_inv_tau]⟩
        h := by
          ext m
          exact (Ostrik.ract_ihomMap ih (η.natTrans.app m)).symm }
    map_id := fun F => by
      ext m
      exact (Ostrik.ihom ih).map_id (F.toFunctor.obj m)
    map_comp := fun η θ => by
      ext m
      exact (Ostrik.ihom ih).map_comp (η.natTrans.app m) (θ.natTrans.app m) }

end Published3
