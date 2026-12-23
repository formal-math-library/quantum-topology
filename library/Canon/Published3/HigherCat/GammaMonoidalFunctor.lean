import Canon.Published3.HigherCat.GammaTensor
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The monoidal functor of a map of special Γ-categories

A map `α : P ⟶ P'` of special Γ-categories has a functor `P⟨1⟩ ⥤ P'⟨1⟩` of underlying categories.
It commutes with the functors from the objects over `⟨2⟩` to pairs and with the folds, and so with
the tensor products up to an isomorphism, which makes it a monoidal functor.

## Main definitions

* `Published3.GammaCategory.IsInducedMonoidal α`: a monoidal structure on the functor of underlying
  categories is the one that `α` induces.
-/

universe v u

namespace Published3.GammaCategory

open CategoryTheory HigherCat SegalDiagram

variable {P P' : SegalGamma ⥤ Cat.{v, u}}

/-- The functors of a map of Γ-categories commute with the functors of a map `⟨m⟩ ⟶ ⟨k⟩`. -/
theorem obj_map_obj (α : P ⟶ P') {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k)
    (W : gammaLevel P m) : (α.app k).toFunctor.obj ((P.map f).toFunctor.obj W) =
      (P'.map f).toFunctor.obj ((α.app m).toFunctor.obj W) :=
  Functor.congr_obj (congrArg Cat.Hom.toFunctor (α.naturality f)) W

/-- A monoidal structure on the functor `F : P⟨1⟩ ⥤ P'⟨1⟩` of a map `α` of special Γ-categories is
the one that `α` induces when, for every object `W` over `⟨2⟩` with components `x` and `y`, its
isomorphism from `F x ⊗ F y` to `F (x ⊗ y)` is compatible with the isomorphisms from `x ⊗ y` to the
fold of `W` and from `F x ⊗ F y` to the fold of the image of `W`.

See more: standard notion (Segal, Categories and cohomology theories, Topology 13, 1974)
Convention: the structures on `P⟨1⟩` and `P'⟨1⟩` are the monoidal structures of the two special Γ-categories; at most one monoidal structure on `F` has the property. -/
def IsInducedMonoidal (α : P ⟶ P') (hP : IsSpecial P) (hP' : IsSpecial P')
    (μ : @Functor.Monoidal _ _ (monoidalCategory hP) _ _ (monoidalCategory hP')
      (α.app (1 : ℕ)).toFunctor) : Prop :=
  letI := monoidalCategory hP
  letI := monoidalCategory hP'
  ∀ W : gammaLevel P 2,
    Functor.LaxMonoidal.μ (α.app (1 : ℕ)).toFunctor ((segalFunctor P 2).obj W 0)
          ((segalFunctor P 2).obj W 1) ≫
        (α.app (1 : ℕ)).toFunctor.map (fold hP split₂ (𝟙 _) (𝟙 _)) =
      fold hP' split₂ (eqToHom (obj_map_obj α _ W)) (eqToHom (obj_map_obj α _ W)) ≫
        eqToHom (obj_map_obj α _ W).symm

end Published3.GammaCategory
