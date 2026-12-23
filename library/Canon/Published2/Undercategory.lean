/-
The undercategory of an (n+1)-uple simplicial space, and that of the unit of a symmetric monoidal
one.
-/
import Canon.HigherCat.LoopGamma
import Canon.HigherCat.UnderlyingSegal
import Canon.Published2.Decalage
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Undercategories of higher categories

Let `X` be an `(n + 1)`-fold Segal space, regarded as a simplicial object in n-uple simplicial
spaces. The arrows of `X` that start at a given object are the objects of its lax undercategory. An
arrow from `g` to `g'` is there an arrow `h` of `X` with a higher morphism `h ∘ g ⇒ g'`. It is the
composite of two arrows of simpler kinds, and these are given here in directions of their own: an
arrow `g → h ∘ g` for every arrow `h` of `X`, in the first direction, and the higher morphisms
between two arrows with the same ends, in the later directions. The higher morphisms between the
arrows `h` are the squares in these directions.

## Main definitions

* `Published2.Undercategory.under n`: the undercategory of a map `f : U ⟶ X`, whose arrows start at
  the objects of `U`; as a functor of `f`.
* `Published2.Undercategory.unitUnder n`: the undercategory of the unit object of a symmetric
  monoidal `(n + 1)`-fold Segal space; as a functor.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite HigherCat MonoidalCategory CartesianMonoidalCategory

namespace Published2.Undercategory

variable (n : ℕ)

/-- A natural map of simplicial objects in n-uple simplicial spaces, as a map of their levels. -/
private abbrev levels {n : ℕ} {E : Type*} [Category E]
    {F G : E ⥤ SimplicialObject (NUpleSimplicialSpace.{u} n)} (τ : F ⟶ G) :
    Functor.uncurry.obj (Functor.uncurry.obj F) ⟶ Functor.uncurry.obj (Functor.uncurry.obj G) :=
  Functor.uncurry.map (Functor.uncurry.map τ)

/-- The *undercategory* of a map `f : U ⟶ X` of simplicial objects in n-uple simplicial spaces, as a
functor of `f`.  Its objects are the arrows of `X` that start at the image of an object of `U`.  For
`n = 0` it is the usual undercategory, for `n > 0` the lax one.

The level `(a, k)` consists of the cells of `X` in `X_{1 + a, k}` whose first vertex is the image of
an object of `U`: it is the homotopy fibre product over `X_{0, k}` of the first vertex of these
cells and of the degenerate cells of the images of the objects in `U_{0, 0}`.

See more: standard textbooks
Convention: the undercategory of an object `x` is that of the map from the point to `x`; for `n > 0` it is the lax one, where an arrow from `g` to `g'` is an `h` with a morphism `h ∘ g ⇒ g'` that need not be invertible, and it is given as a double category: the arrows `g → h ∘ g` are cells of the first direction, the morphisms `g ⇒ g'` between arrows with the same ends cells of the later ones, and a morphism `h ⇒ h'` gives the square from `g → h ∘ g` to `g → h' ∘ g`. -/
def under : Arrow (SimplicialObject (NUpleSimplicialSpace.{u} n)) ⥤
    SimplicialObject (NUpleSimplicialSpace.{u} n) :=
  Functor.curry.obj (Functor.curry.obj (hoPullbackFunctor
    (levels (Functor.whiskerLeft Arrow.rightFunc (Decalage.vertex _)))
    (levels (Functor.whiskerRight
      (Functor.whiskerLeft (Arrow.leftFunc ⋙ (evaluation _ _).obj (op ⦋0⦌)) (zeroDegeneracies n) ≫
        Functor.whiskerRight Arrow.leftToRight ((evaluation _ _).obj (op ⦋0⦌)))
      (SimplicialObject.const _)))))

/-- The morphisms of Segal's category `Γ` out of `⟨0⟩`, as a functor of their end. -/
private def fromZero : SegalGamma ⥤ Arrow SegalGamma where
  obj m := Arrow.mk (SegalGamma.unitHom m)
  map f := Arrow.homMk (𝟙 _) f (SegalGamma.hom_zero_ext _ _)

/-- The *undercategory of the unit* `A_{1/}` of a functor `A` from Segal's category `Γ` to
`(n + 1)`-uple simplicial spaces, such as a symmetric monoidal `(n + 1)`-fold Segal space, as a
functor of `A`.  Its value at `⟨m⟩` is the undercategory of the map `A⟨0⟩ ⟶ A⟨m⟩`.  So the objects
over `⟨1⟩` are the arrows out of the unit object, and they have a tensor product again.

See more: standard textbooks
Convention: for `n > 0` it is the lax undercategory, given as a double category, as for `under`. -/
def unitUnder : (SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) ⥤
    (SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) :=
  (Functor.whiskeringRight _ _ _).obj (splitFirst n) ⋙ Functor.mapArrowFunctor _ _ ⋙
    (Functor.whiskeringLeft _ _ _).obj fromZero ⋙
      (Functor.whiskeringRight _ _ _).obj (under n ⋙ joinFirst n)

end Published2.Undercategory
