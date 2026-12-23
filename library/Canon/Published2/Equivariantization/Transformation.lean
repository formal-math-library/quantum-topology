/-
The transformation of equivariantizations induced by a transformation of braided G-crossed functors.
-/
import Canon.TensorCat.Gauging.EquivariantFunctor

/-!
# The equivariantization on transformations

A functor of braided `G`-crossed categories induces a functor of the equivariantizations. A
transformation between two such functors induces a transformation between the induced functors.

## Main definition

* `Published2.Equivariantization.transformation τ`: the induced transformation.
-/

namespace Published2.Equivariantization

open CategoryTheory MonoidalCategory TensorCat BraidedGCrossed

universe w w' v v' u u'

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D}

/-- The natural transformation between the functors of equivariantizations induced by two functors
`F` and `F'` of braided `G`-crossed categories that is given by a transformation `τ` from `F` to
`F'`: at an equivariant object `X` it is the morphism `τ_X` of the underlying objects.

See more: dgno-braided-fusion-i p.49
See more: standard textbooks -/
def transformation {F F' : Hom S S'} (τ : Hom₂ F F') :
    F.equivariantFunctor ⟶ F'.equivariantFunctor where
  app X := ⟨τ.app.app X.obj, fun g => by
    have h : (S'.action.F g).map (τ.app.app X.obj) ≫ (F'.η g).inv.app X.obj =
        (F.η g).inv.app X.obj ≫ τ.app.app ((S.action.F g).obj X.obj) := by
      rw [← cancel_epi ((F.η g).hom.app X.obj), reassoc_of% τ.comm g X.obj]
      simp
    change (S'.action.F g).map (τ.app.app X.obj) ≫ (F'.η g).inv.app X.obj ≫
        F'.functor.map (X.u g).hom =
      ((F.η g).inv.app X.obj ≫ F.functor.map (X.u g).hom) ≫ τ.app.app X.obj
    rw [reassoc_of% h, Category.assoc, τ.app.naturality]⟩
  naturality _ _ f := Equivariant.hom_ext (τ.app.naturality f.1)

end Published2.Equivariantization
