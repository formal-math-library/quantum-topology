import Canon.HigherCat.Core
import Canon.HigherCat.UnderlyingSegal

/-!
# Change of objects

An `(∞, n + 1)`-category `A` and a map `g` from a space `Q` to the space of objects of `A` give an
`(∞, n + 1)`-category with objects the points of `Q` and with the morphisms of `A` between their
images; its functor to `A` is fully faithful.  For an (n+1)-fold Segal space the level of it at
`(a, k)` is the homotopy fibre product of the level of `A` with the power of `Q` by the `a + 1`
vertices.

## Main definitions

* `Published3.changeOfObjects A g`: the change of objects of `A` along `g`.
-/

universe u

namespace Published3

open CategoryTheory Simplicial Opposite HigherCat

variable {n : ℕ}

/-- The degenerate images of the points of `Q` in all the levels `A_{0, k}`. -/
def degenerateImages (A : NUpleSimplicialSpace.{u} (n + 1)) {Q : SSet.{u}} (g : Q ⟶ A.core) :
    (Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj Q ⟶ A.curry _⦋0⦌ where
  app k := g ≫ A.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op
  naturality k k' φ := by
    have h : toZero ((consFunctor n).obj (⦋0⦌, k'.unop)) =
        (consFunctor n).map ((𝟙 ⦋0⦌, φ.unop) :
          ((⦋0⦌, k'.unop) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋0⦌, k.unop)) ≫
        toZero ((consFunctor n).obj (⦋0⦌, k.unop)) := hom_zeroIndex_ext _ _
    refine (Category.id_comp _).trans ?_
    rw [h, op_comp, A.map_comp]
    exact (Category.assoc g _ _).symm

/-- The **change of objects** of an (n+1)-uple simplicial space `A` along a map `g` from a
simplicial set `Q` to the space of objects of `A`: its level at `(a, k)` is the homotopy fibre
product, over the power of `A_{0, k}` by the `a + 1` vertices of `⦋a⦌`, of the vertex map of
`A_{a, k}` and the power of the map `Q ⟶ A_{0, k}` given by `g` and the degeneracies.  So a point of
it is a point of `A_{a, k}` together with a point of `Q` for each of its vertices and a path from
the vertex to the image of this point.

See more: standard notion (Haugseng, The higher Morita category of E_n-algebras; Gepner and Haugseng, Enriched ∞-categories, 5.3)
Convention: the source's `A` is an (n+1)-fold Segal space, whose levels are Kan complexes, so that the path-space fibre products are homotopy pullbacks; elsewhere the same formula is a default. -/
noncomputable def changeOfObjects (A : NUpleSimplicialSpace.{u} (n + 1)) {Q : SSet.{u}}
    (g : Q ⟶ A.core) : NUpleSimplicialSpace.{u} (n + 1) :=
  (joinFirst n).obj (Functor.curry.obj (hoPullbackFunctor
    (Functor.uncurry.map ((vertexMaps n).app A.curry))
    (Functor.uncurry.map ((vertexPowers n).map (degenerateImages A g)))))

end Published3
