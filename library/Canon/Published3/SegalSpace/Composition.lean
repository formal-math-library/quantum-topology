import Canon.HigherCat.HoCat
import Canon.Lemmas.Links3.SegalSpace.MappingSpace

/-!
# Compositions in a Segal space

Two arrows of a Segal space with a common object in the middle have no composite, but they have
compositions: triangles with these two sides. The results of any two compositions are homotopic, so
that the classes of arrows are the morphisms of a category, the homotopy category.

## Main definitions

* `Published3.SegalSpace.Composition f g h`: the compositions of `f` and `g` with result `h`.
* `Published3.SegalSpace.arrowClass f`: the class of an arrow in the homotopy category.
-/

universe u

open CategoryTheory Simplicial HigherCat HigherCat.NUpleSimplicialSpace

namespace Published3.SegalSpace

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- The compositions, with result `h`, of an arrow `f` from `x` to `y` and an arrow `g` from `y`
to `z`: the points of the mapping space `map_X(x, y, z)`, triangles, that have `f` as the side from
`x` to `y`, `g` as the side from `y` to `z` and `h` as the side from `x` to `z`.

See more: rezk-model-homotopy-theory p.12
Convention: stated for every (n+1)-uple simplicial space, the triangles being taken in the first direction; the source's Segal spaces are the case n = 0. -/
def Composition {x y z : X.Obj} (f : (mappingSpace X x y).Obj) (g : (mappingSpace X y z).Obj)
    (h : (mappingSpace X x z).Obj) : Type u :=
  {k : (chainSpace X ![x, y, z]).Obj //
    objMap (chainSpace.restrict (SimplexCategory.δ 2) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) k = f ∧
    objMap (chainSpace.restrict (SimplexCategory.δ 0) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) k = g ∧
    objMap (chainSpace.restrict (SimplexCategory.δ 1) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) k = h}

/-- The class `[f]` of an arrow `f` from `x` to `y`, a morphism from `x` to `y` of the homotopy
category.

See more: rezk-model-homotopy-theory p.13 -/
noncomputable def arrowClass {x y : X.Obj} (f : (mappingSpace X x y).Obj) :
    hoCat.mk x ⟶ hoCat.mk y :=
  hoCat.homOfEdge f.1 ((mem_level_zero_iff _ _ _).1 f.2 0) ((mem_level_zero_iff _ _ _).1 f.2 1)

end Published3.SegalSpace
