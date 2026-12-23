import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.HigherCat.SegalSpace
import Mathlib.CategoryTheory.Elements

/-!
# The mapping space as a functor

A map of simplicial spaces takes the arrows from `x` to `y` to arrows between the images of `x` and
of `y`. So the mapping space is a functor of a simplicial space together with two objects of it.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

namespace Published2.SegalSpace

/-- The pairs of objects of a simplicial space, as a functor. -/
def objectPairs : SimplicialObject SSet.{u} ⥤ Type u where
  obj X := (X _⦋0⦌) _⦋0⦌ × (X _⦋0⦌) _⦋0⦌
  map φ := ↾fun p ↦ ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) p.1, (φ.app (op ⦋0⦌)).app (op ⦋0⦌) p.2)

/-- The functor that takes a simplicial space `X` with two objects `x` and `y` to the mapping space
`map_X(x, y)`, the space of arrows from `x` to `y`. A map `φ : X ⟶ Y` of simplicial spaces that
takes `x` and `y` to `x'` and `y'` induces the map `map_X(x, y) ⟶ map_Y(x', y')` that takes an
arrow to its image.

See more: rezk-model-homotopy-theory p.16
See more: rezk-model-homotopy-theory p.11
Convention: the mapping space is the homotopy fibre of the source and target map, as a space of arrows with two paths; the source takes the fibre, for Segal spaces for which this map is a fibration. -/
noncomputable def mappingSpace : objectPairs.{u}.Elements ⥤ SSet.{u} where
  obj p := mapSpace p.1 p.2.1 p.2.2
  map {p q} φ := hoPullback.map (φ.1.app (op ⦋1⦌)) (𝟙 _) (φ.1.app (op ⦋0⦌) ⊗ₘ φ.1.app (op ⦋0⦌))
    (by ext : 1 <;> simp)
    (by ext : 1 <;> simp [SSet.const_comp, ← congrArg Prod.fst φ.2, ← congrArg Prod.snd φ.2] <;>
      rfl)
  map_id p := hoPullback.hom_ext (by simp [mapSpace]) (by simp [mapSpace]) (by simp [mapSpace])
  map_comp φ ψ := hoPullback.hom_ext (by simp [mapSpace]) (by simp [mapSpace])
    (by simp [mapSpace, ← tensorHom_comp_tensorHom])

end Published2.SegalSpace
