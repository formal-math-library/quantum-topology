import Canon.InfinityFoundations.KanExtension

/-!
# The tautological cone on an overcategory

The objects of the overcategory `C_{/x}` are the morphisms of `C` that end at `x`.  Together these
morphisms form a cone on the projection `C_{/x} ⟶ C` whose cone point is `x`.

## Main definitions

* `Published2.InfinityCat.sliceOverVertexCone x`: this cone.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial

namespace Published2.InfinityCat

/-- The *tautological cone* on the overcategory `C_{/x}` of an object `x`: the natural
transformation from the projection `C_{/x} ⟶ C` to the constant functor at `x` whose component at
an object of `C_{/x}`, which is a morphism of `C` ending at `x`, is that morphism.

See more: lurie-htt p.289
Convention: a cone on a diagram `K ⟶ C` is a map `K ⊗ Δ[1] ⟶ C` that is constant on the end `1`, in place of a map out of the join of `K` with a point. -/
noncomputable def sliceOverVertexCone {C : SSet.{u}} (x : C _⦋0⦌) :
    SSet.sliceOverVertex x ⊗ Δ[1] ⟶ C :=
  InfinityFoundations.sliceOverCone x

end Published2.InfinityCat
