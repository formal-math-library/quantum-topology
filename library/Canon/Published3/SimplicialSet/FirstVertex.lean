/-
The first vertex map of a simplicial set.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# The first vertex map

The simplices of a simplicial set `X` are the objects of the category `X.Elements`, in which a
morphism from `x` to `y` is a simplicial operator that takes `x` to `y`.  The first vertices of the
simplices of a chain in this category are the vertices of a simplex of `X`.  This gives a map from
the nerve of the category to `X`.

## Main definitions

* `Published3.firstVertexFunctor m`: the functor that sends a simplex of `Δ[m]` to its first vertex.
* `Published3.firstVertexMap X`: the map `nerve X.Elements ⟶ X`.
-/

namespace Published3

open CategoryTheory Simplicial

universe u

/-- The **first vertex functor** from the category of elements of the standard simplex `Δ[m]` to the
linearly ordered set `{0, …, m}`: it sends a simplex, which is a monotone map
`{0, …, n} → {0, …, m}`, to the image of `0`.  The first vertex of a face is at least that of the
simplex.

See more: standard notion (dual of the last vertex map, Lurie, Higher Topos Theory, Section 4.2.3)
Convention: in the category of elements a morphism leads from a simplex to its faces; it is the opposite of the category of simplices. -/
def firstVertexFunctor (m : ℕ) : (Δ[m] : SSet.{u}).Elements ⥤ Fin (m + 1) where
  obj x := SSet.stdSimplex.asOrderHom x.2 0
  map {x y} f := homOfLE <| by
    rw [← f.2]
    exact (SSet.stdSimplex.asOrderHom x.2).monotone (Fin.zero_le _)

/-- The **first vertex map** of a simplicial set `X`, from the nerve of its category of elements to
`X`.  A simplex of the nerve is a chain `x₀ ⟶ x₁ ⟶ ⋯ ⟶ xₙ` of simplices of `X`, where `xᵢ` is the
image of `x₀` under a monotone map `gᵢ` from the vertices of `xᵢ` to those of `x₀`.  It goes to the
image of `x₀` under the monotone map `i ↦ gᵢ 0`: the simplex whose vertices are the first vertices
of `x₀, …, xₙ`.

See more: bokstedt-madsen-cobordism-category-waldhausen p.18 ; bokstedt-madsen-cobordism-category-waldhausen p.17
Convention: `X` has no topology; the category of elements is the opposite of the category of simplices, so a chain runs from a simplex to its faces, in the source from the faces to the simplex. -/
def firstVertexMap (X : SSet.{u}) : nerve X.Elements ⟶ X where
  app n := ↾fun x : ComposableArrows X.Elements n.unop.len => X.map (SimplexCategory.mkHom
    { toFun i := (x.map (homOfLE (Fin.zero_le i))).1.unop.toOrderHom 0
      monotone' i j h := by
        have h1 := x.map_comp (homOfLE (Fin.zero_le i)) (homOfLE h)
        rw [homOfLE_comp] at h1
        simp only [h1]
        exact (x.map (homOfLE (Fin.zero_le i))).1.unop.toOrderHom.monotone (Fin.zero_le _) }).op
      (x.obj 0).2
  naturality n k θ := by
    refine ConcreteCategory.hom_ext _ _ fun (x : ComposableArrows X.Elements n.unop.len) => ?_
    change X.map _ (x.obj (θ.unop.toOrderHom 0)).2 = X.map θ (X.map _ (x.obj 0).2)
    rw [← (x.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))).2]
    refine (X.map_comp_apply _ _ _).symm.trans
      ((congrArg (fun φ => X.map φ (x.obj 0).2) ?_).trans (X.map_comp_apply _ _ _))
    refine Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
    have h1 := x.map_comp (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))
      (homOfLE (θ.unop.toOrderHom.monotone (Fin.zero_le i)))
    exact congrArg (fun f => f.1.unop.toOrderHom 0) h1.symm

end Published3
