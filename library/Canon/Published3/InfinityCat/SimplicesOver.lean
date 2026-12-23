/-
The simplices of a simplicial set with a given last vertex.
-/
import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# The simplices over a vertex

The objects over a vertex `x` of a simplicial set are the edges that end in `x`. In general an
`n`-simplex over `x` is a map to the simplicial set from the join of the `n`-simplex and a point,
which is the simplex of dimension `n + 1`, with the value `x` at the point.

## Main definition

* `Published3.simplicesOver x`: the simplicial set of the simplices with last vertex `x`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Published3

universe u

open AugmentedSimplexCategory

/-- The simplicial set of **simplices over the vertex `x`** of `C`: its `n`-simplices are the
simplices of `C` of dimension `n + 1` whose last vertex is `x`, and the simplicial operators act on
the other vertices.

See more: groth-short-course p.30
Convention: for every simplicial set `C`. -/
def simplicesOver {C : SSet.{u}} (x : C _⦋0⦌) : SSet.{u} where
  obj n := {σ : C.obj (op (tensorObjOf n.unop ⦋0⦌)) // C.map (inr' n.unop ⦋0⦌).op σ = x}
  map {n m} θ := ↾fun σ => ⟨C.map (tensorHomOf θ.unop (𝟙 ⦋0⦌)).op σ.1, by
    have h : inr' m.unop ⦋0⦌ ≫ tensorHomOf θ.unop (𝟙 ⦋0⦌) = 𝟙 _ ≫ inr' n.unop ⦋0⦌ :=
      inr_comp_tensorHom (x₁ := WithInitial.of m.unop) (y₁ := WithInitial.of n.unop) θ.unop
        (𝟙 (WithInitial.of ⦋0⦌))
    rw [← Functor.map_comp_apply, ← op_comp, h, Category.id_comp]
    exact σ.2⟩
  map_id n := by
    ext σ
    have h : tensorHomOf (𝟙 n.unop) (𝟙 ⦋0⦌) = 𝟙 _ :=
      id_tensorHom_id (WithInitial.of n.unop) (WithInitial.of ⦋0⦌)
    change C.map (tensorHomOf (𝟙 n.unop) (𝟙 ⦋0⦌)).op σ.1 = σ.1
    rw [h]
    exact Functor.map_id_apply C _ _
  map_comp {n m l} θ θ' := by
    ext σ
    have h : tensorHomOf (θ'.unop ≫ θ.unop) (𝟙 ⦋0⦌) =
        tensorHomOf θ'.unop (𝟙 ⦋0⦌) ≫ tensorHomOf θ.unop (𝟙 ⦋0⦌) :=
      (congrArg (tensorHomOf _) (Category.id_comp (𝟙 ⦋0⦌)).symm).trans
        (tensorHom_comp_tensorHom (X₁ := WithInitial.of l.unop) (Y₁ := WithInitial.of m.unop)
          (Z₁ := WithInitial.of n.unop) θ'.unop (𝟙 (WithInitial.of ⦋0⦌)) θ.unop (𝟙 _)).symm
    change C.map (tensorHomOf (θ'.unop ≫ θ.unop) (𝟙 ⦋0⦌)).op σ.1 = C.map _ (C.map _ σ.1)
    rw [h]
    exact Functor.map_comp_apply C _ _ _

end Published3
