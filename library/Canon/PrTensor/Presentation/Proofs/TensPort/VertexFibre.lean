import Canon.Other.Proofs.HigherCategory.SegalSpace.Basic

/-!
# Homotopy fibres over tuples of objects

For a simplicial space `X` and objects `x₀, …, x_a` the homotopy fibre of the vertex map
`X_a ⟶ X₀ × … × X₀` over `(x₀, …, x_a)` is modelled by simplices of `X_a` with a path in `X₀` from
each `xᵢ` to the `i`-th vertex.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace BraidedDualizability.BrTensModel.Universe

open Canon

namespace SimplicialSpace

open Canon.SimplicialSpace

variable (X : SimplicialSpace.{w})

/-- The `l`-simplices of the simplicial homotopy fibre, in its path space model, of the vertex map
`X_a ⟶ X₀ × … × X₀` over a tuple of objects: a simplex `σ` of `X_a` and, for each vertex `i`, a
family of paths `Δ[l] ⊗ Δ[1] ⟶ X₀` which is `xᵢ` at time `0` and the `i`-th vertex of `σ` at
time `1`.


-/
@[ext]
structure VertexFibreSimplex {a : SimplexCategory} (x : Fin (a.len + 1) → (X _⦋0⦌) _⦋0⦌)
    (l : SimplexCategoryᵒᵖ) where
  /-- The simplex of `X_a`. -/
  simplex : (X.obj (op a)).obj l
  /-- The families of paths. -/
  path : Fin (a.len + 1) → (SSet.stdSimplex.obj l.unop ⊗ Δ[1] ⟶ X _⦋0⦌)
  path_zero : ∀ i, SSet.ι₀ ≫ path i = SSet.const (x i)
  path_one : ∀ i, SSet.ι₁ ≫ path i =
    SSet.yonedaEquiv.symm ((X.map (SimplexCategory.const ⦋0⦌ a i).op).app l simplex)

/-- The homotopy fibre of `X_a ⟶ X₀ × … × X₀` over a tuple of objects. For `a = 1` it is the
space `{x} ×ʰ X₁ ×ʰ {y}` of morphisms from `x` to `y`.


-/
def vertexFibre {a : SimplexCategory} (x : Fin (a.len + 1) → (X _⦋0⦌) _⦋0⦌) : SSet.{w} where
  obj l := (VertexFibreSimplex X) x l
  map {l l'} θ := ↾fun s ↦
    { simplex := (X.obj (op a)).map θ s.simplex
      path := fun i ↦ SSet.stdSimplex.map θ.unop ▷ Δ[1] ≫ s.path i
      path_zero := fun i ↦ by simp [SSet.ι₀_comp_assoc, s.path_zero]
      path_one := fun i ↦ by
        rw [SSet.ι₁_comp_assoc, s.path_one, NatTrans.naturality_apply]
        exact SSet.yonedaEquiv_symm_naturality_left θ.unop _ }
  map_id l := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ VertexFibreSimplex.ext ?_ (funext fun i ↦ ?_)
    · exact Functor.map_id_apply _ _ _
    · exact (congrArg (· ▷ Δ[1] ≫ s.path i) (SSet.stdSimplex.map_id _)).trans
        (by rw [id_whiskerRight]; exact Category.id_comp _)
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ VertexFibreSimplex.ext ?_ (funext fun i ↦ ?_)
    · exact Functor.map_comp_apply _ _ _ _
    · exact (congrArg (· ▷ Δ[1] ≫ s.path i) (SSet.stdSimplex.map_comp θ'.unop θ.unop)).trans
        (by rw [comp_whiskerRight]; exact Category.assoc _ _ _)

end SimplicialSpace

end BraidedDualizability.BrTensModel.Universe
