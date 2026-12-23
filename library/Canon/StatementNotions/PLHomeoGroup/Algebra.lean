/-
The differential graded algebra of chains on the homeomorphisms of a piecewise-linear manifold.
-/
import Canon.StatementNotions.PLHomeoGroup
import Canon.StatementNotions.SimplicialMonoidChains

/-!
# The algebra of chains on the homeomorphisms of a manifold

The chains on the homeomorphisms of a manifold that fix its boundary form a differential graded
algebra: homeomorphisms are composed for each parameter.

## Main definitions

* `PLBlob.homeoMonoid X`: the simplicial monoid of the families of homeomorphisms of `X` that fix
  the boundary.
-/

open CategoryTheory Function StatementNotions.SimplicialMonoid

universe w

noncomputable section

namespace PLBlob

variable {k : ℕ} (X : Manifold (k + 1))

namespace homeoSimplices

variable {X} {j : SimplexCategoryᵒᵖ}

/-- Simplices of homeomorphisms that fix the boundary are composed for each parameter. -/
instance : Monoid ((homeoSimplices X X 1).obj j) where
  mul σ τ := mk (fun t => eval σ t ∘ eval τ t) ((isPLFamily_eval σ).comp (isPLFamily_eval τ))
    (fun t => (bijective_eval σ t).comp (bijective_eval τ t)) fun t x =>
      (congrArg _ (eval_incl τ t x)).trans (eval_incl σ t x)
  one := mk (fun _ => id) isPL_id.isPLFamily (fun _ => bijective_id) fun _ _ => rfl
  mul_assoc _ _ _ := ext <| funext fun _ => rfl
  one_mul _ := ext <| funext fun _ => rfl
  mul_one _ := ext <| funext fun _ => rfl

end homeoSimplices

/-- The simplicial monoid of the simplices of homeomorphisms of `X` that fix the boundary. -/
def homeoMonoid : SimplicialObject MonCat.{0} where
  obj j := .of ((homeoSimplices X X 1).obj j)
  map θ := MonCat.ofHom
    { toFun := (homeoSimplices X X 1 : SSet).map θ
      map_one' := homeoSimplices.ext <| funext fun _ => rfl
      map_mul' _ _ := homeoSimplices.ext <| funext fun _ => rfl }
  map_id _ := MonCat.ext fun σ => congr($((homeoSimplices X X 1 : SSet).map_id _) σ)
  map_comp _ _ := MonCat.ext fun σ => congr($((homeoSimplices X X 1 : SSet).map_comp _ _) σ)

/-- The chains on the homeomorphisms of `X` that fix the boundary form a differential graded
algebra, with the composition of homeomorphisms as product. -/
instance (K : Type w) [CommRing K] : MonObj (homeoChains K X X 1) :=
  ((chainAlgebra.{0, w} K).obj (homeoMonoid X)).mon

end PLBlob

end
