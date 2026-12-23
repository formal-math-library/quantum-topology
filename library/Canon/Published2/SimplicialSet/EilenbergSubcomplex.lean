import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Eilenberg subcomplexes of a simplicial set
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Published2.SimplicialSet

/-- The `d`-th Eilenberg subcomplex of a simplicial set `X` at a vertex `v`: the simplices of `X`
whose faces of dimension less than `d` are all equal to the degenerate simplex on `v` of that
dimension. In dimensions less than `d` it has no other simplices than these degenerate ones.

See more: standard textbooks -/
def eilenbergSubcomplex (X : SSet.{u}) (v : X _⦋0⦌) (d : ℕ) : X.Subcomplex where
  obj n := {x | ∀ (m : ℕ) (θ : ⦋m⦌ ⟶ n.unop), m < d →
    X.map θ.op x = X.map (⦋m⦌.const ⦋0⦌ 0).op v}
  map τ x hx m θ hm := by
    rw [← Functor.map_comp_apply]
    exact hx m (θ ≫ τ.unop) hm

end Published2.SimplicialSet
