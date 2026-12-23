import Canon.HigherCat.Equivariant

/-!
# Fixed points of a simplicial set with an action of a simplicial group
-/

open CategoryTheory Simplicial HigherCat

universe u

namespace Published2.HomotopyFixedPoints

/-- The fixed points `X^G` of a simplicial monoid `G` acting on a simplicial set `X`: the simplices
of `X` that are fixed, with all their faces and degeneracies, by every simplex of `G` of the same
dimension. These are the equivariant maps to `X` from a point and from the standard simplices, on
which `G` acts trivially.

See more: schwede-symmetric-spectra p.432
See more: standard textbooks -/
def fixedPoints (G X : SSet.{u}) [MonObj G] [ModObj G X] : X.Subcomplex where
  obj n := {x | ∀ (c : SimplexCategoryᵒᵖ) (b : n ⟶ c) (g : G.obj c),
    smulApp G X g (X.map b x) = X.map b x}
  map θ x hx c b g := by
    rw [← Functor.map_comp_apply]
    exact hx c (θ ≫ b) g

end Published2.HomotopyFixedPoints
