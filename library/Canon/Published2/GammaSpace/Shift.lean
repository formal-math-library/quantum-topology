import Canon.Published2.SegalGamma.Smash
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.CategoryTheory.Functor.Currying

/-!
# The shift of a Γ-space by a simplicial finite pointed set

A Γ-space `A` has a value `A(K)` at every simplicial finite pointed set `K`: the diagonal of the
bisimplicial set of the values of `A` at the pointed sets `K_k`.  The values `A(K ∧ ⟨m⟩)` form a
Γ-space again.

## Main definitions

* `Published2.GammaSpace.shift K A`: the shifted Γ-space `A(K ∧ -)`.
-/

universe u

open CategoryTheory HigherCat

namespace Published2.GammaSpace

/-- The **shifted Γ-space** `A^K = A(K ∧ -)` of a Γ-space `A`, for a simplicial finite pointed set
`K`.  It sends `⟨m⟩` to the value of `A` at `K ∧ ⟨m⟩`, the diagonal of a bisimplicial set: its
`k`-simplices are the `k`-simplices of `A(K_k ∧ ⟨m⟩)`.  For the simplicial sphere `K = S^n` the
value at `⟨1⟩` is `A(S^n)`.

See more: standard textbooks
See more: schwede-global-homotopy-theory p.780
See more: schwede-symmetric-spectra p.152
Convention: `A` is a functor to simplicial sets, not asked to be a point at `⟨0⟩`; `K` is a simplicial object of Segal's category `Γ`. -/
def shift (K : SimplexCategoryᵒᵖ ⥤ SegalGamma) (A : SegalGamma ⥤ SSet.{u}) : SegalGamma ⥤ SSet.{u} :=
  Functor.curry.obj (((CategoryTheory.Prod.snd _ _ ⋙ K).prod' (CategoryTheory.Prod.fst _ _) ⋙
    SegalGamma.smash).prod' (CategoryTheory.Prod.snd _ _) ⋙ Functor.uncurry.obj A)

end Published2.GammaSpace
