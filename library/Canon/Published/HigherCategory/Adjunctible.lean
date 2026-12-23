import Canon.HigherCat.Adjoints

/-!
# Adjunctible morphisms of higher categories

A 1-morphism of a 2-category can have a left adjoint and a right adjoint.  The left adjoint can
have a left adjoint again, the right adjoint a right adjoint, and so on.  A 1-morphism for which
this goes on without end in both directions is *adjunctible*.  In an `(∞, N)`-category the adjoints
of a `k`-morphism are taken in the homotopy bicategory of the `k`-morphisms and the
`(k + 1)`-morphisms.

## Main definitions

* `Published.HigherCategory.IsAdjunctible Y f`: the 1-morphism `f` of `Y` is adjunctible.
-/

universe u

open CategoryTheory Simplicial

namespace Published.HigherCategory

/-- The 1-morphism `f` of an `(∞, 2)`-category `Y` is **adjunctible**: it has a left adjoint,
which has a left adjoint, and so on, and it has a right adjoint, which has a right adjoint, and so
on.  In other words there is a family of 1-morphisms `g n`, indexed by the integers, with
`g 0 = f` and `g n` left adjoint to `g (n + 1)` for every `n`.

Here `Y` is a bisimplicial space, whose first direction composes the 1-morphisms and whose second
direction composes the 2-morphisms, and adjoints are taken in its homotopy bicategory, by
`HigherCat.AdmitsAdjoints.IsAdjointPair`.  A `k`-morphism of an `(∞, N)`-category `X`, where
`0 < k`, is adjunctible when it is so in the bisimplicial space `X.cells k` of its `k`-morphisms
and `(k + 1)`-morphisms.

See more: johnson-freyd-scheimbauer-oplax-transformations p.58
Convention: stated for every bisimplicial space, the `(∞, 2)`-categories being the complete 2-fold Segal spaces; the adjoints without end are one family indexed by the integers, each member left adjoint to the next. -/
def IsAdjunctible (Y : SimplicialObject (SimplicialObject SSet.{u}))
    (f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌) : Prop :=
  ∃ g : ℤ → ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌,
    g 0 = f ∧ ∀ n, HigherCat.AdmitsAdjoints.IsAdjointPair Y (g n) (g (n + 1))

end Published.HigherCategory
