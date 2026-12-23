import Canon.HigherCat.Adjoints

/-!
# Morphisms with adjoints in n-fold Segal spaces

A morphism `f` of an n-fold Segal space has adjoints when it has a left and a right adjoint, whose
units and counits are morphisms one dimension up. When every `j`-morphism has adjoints, the space
admits adjoints for `j`-morphisms (`HigherCat.AdmitsAdjoints`).

Which 1-morphism is left adjoint to which is said in the homotopy 2-category
`CobordismLurie.HomotopyBicategory`, by Mathlib's `CategoryTheory.Bicategory.Adjunction`.

## Main definitions

* `Published3.SegalSpace.HasAdjointsAt j X f`: the `j`-morphism `f` has adjoints on both sides.
-/

universe u

open CategoryTheory Simplicial HigherCat

namespace Published3.SegalSpace

/-- The `j`-morphism `f` of an n-fold Segal space `X` has both a left adjoint and a right adjoint,
with `(j + 1)`-morphisms as units and counits: it is on the right of one pair of adjoint
`j`-morphisms and on the left of another (`AdmitsAdjoints.IsAdjointPair`). That relation tells the
adjoints of `f` up to automorphisms of their ends, so this says that `f` has adjoints and not which
they are. For `j = N` the `(N + 1)`-morphisms are the paths in the space of `N`-morphisms. For
`j = 0` and for `j > N` the bisimplicial space is constant in its first direction, and every `f` has
adjoints.

See more: lurie-classification-tft-cobordism-hypothesis p.41
Convention: stated for every n-uple simplicial space, in the bisimplicial space of its `j`-morphisms and `(j + 1)`-morphisms; the sources and targets are not fixed beforehand and may move along invertible `j`-morphisms, which leaves open what is adjoint to what but not, in a complete n-fold Segal space, which `j`-morphisms have adjoints; default outside `0 < j ≤ N`: true for every `f` if `j = 0` or `j > N`; for `j = N` the `(N + 1)`-morphisms are paths. -/
def HasAdjointsAt {N : ℕ} (j : ℕ) (X : NUpleSimplicialSpace.{u} N)
    (f : (((X.cells j) _⦋1⦌) _⦋0⦌) _⦋0⦌) : Prop :=
  (∃ l, AdmitsAdjoints.IsAdjointPair (X.cells j) l f) ∧
    ∃ r, AdmitsAdjoints.IsAdjointPair (X.cells j) f r

end Published3.SegalSpace
