import Canon.HigherCat.PostnikovTower

/-!
# Simplicial spaces with truncated mapping spaces

The mapping spaces of a Segal space, regarded as an ∞-category, may have homotopy groups in every
degree. An ∞-category whose mapping spaces have none above degree `j` is a (j+1,1)-category. For
`j = 0` the mapping spaces are sets up to homotopy, and the ∞-category is an ordinary category.

## Main definitions

* `Published2.SegalSpace.HasTruncatedHoms j X`: the mapping spaces of `X` are `j`-types.
-/

universe u

open CategoryTheory Opposite

namespace Published2.SegalSpace

open HigherCat HigherCat.NUpleSimplicialSpace

/-- The mapping spaces of a simplicial space `X` are *`j`-types* when for all objects `x` and `y`
of `X` the mapping space from `x` to `y` is weakly homotopy equivalent to a Kan complex that has no
homotopy groups above degree `j`. An ∞-category with this property is a (j+1,1)-category: it has no
non-trivial morphisms above dimension `j + 1`.

See more: gepner-haugseng-enriched p.74
Convention: an ∞-category is taken as a Segal space, but the condition is stated for every simplicial space; `j ≥ 0`, and the source's `n` is `j + 1`. -/
def HasTruncatedHoms (j : ℕ) (X : NUpleSimplicialSpace.{u} 1) : Prop :=
  ∀ x y : X.Obj, ∃ (K : SSet.{u}) (f : (X.homSpace x y).obj (op (zeroIndex 0)) ⟶ K),
    IsWeakEquivalence f ∧ IsTruncatedSpace j K

end Published2.SegalSpace
