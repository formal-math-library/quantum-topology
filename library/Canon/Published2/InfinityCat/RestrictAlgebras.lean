import Canon.Lemmas.Links2.InfinityCat.RestrictAlgebras

/-!
# Restriction of algebras along maps of ∞-operads

A map of ∞-operads from `O'` to `O` makes every `O`-algebra an `O'`-algebra.  For example, a
commutative algebra has an underlying associative algebra and an underlying object.

## Main definition

* `Published2.restrictAlgebras hF q`: the restriction of algebras along the map `F` of ∞-operads.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat

namespace Published2

variable {O O' P : SSet.{u}} {p : O ⟶ NFin.{u}} {p' : O' ⟶ NFin.{u}} {F : O' ⟶ O}

/-- The *restriction functor* from the `O`-algebras in `P` to the `O'`-algebras in `P` along a map
`F` of ∞-operads from `O'` to `O`: an algebra, which is a functor from `O` to `P`, is composed with
`F`.

See more: lurie-ha p.316
Convention: `P` is any ∞-operad; in the source it is a symmetric monoidal ∞-category. -/
noncomputable def restrictAlgebras (hF : IsOperadMap p' p F) (q : P ⟶ NFin.{u}) :
    (operadAlgebras p q : SSet.{u}) ⟶ operadAlgebras p' q :=
  Subcomplex.lift ((operadAlgebras p q).ι ≫ (MonoidalClosed.pre F).app P) (range_pre_le_operadAlgebras hF q)

end Published2
