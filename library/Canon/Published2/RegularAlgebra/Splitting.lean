/-
The tensor square of the regular algebra of a finite group is a sum of copies of the algebra.
-/
import Canon.Lemmas.Links2.RegularAlgebra.Galois

/-!
# The Galois property of the regular algebra

An algebra `A` on which a finite group `G` acts by automorphisms is a Galois algebra if the maps
`a ⊗ b ↦ a * g b` for the elements `g` of the group make `A ⊗ A` the direct sum of copies of `A`.
The regular algebra of `G`, on which `G` acts by right translations, has this property: functions on
`G × G` are sums of functions on the graphs of the right translations.

## Main definitions

* `Published2.RegularAlgebra.splitting k G`: the splitting of `A ⊗ A` into copies of `A`.
-/

open CategoryTheory Limits MonoidalCategory

universe u

namespace Published2.RegularAlgebra

/-- **The Galois splitting of the regular algebra** `A` of a finite group `G`: in the category of
representations of `G`, the object `A ⊗ A` is the direct sum of copies of `A`, one for each element
`g` of the group.  The projection to the copy `g` is `a ⊗ b ↦ a * r g b` with the right translation
`r g`, the restriction of functions on `G × G` to the pairs `(x, x g)`.

See more: standard textbooks -/
noncomputable def splitting (k : Type u) [Field k] (G : Type u) [Group G] [Fintype G] :
    LimitBicone fun _ : G => (Rep.regularAlgebra k G).X where
  bicone :=
    { pt := (Rep.regularAlgebra k G).X ⊗ (Rep.regularAlgebra k G).X
      π := restrict k G
      ι := extend k G
      ι_π := fun g h => by
        classical
        rw [extend_restrict]
        simp }
  isBilimit := isBilimitOfTotal _ (sum_restrict_extend k G)

end Published2.RegularAlgebra
