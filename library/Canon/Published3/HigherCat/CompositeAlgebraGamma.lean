/-
The Γ-object of composite algebras of a symmetric monoidal infinity-category.
-/
import Canon.HigherCat.AlgGamma
import Canon.InfinityCat.DeltaOfSymmetric
import Canon.InfinityCat.RelativeTensor

/-!
# The `Γ`-object of composite algebras

The powers of a symmetric monoidal infinity-category `q` have composite algebras of every shape,
which form `(n + 1)`-uple simplicial spaces.  Together they form a functor on Segal's category
`Γ`, which carries the symmetric monoidal structure of the Morita category of `q`.

## Main definitions

* `Published3.IsCompositeAlgebraGamma q n Y`: `Y` is the `Γ`-object of composite algebras of `q`.
-/

universe u

open CategoryTheory SSet Simplicial HigherCat InfinityCat

namespace Published3

/-- A functor `Y` from Segal's category `Γ` to `(n + 1)`-uple simplicial spaces *is the
`Γ`-object of composite algebras* of `q : V ⟶ N(Fin_*)`, with `n` compatible multiplications, if
`q` is a symmetric monoidal infinity-category whose underlying monoidal infinity-category has
good relative tensor products, and

* the space of `Y⟨m⟩` at the level `(I, [j])` is the space of chains of `j` composable maps of
  composite algebras of shape `I` in the `m`-th power of `q`;
* the structure maps of `Y⟨m⟩` restrict algebras along the maps of shapes and compose chains, and
  the maps of `Y` in `⟨m⟩` are induced by the maps between the powers of `q`, that is by its
  tensor product.

For `I = ([0], …, [0])` a composite algebra is an algebra with `n` compatible multiplications, and
for `I = ([1], …, [1])` it is an iterated bimodule: the completion of the fold Segal spaces
underlying `Y` is the Morita category of `q` with its symmetric monoidal structure.

Convention: `Y` is described up to isomorphism, and that it exists is no part of the notion.

See more: R. Haugseng, The higher Morita category of `Eₙ`-algebras (2017)
See more: standard textbooks -/
def IsCompositeAlgebraGamma {V : SSet.{u}} (q : V ⟶ NFin.{u}) (n : ℕ)
    (Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) : Prop :=
  InfinityCat.IsSymmetricMonoidal q ∧
    (∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r) ∧
    IsAlgGamma q n Y

end Published3
