/-
The localising maps of complete n-fold Segal spaces.
-/
import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Globular
import Canon.HigherCat.NUple

/-!
# The localising maps of complete `n`-fold Segal spaces

The complete `n`-fold Segal spaces, the models of `(∞, n)`-categories, are the fibrant objects of a
localisation of the category of `n`-fold simplicial spaces.

## Main definition

* `Published3.SegalSpace.localizingMaps n`: the maps at which one localises.
-/

open CategoryTheory HigherCat

namespace Published3.SegalSpace

/-- The **localising maps** of complete `n`-fold Segal spaces: a class of maps of `n`-fold
simplicial spaces. Let `Y_m` be the simplicial space represented by `m`, with discrete levels. There
are maps of three kinds.

* Segal maps: `Y_c ⊠ φ_{a,b}`, where `φ_{a,b} : Y_[a] ⊔_{Y_[0]} Y_[b] ⟶ Y_[a+b]` is placed in one of
  the `n` directions, and `c` is an index for the other directions.
* Completeness maps: `Y_c ⊠ x`, where `x : E ⟶ Y_[0]` is the map from the nerve of the groupoid with
  two isomorphic objects to the point.
* Globular maps: `Y_m ⟶ Y_m'`, where `m'` has `[0]` in place of all entries after the first `[0]` of
  the index `m`.

See more: grady-pavlov-extended-field-theories-local p.10
See more: grady-pavlov-extended-field-theories-local p.11
Convention: for simplicial presheaves on the category of indices `Δ^{×n}` alone; the source has two more factors, which come with maps of their own. -/
noncomputable def localizingMaps (n : ℕ) : MorphismProperty (NUpleSimplicialSpace.{0} n) :=
  (⨆ k : Fin n, MorphismProperty.externalProducts
    (Multisimplex.restrict ({k}ᶜ : Set (Fin n))).op (Pi.eval (fun _ => SimplexCategory) k).op
    discreteCorepr SimplicialPresheaf.rezkLocalizingMaps) ⊔
    MorphismProperty.ofHoms (Multisimplex.globularMap (d := n))

end Published3.SegalSpace
