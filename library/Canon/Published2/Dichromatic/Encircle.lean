/-
A strand encircled by the image of the Kirby colour.
-/
import Canon.Published2.RibbonCategory.Encircle
import Canon.TensorCat.Pivotal
import Canon.TensorCat.Simples

/-!
# A strand encircled by the image of the Kirby colour

The Kirby colour `Ω_C = ∑ (dim X) X` of a spherical fusion category `C` is a formal combination of
its simple objects. A functor `F : C ⥤ D` into a ribbon category carries it to the colour
`FΩ_C = ∑ (dim X) FX`, and a loop of this colour around a strand is the same combination of the
loops coloured by the objects `FX`. In the dichromatic invariant it stands for a 2-handle.

## Main definition

* `Published2.Dichromatic.encircle k θ F Y`: the strand `Y` encircled by `FΩ_C`.
-/

namespace Published2.Dichromatic

universe w v v' u u'

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]

/-- The endomorphism of the object `Y` of `D` drawn as a vertical strand `Y` **encircled by
`FΩ_C`**, the image of the Kirby colour of `C` under `F`: the sum, over the simple objects `X` of
`C`, one from each isomorphism class, of `dim X` times the strand `Y` with a loop around it coloured
`FX`.

See more: barenz-barrett-dichromatic-state-sum p.22
See more: barenz-barrett-dichromatic-state-sum p.13 ; barenz-barrett-dichromatic-state-sum p.14
Convention: `D` is a ribbon category when `θ` is its twist, and `C` a spherical fusion category, as in the source; outside fusion categories a dimension that is no scalar counts as zero, and so does a sum with infinitely many non-zero terms. Strand and loop have linking number `1`. -/
noncomputable def encircle (θ : 𝟭 D ≅ 𝟭 D) (F : C ⥤ D) (Y : D) : Y ⟶ Y :=
  ∑ᶠ a : SimpleClass C,
    PivotalCategoryB.scalarDim k a.out • RibbonCategory.encircle θ (𝟙 (F.obj a.out)) Y

end Published2.Dichromatic
