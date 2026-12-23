import Canon.RepresentationTheory.GeometricLanglands.SpectralDecomposition
import Canon.RepresentationTheory.GeometricLanglands.SpectralDecomposition.Sanity
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Defs

open CategoryTheory MonoidalCategory GeometricLanglands

noncomputable section

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.SpectralDecomposition

/-- The group `ℤ/2`, written multiplicatively. -/
abbrev C2 : Type := Multiplicative (ZMod 2)

/-- The identity `Rep(ℤ/2)`-family of functors `Rep(ℤ/2) → Vect_ℚ`: target
`I ↦ Vect ⊗ Rep(ℤ/2)^{⊗I} = Rep((ℤ/2)^I)`, components identities, squares identities.
See more: agkrrv-restricted-variation, §8.4.6, unnumbered. -/
def idFamily : HFamily ℚ C2 (repPowers.{0} ℚ C2) where
  app _ := 𝟭 _
  naturality _ := Iso.refl _
  naturality_id _ _ := rfl
  naturality_comp _ _ _ := rfl

/-- The identity `Rep(ℤ/2)`-family of actions of `Rep(ℤ/2)` on `Vect_ℚ`: the components are the
identity monoidal functors of `Rep((ℤ/2)^I)`, the commutativity squares identities.
See more: agkrrv-restricted-variation, §8.4.1, unnumbered. -/
def idActions : HFamilyOfActions ℚ C2 (repPowers.{0} ℚ C2) where
  app _ := 𝟭 _
  naturality _ := Iso.refl _
  naturality_id _ _ := rfl
  naturality_comp _ _ _ := rfl
  monoidal _ := inferInstanceAs (𝟭 _).Monoidal
  naturality_isMonoidal _ := { }

/-- The trivial group homomorphism `1^I → (ℤ/2)^I`. -/
def unitHom (I : Type) : (I → PUnit.{1}) →* (I → C2) := 1

/-- The fibre-functor family `Rep((ℤ/2)^I) ⥤ Rep(1^I) = Vect^{⊗I}`: restriction to the trivial
subgroup (forget the action), a `Vect`-family of functors `Rep(ℤ/2) → Vect_ℚ`.
See more: agkrrv-restricted-variation, §8.4.6, unnumbered. -/
def fibreFamily : HFamily ℚ C2 (repPowers.{0} ℚ PUnit.{1}) where
  app I := Rep.resFunctor (unitHom I.as)
  naturality _ := Iso.refl _
  naturality_id _ _ := rfl
  naturality_comp _ _ _ := rfl

end RT.Witnesses.RepresentationTheory.GeometricLanglands.SpectralDecomposition
