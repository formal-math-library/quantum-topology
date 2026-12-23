import Canon.AlgebraicTopology.TQFT.Extended.Cone
import Mathlib.CategoryTheory.Monoidal.Types.Basic

open CategoryTheory MonoidalCategory

namespace QT.Witnesses.AlgebraicTopology.TQFT.Extended.Cone

open CategoryTheory.MonoidalCone

/-- The 1-morphism `Bool → Bool` of the cone `Cn(𝟭_Type)` with parameter object `c = Bool` and
`η : c × Bool → Bool`, `(c, x) ↦ c xor x`: the Bool-parametrised family of bit flips. -/
def xorHom : Hom (𝟭 (Type)) Bool Bool :=
  ⟨Bool, TypeCat.ofHom fun p : Bool × Bool => xor p.1 p.2⟩

/-- The 1-morphism `Bool → Bool` of `Cn(𝟭_Type)` with parameter `Bool` and
`η : (c, x) ↦ (not c) xor x`. -/
def notXorHom : Hom (𝟭 (Type)) Bool Bool :=
  ⟨Bool, TypeCat.ofHom fun p : Bool × Bool => xor (!p.1) p.2⟩

/-- The 2-morphism `xorHom → notXorHom` of `Cn(𝟭_Type)` given by the parameter map
`φ = not : Bool → Bool`, which is not an identity: `η' ∘ (φ × Bool) = η`. -/
def notHom₂ : Hom₂ xorHom notXorHom where
  map := TypeCat.ofHom fun b : Bool => !b
  w := by
    ext ⟨c, x⟩
    change Bool at c
    show xor (!!c) x = xor c x
    cases c <;> rfl

/-- The parameter map of `notHom₂` is not the identity of `Bool`. -/
theorem notHom₂_map_true : notHom₂.map true = false :=
  rfl

end QT.Witnesses.AlgebraicTopology.TQFT.Extended.Cone
