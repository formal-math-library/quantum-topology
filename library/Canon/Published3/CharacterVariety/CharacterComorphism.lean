import Canon.CharacterVariety.IdealPoint

/-!
# The comorphism of the map from representations to characters

The map that sends a representation of a group `G` in `SLₙ(ℂ)` to its character is a morphism from
the variety of representations to the character variety: composition with it turns regular functions
on the characters into regular functions on the representations.

## Main definition

* `Published3.characterComorphism n G`: this homomorphism of coordinate rings.
-/

namespace Published3

open CharacterVariety

/-- The comorphism of the quotient map from the variety of representations of `G` in `SLₙ(ℂ)` to the
character variety, which sends a representation `ρ` to its character `χ_ρ`: the homomorphism from
the coordinate ring of the character variety to that of the variety of representations that sends a
regular function `f` to the function `ρ ↦ f χ_ρ`.

See more: hara-kitayama-character-varieties-splittings p.20 -/
def characterComorphism (n : ℕ) (G : Type*) [Group G] :
    characterCoordinateRingSL n G →ₐ[ℂ] coordinateRingSL n G :=
  characterComap n G

end Published3
