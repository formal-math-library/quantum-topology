import Canon.CharacterVariety.Character

/-!
# Endomorphisms of a group that fix its characters

An endomorphism `φ` of a group acts on the `SL₂(ℂ)` characters of the group by composition: the
character of `ρ` goes to that of `ρ ∘ φ`. This file defines the endomorphisms that act trivially.

## Main definitions

* `Published3.CharacterVariety.FixesCharacters φ`: composition with `φ` changes no character.
-/

namespace Published3.CharacterVariety

open scoped MatrixGroups

/-- The endomorphism `φ` of a group **fixes the characters** of the group in `SL₂(ℂ)`: for every
representation `ρ` and every element `g`, the matrices `ρ (φ g)` and `ρ g` have the same trace.

See more: R. D. Horowitz, Induced automorphisms on Fricke characters of free groups, Section 1
Convention: the source has automorphisms of free groups of finite rank; here the group and its endomorphism are arbitrary. -/
def FixesCharacters {G : Type*} [Group G] (φ : G →* G) : Prop :=
  ∀ ρ : G →* SL(2, ℂ), CharacterVariety.character (ρ.comp φ) = CharacterVariety.character ρ

end Published3.CharacterVariety
