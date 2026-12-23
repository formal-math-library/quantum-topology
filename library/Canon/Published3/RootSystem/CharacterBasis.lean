/-
The basis of the irreducible characters.
-/
import Canon.Lemmas.Links3.RootSystem.CharacterRing
import Canon.QuantumGroup.WeylCharacter
import Canon.RootSystem.Alcove
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The irreducible characters

The irreducible representations of a simply connected complex semisimple group are given by their
highest weights, the dominant ones, and their characters are a basis of the representation ring.

## Main definition

* `Published3.characterBasis hC`: this basis of the character ring.
-/

namespace Published3

open QuantumGroup

/-- The **basis of the irreducible characters** of the character ring of a Cartan datum `C` of
finite type: its element of index `x`, a dominant weight, is the character `χ_x` of the irreducible
representation of highest weight `x`, as given by Weyl's character formula.

Original citation: Fulton, Harris, Representation Theory.
See more: standard notion (Kirillov, Introduction to Lie Groups and Lie Algebras, Theorem 8.41) -/
noncomputable def characterBasis {I : Type*} [Fintype I] {C : CartanDatum I}
    (hC : C.IsFiniteType) : Module.Basis {x : I → ℤ // C.IsDominant x} ℤ (characterRing C) :=
  .mk (linearIndependent_weylCharacter hC) (top_le_span_weylCharacter hC)

end Published3
