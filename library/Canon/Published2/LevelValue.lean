/-
The values of the elementary levels of a parenthesised tangle diagram in chord diagrams.
-/
import Canon.Kontsevich.Combinatorial.Integral
import Canon.Lemmas.Kontsevich.Combinatorial.SubstituteCoherence
import Canon.StrandChord.CrossedProduct

/-!
# The values of elementary levels

A parenthesised tangle diagram is cut into levels with one crossing, one maximum, one minimum or one
move of brackets each. The combinatorial Kontsevich integral is made of the chord diagrams that it
attaches to these levels. A level of a braid also permutes the strands, so its value is an element
of the crossed product of the chord diagrams with the symmetric group.

## Main definitions

* `Published2.LevelValue.crossing R i j positive`: the element of a crossing of two strands.
* `Published2.LevelValue.crossingStep R i j positive`: the same with the transposition of the two
  strands.
* `Published2.LevelValue.chords Φ l`: the element of a level, for an associator `Φ`.
* `Published2.LevelValue.step Φ l`: the same with the permutation of the strands.
-/

noncomputable section

namespace Published2.LevelValue

open StrandChord Kontsevich

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The element of a crossing of the strands `i` and `j` in the completed algebra of chord diagrams:
`exp(u / 2)` for a positive crossing and `exp(-u / 2)` for a negative one, where `u` is the chord
between the two strands.

See more: le-murakami-universal-vk p.9
See more: massuyeau-formal-descriptions-turaev p.32 -/
def crossing {ι : Type*} [DecidableEq ι] (i j : ι) (positive : Bool) :
    (CompletedChordAlgebra R ι)ˣ :=
  if positive then CompletedChordAlgebra.rMatrix R i j
  else (CompletedChordAlgebra.rMatrix R i j)⁻¹

/-- The value of a crossing of the strands `i` and `j` of a braid: the pair of `exp(u / 2)`, or of
`exp(-u / 2)` for a negative crossing, and the transposition of the two strands.

See more: massuyeau-formal-descriptions-turaev p.32
See more: le-murakami-universal-vk p.23 -/
def crossingStep {n : ℕ} (i j : Fin n) (positive : Bool) : crossedProduct R n :=
  crossedProduct.pair R (crossing R i j positive) (Equiv.swap i j)

variable {R}

/-- The element of a level with all strands directed downwards, in the completed algebra of chord
diagrams on the strands through its upper cut: `exp(u / 2)` or `exp(-u / 2)` at a positive or
negative crossing, no chord at a maximum or a minimum, and at a move of the brackets of three words
the element `Φ` or its inverse, each of its strands replaced by the strands of one word.

See more: le-murakami-universal-vk p.9
See more: le-murakami-universal-vk p.10
Convention: `Φ` stands for the move from `(A B) C` below to `A (B C)` above; its inverse is `Ring.inverse`, which is `0` if there is none. -/
def chords (Φ : CompletedChordAlgebra R (Fin 3)) (l : Level.Shape) :
    CompletedChordAlgebra R (Fin l.width) :=
  l.value Φ

/-- The two strands of a crossing pass through the upper cut. -/
theorem succ_lt_width (positive : Bool) (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) :
    i + 1 < (@Level.Shape.crossing positive t i hi).width := by
  have h : (@Level.Shape.crossing positive t i hi).width + 1 = t.length + 2 :=
    NonAssocWord.length_substAt Level.Shape.pair t i hi
  omega

/-- The value of a level of a parenthesised braid: the pair of its element of the completed algebra
of chord diagrams and its permutation of the strands, which is the transposition of two neighbours
at a crossing and the identity at a move of brackets.

See more: massuyeau-formal-descriptions-turaev p.32
See more: le-murakami-universal-vk p.23
Convention: a maximum or a minimum, which no braid has, gets the unit. -/
def step (Φ : CompletedChordAlgebra R (Fin 3)) (l : Level.Shape) : crossedProduct R l.width :=
  crossedProduct.pair R (chords Φ l) <|
    match l with
    | .crossing positive t i =>
      have h := succ_lt_width positive t i _
      Equiv.swap ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩
    | _ => 1

end Published2.LevelValue

end
