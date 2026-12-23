/-
Chord diagrams placed on chosen strands of a larger family of strands.
-/
import Canon.StrandChord.Completion

/-!
# Chord diagrams placed on chosen strands

A chord diagram on the strands `ι` is placed on chosen strands of a family `κ`: an injection
`e : ι ↪ κ` names the strand `e i` to which the strand `i` is moved, and the strands that are not
chosen carry no chords.  On numbered strands this is the operation `D ↦ D^{i₁ i₂ … i_k}`, "`D` on
the strands `i₁, …, i_k`".  The permutations of the strands and the operations `D ↦ id ⊗ D` and
`D ↦ D ⊗ id`, which add a strand without chords in front or behind, are of this form.

## Main definitions

* `Published2.StrandPlacement.placeDiagram e D`: the diagram `D` placed on the strands `e i`.
* `Published2.StrandPlacement.place R e`: the same on the algebra of chord diagrams modulo the
  four-term relations.
* `Published2.StrandPlacement.placeSeries R e`: the same on the completed algebra.
-/

namespace Published2.StrandPlacement

open StrandChord

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The chord diagram `D` placed on the strands `e i`: every strand `i` of `D` is moved, with the
chord ends on it in their order, to the strand `e i` of a larger family, in which the other strands
carry no chords.  For strands numbered `1, …, k` this is the diagram `D^{i₁ … i_k}`, where `i_j` is
the new place of the strand `j`.

See more: cdm-vassiliev-book p.310
See more: cdm-vassiliev-book p.311
See more: bar-natan-dancso-w-knotted-ii p.41
Convention: chord diagrams, as in the first source, where the last places arrow diagrams; any injection of a set of strands, so that permuting strands and adding strands without chords are cases; the default of `ofRaw` is not reached. -/
def placeDiagram (e : ι ↪ κ) (D : Diagram ι) : Diagram κ :=
  Diagram.ofRaw (D.chords.image (Sym2.map fun x => (e x.1, x.2)))

noncomputable section

variable (R : Type*) [CommRing R] [Fintype κ]

/-- The map `x ↦ x^{i₁ … i_k}` that places the elements of the algebra of chord diagrams modulo the
four-term relations on the strands `e i`: the algebra map that moves every strand `i`, with the
chord ends on it, to the strand `e i` and adds the other strands without chords.

See more: cdm-vassiliev-book p.310
See more: bar-natan-dancso-w-knotted-ii p.41
Convention: chord diagrams, as in the first source, where the last places arrow diagrams; any injection of strands into a finite set of strands, so that permuting strands and adding strands without chords are cases. -/
def place (e : ι ↪ κ) : ChordAlgebra R ι →ₐ[R] ChordAlgebra R κ :=
  ChordAlgebra.pull R (Function.partialInv e)

/-- The map `x ↦ x^{i₁ … i_k}` on the completed algebras of chord diagrams: it places every term of
a formal sum on the strands `e i`.

See more: cdm-vassiliev-book p.310
See more: cdm-vassiliev-book p.311
Convention: any injection of strands into a finite set of strands, so that the permutations `Φ ↦ Φ^{ijk}` and the operations `Φ ↦ id ⊗ Φ` and `Φ ↦ Φ ⊗ id` of the source are cases. -/
def placeSeries (e : ι ↪ κ) : CompletedChordAlgebra R ι →ₐ[R] CompletedChordAlgebra R κ :=
  CompletedChordAlgebra.pull R (Function.partialInv e)

end

end Published2.StrandPlacement
