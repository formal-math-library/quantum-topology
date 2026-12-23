import Canon.Lemmas.Jacobi.StrandChords
import Canon.Published2.ChordsAsJacobi.Sanity
import Canon.Published2.JacobiDiagram.StrandChords

/-!
# Tests for the homomorphism from chord diagrams to Jacobi diagrams on strands

The homomorphism is bijective and sends the chord between two strands to the edge between them, and
two chords with a common strand to two edges, the upper chord being the first along the strand.  It
takes products to stacks, keeps the degree, and agrees with the linear map of
`Published2.ChordsAsJacobi` after all strands are turned.
-/

noncomputable section

namespace Published2.JacobiDiagram.StrandChordsSanity

open Jacobi Jacobi.SmallDiagram StrandChord FiniteTypeFoundations

section general

variable (k : Type*) [CommRing k] (X : Type) [Fintype X] [DecidableEq X]

/-- The homomorphism reads the chord diagram downwards: it is the linear map that keeps the order of
the end points on each strand, after every strand has been turned. -/
theorem ofStrandChords_apply (a : ChordAlgebra k X) :
    ofStrandChords k X a =
      ChordsAsJacobi.spaceMap k (fun _ => false) (StrandResolution.turnAll a) := rfl

/-- The homomorphism is an isomorphism. -/
theorem ofStrandChords_bijective : Function.Bijective (ofStrandChords k X) :=
  (StrandResolution.downAlgEquiv k X).bijective

/-- A product of chord diagrams goes to the stack of the two Jacobi diagrams, the first factor on
top. -/
theorem ofStrandChords_mul (a b : ChordAlgebra k X) :
    ofStrandChords k X (a * b) =
      TangleSpace.stack k _ (fun _ => Or.inl rfl) (ofStrandChords k X a) (ofStrandChords k X b) :=
  map_mul _ a b

/-- The number of chords becomes the degree of the Jacobi diagram. -/
theorem ofStrandChords_mem_degreePart (a : ChordAlgebra k X) (d : ℕ) :
    ofStrandChords k X a ∈ TangleSpace.degreePart k (fun _ : X => SiteKind.interval) d ↔
      a ∈ ChordAlgebra.degreePart k X d :=
  StrandResolution.downEquiv_mem_degreePart

end general

variable (k : Type*) [CommRing k]

/-- The chord between two strands goes to the edge between them. -/
theorem ofStrandChords_oneChord :
    ofStrandChords k (Fin 2) (ChordAlgebra.of k (Fin 2) ChordMapSanity.oneChord) =
      TangleSpace.of k (fun _ : Fin 2 => SiteKind.interval) (strandChord (0 : Fin 2) 1) := by
  rw [ofStrandChords_apply, StrandResolution.turnAll_of,
    show (ChordMapSanity.oneChord.glue (fun x : Fin 2 => (x, 0)) fun _ => true) =
      ChordMapSanity.oneChord by decide, ChordsAsJacobi.Sanity.spaceMap_of]
  exact ChordsAsJacobi.Sanity.diagramClass_oneChord k

/-- Of the chords `0 — 1` and `1 — 2` on three strands the upper one comes first along the middle
strand of the Jacobi diagram: the diagram with the chord `0 — 1` above goes to the edge `0 — 1`
followed by the edge `1 — 2`. -/
theorem ofStrandChords_highFirst :
    ofStrandChords k (Fin 3) (ChordAlgebra.of k (Fin 3) ChordMapSanity.highFirst) =
      TangleSpace.of k (fun _ : Fin 3 => SiteKind.interval)
        ((strandChord (0 : Fin 3) 1).stack (strandChord 1 2)) := by
  rw [ofStrandChords_apply, StrandResolution.turnAll_of,
    show (ChordMapSanity.highFirst.glue (fun x : Fin 3 => (x, 0)) fun _ => true) =
      ChordMapSanity.lowFirst by decide, ChordsAsJacobi.Sanity.spaceMap_of]
  have h := ChordMapSanity.apply_lowFirst k
  rwa [ChordMapSanity.apply_ofDiagram,
    if_pos (show 2 = ChordMapSanity.lowFirst.degree from rfl)] at h

/-- The diagram with the two chords in the other order goes to another element. -/
theorem ofStrandChords_highFirst_ne [Nontrivial k] :
    ofStrandChords k (Fin 3) (ChordAlgebra.of k (Fin 3) ChordMapSanity.highFirst) ≠
      TangleSpace.of k (fun _ : Fin 3 => SiteKind.interval)
        ((strandChord (1 : Fin 3) 2).stack (strandChord 0 1)) := by
  rw [ofStrandChords_highFirst]
  exact of_stack_chord01_chord12_ne k

end Published2.JacobiDiagram.StrandChordsSanity

end
