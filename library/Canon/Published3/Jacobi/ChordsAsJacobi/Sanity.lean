import Canon.Lemmas.Jacobi.StrandChords
import Canon.Published2.LinkConfiguration.Chord.Sanity
import Canon.Published3.Jacobi.ChordsAsJacobi

/-!
# Tests of chord diagrams as Jacobi diagrams

* The chord between two strands is the Jacobi diagram with this chord.
* The commutator of two chords that meet on one strand is a vertex joined to three strands.
* The homomorphism is an isomorphism.
-/

namespace Published3.ChordsAsJacobi.Sanity

open Jacobi StrandChord FiniteTypeFoundations StrandResolution

variable (R : Type*) [CommRing R]

section general

variable {X : Type} [DecidableEq X]

/-- A chord between two strands is not changed when all strands are turned upside down. -/
theorem glue_turned_chord {i j : X} (h : i ≠ j) :
    (StrandChord.Diagram.chord i j).glue (fun x : X => (x, 0)) (fun _ => true) =
      StrandChord.Diagram.chord i j := by
  have hv : Raw.IsValid ({s((i, 0), (j, 0))} : Finset (Sym2 (X × ℕ))) :=
    Raw.isValid_singleton (by simpa using h)
  rw [StrandChord.Diagram.chord_eq_ofRaw h, StrandChord.Diagram.glue_ofRaw hv
    (fun _ _ e => (Prod.mk.inj e).1) _ (φ := id) (fun _ _ => rfl)
    (fun _ _ _ _ _ e => absurd e (lt_irrefl 0)) ?_, Sym2.map_id, Finset.image_id]
  intro x hx y hy hxy hlt
  rw [Raw.points_singleton, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

variable [Fintype X]

/-- On every element the homomorphism has the value of the isomorphism of the library. -/
theorem chordsAsJacobi_eq_downAlgEquiv (a : ChordAlgebra R X) :
    chordsAsJacobi R X a = downAlgEquiv R X a := by
  have h : chordsAsJacobi R X = (downAlgEquiv R X).toAlgHom :=
    ChordAlgebra.algHom_ext R fun D => (ChordAlgebra.lift_of R _ _ D).trans (of_fallingTangle R D)
  exact DFunLike.congr_fun h a

/-- The value at a chord diagram is the class of its Jacobi diagram. -/
theorem chordsAsJacobi_of (D : StrandChord.Diagram X) :
    chordsAsJacobi R X (ChordAlgebra.of R X D) = TangleSpace.of R _ (fallingTangle D) :=
  ChordAlgebra.lift_of R _ _ D

/-- The homomorphism is an isomorphism. -/
theorem bijective_chordsAsJacobi (R : Type*) [CommRing R] (X : Type) [Fintype X] [DecidableEq X] :
    Function.Bijective (chordsAsJacobi R X) := by
  rw [show ⇑(chordsAsJacobi R X) = downAlgEquiv R X from
    funext (chordsAsJacobi_eq_downAlgEquiv R)]
  exact (downAlgEquiv R X).bijective

/-- The chord between two strands is the Jacobi diagram with this chord. -/
theorem chordsAsJacobi_chord {i j : X} (h : i ≠ j) :
    chordsAsJacobi R X (ChordAlgebra.of R X (StrandChord.Diagram.chord i j)) =
      TangleSpace.of R _ (SmallDiagram.strandChord i j) := by
  rw [chordsAsJacobi_eq_downAlgEquiv]
  change downEquiv R X _ = _
  rw [downEquiv_apply, turnAll_of, glue_turned_chord h, chordsToJacobi_of]
  exact TangleSpace.of_iso (Published2.LinkConfiguration.ChordSanity.iso_chordTangle i j _)

end general

/-- On three strands, the commutator of the chord between the first two and the chord between the
last two is a vertex joined to the three strands. -/
theorem chordsAsJacobi_commutator :
    chordsAsJacobi R (Fin 3)
        (ChordAlgebra.of R (Fin 3) (StrandChord.Diagram.chord 0 1) *
            ChordAlgebra.of R (Fin 3) (StrandChord.Diagram.chord 1 2) -
          ChordAlgebra.of R (Fin 3) (StrandChord.Diagram.chord 1 2) *
            ChordAlgebra.of R (Fin 3) (StrandChord.Diagram.chord 0 1)) =
      TangleSpace.of R _ (SmallDiagram.strandTripod 1 2 0) := by
  rw [map_sub, map_mul, map_mul, chordsAsJacobi_chord R (by decide),
    chordsAsJacobi_chord R (by decide), ← SmallDiagram.of_stack_chord_sub_of_stack_chord]
  exact congrArg₂ (· - ·) (TangleSpace.stack_of_of R _ _ _ _) (TangleSpace.stack_of_of R _ _ _ _)

end Published3.ChordsAsJacobi.Sanity
