import Canon.Lemmas.StrandChord.BraidWeight
import Canon.Lemmas.StrandChord.Lines
import Canon.Published2.HorizontalChords

/-!
# Tests for the homomorphism from horizontal chord diagrams to all chord diagrams

A stack of horizontal chords goes to the chord diagram with the same chords. The images of the two
products of `u_12` and `u_13` are different. The chord with both ends on one strand is not in the
image. The homomorphism between the completions works on each term of a series.
-/

namespace Published2.HorizontalChords.Tests

open ChordDiagram StrandChord

variable (R : Type*) [CommRing R] {m : ℕ}

/-- The generator `u_ij` goes to the diagram with one chord, which joins the strands `i` and `j`. -/
theorem toChordAlgebra_chord (i j : Fin m) (h : i ≠ j) :
    toChordAlgebra R m (HorizontalAlgebra.chord R i j h) =
      ChordAlgebra.of R (Fin m) (Diagram.chord i j) :=
  HorizontalAlgebra.liftFamily_chord _ _ _ _ i j h

/-- The homomorphism is the only one with these values. -/
theorem eq_toChordAlgebra (f : HorizontalAlgebra R m →ₐ[R] LinesAlgebra R m)
    (hf : ∀ i j h, f (HorizontalAlgebra.chord R i j h) = LinesAlgebra.omega R i j) :
    f = toChordAlgebra R m := by
  refine HorizontalAlgebra.algHom_ext fun ⟨c, hc⟩ => ?_
  induction c with | h i j
  have h : i ≠ j := fun h => hc h
  exact (hf i j h).trans (toChordAlgebra_chord R i j h).symm

/-- A horizontal chord diagram goes to the class of the same diagram: the stack of its chords. -/
theorem toChordAlgebra_ofWord (w : List {p : Fin m × Fin m // p.1 ≠ p.2}) :
    toChordAlgebra R m (HorizontalAlgebra.ofWord R (w.map fun p => Chord.mk p.1.1 p.1.2 p.2)) =
      ChordAlgebra.of R (Fin m) (w.map fun p => Diagram.chord p.1.1 p.1.2).prod := by
  rw [HorizontalAlgebra.ofWord, map_list_prod, map_list_prod, List.map_map, List.map_map,
    List.map_map]
  exact congrArg List.prod (List.map_congr_left fun p _ => toChordAlgebra_chord R _ _ p.2)

/-- On three strands the images of `u_13 u_12` and `u_12 u_13` are different. -/
theorem toChordAlgebra_mul_ne [Nontrivial R] :
    toChordAlgebra R 3 (HorizontalAlgebra.chord R 0 2 (by decide) *
        HorizontalAlgebra.chord R 0 1 (by decide)) ≠
      toChordAlgebra R 3 (HorizontalAlgebra.chord R 0 1 (by decide) *
        HorizontalAlgebra.chord R 0 2 (by decide)) := by
  rw [map_mul, map_mul, toChordAlgebra_chord, toChordAlgebra_chord]
  exact ChordAlgebra.chord_mul_chord_ne R

/-- On one strand there are no horizontal chords, and the chord with both ends on the strand is not
in the image. -/
theorem omega_notMem_range_toChordAlgebra [Nontrivial R] :
    LinesAlgebra.omega R 0 0 ∉ (toChordAlgebra R 1).range := by
  rintro ⟨x, hx⟩
  obtain ⟨r, rfl⟩ := (HorizontalAlgebra.bijective_algebraMap_of_le_one (k := R) 1 le_rfl).2 x
  have h := ChordAlgebra.degree_eq_zero_of_of_eq_algebraMap R
    (hx.symm.trans ((toChordAlgebra R 1).commutes r))
  rw [Diagram.degree_chord] at h
  exact one_ne_zero h

/-- The homomorphism between the completions works on each term. -/
theorem component_toCompletedChordAlgebra (d : ℕ)
    (x : GradedCompletion (HorizontalAlgebra.gradedPart R m)) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin m)) d
        (toCompletedChordAlgebra R m x) =
      toChordAlgebra R m (GradedCompletion.component (HorizontalAlgebra.gradedPart R m) d x) :=
  GradedCompletion.component_map _ _ _ _

end Published2.HorizontalChords.Tests
