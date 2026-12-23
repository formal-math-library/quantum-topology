/-
Tests for the doubling of a strand of chord diagrams.
-/
import Canon.StrandChord.StrandDoubling
import Canon.StrandChord.Completion
import Canon.Lemmas.StrandChord.PullComp

/-!
# Tests for the strand-doubling operation

* Values: `Δ₁ u₁₂ = u₁₃ + u₂₃` and `Δ₂ u₁₂ = u₁₂ + u₁₃` on two strands; the chord with both end
  points on one strand goes to four liftings; the unit goes to the unit and a stack of two
  chords to the product of the sums.
* The image of a diagram is the sum of its liftings, the degree is kept, and deleting either
  copy of the doubled strand gives back the element.
* What fails: doubling the first strand is not doubling the second, and it is not the insertion
  of a strand without end points.
* On the completed algebras the operation `Δ_i` of `StrandChord.CompletedChordAlgebra.double`
  is this one on the term of each degree.
-/

namespace StrandChord.StrandDoublingSanity

open StrandChord ChordAlgebra Diagram

section General

variable (R : Type*) [CommRing R]

/-- Property. The image of the class of a diagram is the sum of the classes of its liftings:
the diagrams on `n + 1` strands in which each end point on the strand `i` has gone to one of
the two copies. -/
theorem double_of {n : ℕ} (i : Fin n) (D : Diagram (Fin n)) :
    double R i (of R (Fin n) D) =
      ((D.lifts fun a : Fin (n + 1) => some (i.predAbove a)).map (of R (Fin (n + 1)))).sum :=
  pull_of R _ D

/-- Property. The operation is the cabling map in which the strands `i` and `i + 1` lie over
the strand `i`. -/
theorem double_eq_pull {n : ℕ} (i : Fin n) (x : ChordAlgebra R (Fin n)) :
    double R i x = pull R (fun a => some (i.predAbove a)) x :=
  rfl

/-- Property. Doubling a strand keeps the number of chords. -/
theorem double_mem_degreePart {n : ℕ} (i : Fin n) {d : ℕ} {x : ChordAlgebra R (Fin n)}
    (hx : x ∈ degreePart R (Fin n) d) : double R i x ∈ degreePart R (Fin (n + 1)) d :=
  pull_mem_degreePart R _ d x hx

/-- Property. Deleting either copy of the doubled strand gives back the element. -/
theorem pull_delete_double {n : ℕ} (i : Fin n) (x : ChordAlgebra R (Fin n)) :
    pull R (fun a => some (i.castSucc.succAbove a)) (double R i x) = x ∧
      pull R (fun a => some (i.succ.succAbove a)) (double R i x) = x := by
  unfold double
  rw [pull_pull, pull_pull]
  have h1 : (fun c : Fin n => (some (i.castSucc.succAbove c)).bind fun a => some (i.predAbove a)) =
      some := by
    funext c
    exact congrArg some (Fin.predAbove_succAbove i c)
  have h2 : (fun c : Fin n => (some (i.succ.succAbove c)).bind fun a => some (i.predAbove a)) =
      some := by
    funext c
    refine congrArg some ?_
    rcases le_or_gt c i with hc | hc
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hc),
        Fin.predAbove_castSucc_of_le _ _ hc]
    · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hc),
        Fin.predAbove_succ_of_le _ _ hc.le]
  rw [h1, h2, pull_some]
  exact ⟨rfl, rfl⟩

/-- Property. On the completed algebras the operation `Δ_i` acts on the term of each degree by
this operation. -/
theorem component_double {n : ℕ} (i : Fin n) (d : ℕ) (x : CompletedChordAlgebra R (Fin n)) :
    GradedCompletion.component (degreePart R (Fin (n + 1))) d
        (CompletedChordAlgebra.double R i x) =
      double R i (GradedCompletion.component (degreePart R (Fin n)) d x) :=
  CompletedChordAlgebra.component_pull R _ d x

/-- Value. The diagram without chords goes to the diagram without chords. -/
theorem double_of_one {n : ℕ} (i : Fin n) :
    double R i (of R (Fin n) 1) = of R (Fin (n + 1)) 1 := by
  rw [map_one, map_one, map_one]

/-- Value. The chord with both end points on the one strand: each end point goes to either
copy, which gives four liftings, the chord joining the two copies arising twice. -/
theorem double_chord_self :
    double R 0 (of R (Fin 1) (chord 0 0)) =
      of R (Fin 2) (chord 0 0) + 2 * of R (Fin 2) (chord 0 1) + of R (Fin 2) (chord 1 1) := by
  rw [double_of, show lifts (fun a : Fin 2 => some ((0 : Fin 1).predAbove a))
    (chord (0 : Fin 1) 0) = {chord (0 : Fin 2) 0, chord 0 1, chord 0 1, chord 1 1} by decide]
  show of R (Fin 2) (chord 0 0) + (of R (Fin 2) (chord 0 1) +
    (of R (Fin 2) (chord 0 1) + (of R (Fin 2) (chord 1 1) + 0))) = _
  rw [add_zero, two_mul, add_assoc, add_assoc]

end General

/-- Value. `Δ₁ u₁₂ = u₁₃ + u₂₃`: doubling the first of two strands sends the chord joining them
to the sum of the two chords that join a copy of the first strand to the last strand. -/
theorem double_zero_chord :
    double ℚ 0 (of ℚ (Fin 2) (chord 0 1)) =
      of ℚ (Fin 3) (chord 0 2) + of ℚ (Fin 3) (chord 1 2) := by
  rw [double_of, show lifts (fun a : Fin 3 => some ((0 : Fin 2).predAbove a))
    (chord (0 : Fin 2) 1) = {chord (0 : Fin 3) 2, chord 1 2} by decide]
  show of ℚ (Fin 3) (chord 0 2) + (of ℚ (Fin 3) (chord 1 2) + 0) = _
  rw [add_zero]

/-- Value. `Δ₂ u₁₂ = u₁₂ + u₁₃`: doubling the second of two strands sends the chord joining
them to the sum of the two chords that join the first strand to a copy of the second. -/
theorem double_one_chord :
    double ℚ 1 (of ℚ (Fin 2) (chord 0 1)) =
      of ℚ (Fin 3) (chord 0 1) + of ℚ (Fin 3) (chord 0 2) := by
  rw [double_of, show lifts (fun a : Fin 3 => some ((1 : Fin 2).predAbove a))
    (chord (0 : Fin 2) 1) = {chord (0 : Fin 3) 1, chord 0 2} by decide]
  show of ℚ (Fin 3) (chord 0 1) + (of ℚ (Fin 3) (chord 0 2) + 0) = _
  rw [add_zero]

/-- Example. A stack of two chords joining the two strands goes to the product of the sums:
`Δ₁ (u₁₂ u₁₂) = (u₁₃ + u₂₃) (u₁₃ + u₂₃)`, four diagrams with two chords. -/
theorem double_zero_chord_mul_chord :
    double ℚ 0 (of ℚ (Fin 2) (chord 0 1 * chord 0 1)) =
      (of ℚ (Fin 3) (chord 0 2) + of ℚ (Fin 3) (chord 1 2)) *
        (of ℚ (Fin 3) (chord 0 2) + of ℚ (Fin 3) (chord 1 2)) := by
  rw [map_mul, map_mul, double_zero_chord]

/-- Deleting the last of three strands keeps the chord `u₁₂` and kills `u₁₃` and `u₂₃`. -/
theorem pull_delete_last_chord :
    pull ℚ ![some 0, some 1] (of ℚ (Fin 3) (chord 0 1)) = of ℚ (Fin 2) (chord 0 1) ∧
      pull ℚ ![some 0, some 1] (of ℚ (Fin 3) (chord 0 2)) = 0 ∧
      pull ℚ ![some 0, some 1] (of ℚ (Fin 3) (chord 1 2)) = 0 := by
  rw [pull_of, pull_of, pull_of,
    show lifts ![some 0, some 1] (chord (0 : Fin 3) 1) = {chord (0 : Fin 2) 1} by decide,
    show lifts ![some 0, some 1] (chord (0 : Fin 3) 2) = 0 by decide,
    show lifts ![some 0, some 1] (chord (1 : Fin 3) 2) = 0 by decide]
  exact ⟨add_zero _, rfl, rfl⟩

/-- Non-example. Doubling the first strand is not doubling the second: `Δ₁ u₁₂` and `Δ₂ u₁₂`
are different, as the deletion of the last strand shows. -/
theorem double_zero_chord_ne_double_one_chord :
    double ℚ 0 (of ℚ (Fin 2) (chord 0 1)) ≠ double ℚ 1 (of ℚ (Fin 2) (chord 0 1)) := by
  rw [double_zero_chord, double_one_chord]
  intro h
  have h1 := congrArg (pull ℚ ![some 0, some 1]) h
  rw [map_add, map_add, pull_delete_last_chord.1, pull_delete_last_chord.2.1,
    pull_delete_last_chord.2.2, add_zero, add_zero] at h1
  exact of_ne_zero ℚ (Fin 2) _ h1.symm

/-- Non-example. Doubling is not the insertion of a strand without end points: `Δ₁ u₁₂` is not
the one diagram `u₁₃` in which the end point stays on the first copy. -/
theorem double_zero_chord_ne_of :
    double ℚ 0 (of ℚ (Fin 2) (chord 0 1)) ≠ of ℚ (Fin 3) (chord 0 2) := by
  rw [double_zero_chord]
  intro h
  exact of_ne_zero ℚ (Fin 3) (chord 1 2) (add_eq_left.1 h)

end StrandChord.StrandDoublingSanity
