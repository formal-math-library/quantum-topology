/-
Tests for the operations `Δ_i` and `ε_i` on chord diagrams on strands.
-/
import Canon.StrandChord.SlotOperations
import Canon.StrandChord.StrandDoubling
import Canon.StrandChord.Completion
import Canon.Lemmas.StrandChord.StrandDeletion

/-!
# Tests for the operations `Δ_i` and `ε_i`

* Values of `Δ_i`: `Δ₁ u₁₂ = u₁₃ + u₂₃` and `Δ₂ u₁₂ = u₁₂ + u₁₃` on two strands; on one strand
  `Δ` sends the chord with both end points on the strand to its four liftings.
* Values of `ε_i` on three strands: `ε₃ u₁₂ = u₁₂`, `ε₃ u₁₃ = ε₃ u₂₃ = 0`, `ε₁ u₂₃ = u₁₂` and
  `ε₂ u₁₃ = u₁₂`, so the strands that remain are renumbered in their order; a diagram with one
  chord on the deleted strand and one chord off it goes to `0`.
* The slot notation: the diagrams on no strands are the scalars, and `ε : P₁ → P₀` kills the
  chord on the one strand and every part of positive degree.
* Rules: the images of a diagram are sums of liftings; a diagram with an end point on the strand
  `i` is killed by `ε_i`; an inserted strand without end points is deleted again;
  `ε_i Δ_i = id = ε_{i+1} Δ_i`; `Δ_i Δ_i = Δ_{i+1} Δ_i`; two deletions commute with the shift of
  the index; both maps keep the degree.
* What fails: `ε` is not injective, the deletions of different strands are different, and
  doubling is not the insertion of a strand without end points.
* The first map is the operation `StrandChord.ChordAlgebra.double`, and on the completed
  algebras the operations `Δ_i` and `ε_i` of `StrandChord.CompletedChordAlgebra` are these two on
  the term of each degree.
-/

namespace StrandChord.SlotOperationsSanity

open StrandChord ChordAlgebra Diagram

section General

variable (R : Type*) [CommRing R]

/-- Property. The first of the two maps is the strand-doubling operation
`StrandChord.ChordAlgebra.double`. -/
theorem slotOperations_fst_eq_double {n : ℕ} (i : Fin (n + 1)) :
    (slotOperations R i).1 = double R i :=
  rfl

/-- Property. `Δ_i` sends the class of a diagram to the sum of the classes of its liftings: the
diagrams in which each end point on the strand `i` has gone to one of the two copies. -/
theorem fst_of {n : ℕ} (i : Fin (n + 1)) (D : Diagram (Fin (n + 1))) :
    (slotOperations R i).1 (of R (Fin (n + 1)) D) =
      ((D.lifts fun a : Fin (n + 2) => some (i.predAbove a)).map (of R (Fin (n + 2)))).sum :=
  pull_of R _ D

/-- Property. `ε_i` sends the class of a diagram to the sum of the classes of its liftings to
the strands that remain; there is at most one. -/
theorem snd_of {n : ℕ} (i : Fin (n + 1)) (D : Diagram (Fin (n + 1))) :
    (slotOperations R i).2 (of R (Fin (n + 1)) D) =
      ((D.lifts fun a : Fin n => some (i.succAbove a)).map (of R (Fin n))).sum :=
  pull_of R _ D

/-- Property. `ε_i` sends the class of a diagram with an end point of a chord on the strand `i`
to `0`. -/
theorem snd_of_of_count_ne_zero {n : ℕ} (i : Fin (n + 1)) {D : Diagram (Fin (n + 1))}
    (hD : D.count i ≠ 0) : (slotOperations R i).2 (of R (Fin (n + 1)) D) = 0 :=
  pull_succAbove_of_of_count_ne_zero R i hD

/-- Property. A strand without end points that was inserted at the place `i` is thrown away
again by `ε_i`: this is the value of `ε_i` on the diagrams without end points on the strand
`i`. -/
theorem snd_pull_insertNth {n : ℕ} (i : Fin (n + 1)) (x : ChordAlgebra R (Fin n)) :
    (slotOperations R i).2 (pull R (Fin.insertNth i none fun a => some a) x) = x :=
  pull_succAbove_pull_insertNth R i x

/-- Property. `ε_i Δ_i = id = ε_{i+1} Δ_i`: deleting either copy of a doubled strand gives back
the element. -/
theorem snd_fst {n : ℕ} (i : Fin (n + 1)) (x : ChordAlgebra R (Fin (n + 1))) :
    (slotOperations R i.castSucc).2 ((slotOperations R i).1 x) = x ∧
      (slotOperations R i.succ).2 ((slotOperations R i).1 x) = x :=
  ⟨pull_succAbove_castSucc_pull_predAbove R i x, pull_succAbove_succ_pull_predAbove R i x⟩

/-- Property. `Δ_i Δ_i = Δ_{i+1} Δ_i`: after doubling a strand, doubling its left copy or its
right copy gives the same element. -/
theorem fst_fst {n : ℕ} (i : Fin (n + 1)) (x : ChordAlgebra R (Fin (n + 1))) :
    (slotOperations R i.castSucc).1 ((slotOperations R i).1 x) =
      (slotOperations R i.succ).1 ((slotOperations R i).1 x) :=
  pull_predAbove_castSucc_pull_predAbove R i x

/-- Property. Two deletions commute with the shift of the index: for `i ≤ j`,
`ε_i ε_{j+1} = ε_j ε_i`. -/
theorem snd_snd {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j) (x : ChordAlgebra R (Fin (n + 2))) :
    (slotOperations R i).2 ((slotOperations R j.succ).2 x) =
      (slotOperations R j).2 ((slotOperations R i.castSucc).2 x) :=
  pull_succAbove_pull_succAbove R hij x

/-- Property. Both maps keep the number of chords. -/
theorem mem_degreePart {n : ℕ} (i : Fin (n + 1)) {d : ℕ} {x : ChordAlgebra R (Fin (n + 1))}
    (hx : x ∈ degreePart R (Fin (n + 1)) d) :
    (slotOperations R i).1 x ∈ degreePart R (Fin (n + 2)) d ∧
      (slotOperations R i).2 x ∈ degreePart R (Fin n) d :=
  ⟨pull_mem_degreePart R _ d x hx, pull_mem_degreePart R _ d x hx⟩

/-- Property. On the completed algebras the operations `Δ_i` and `ε_i` act on the term of each
degree by these two maps. -/
theorem component_double_delete {n : ℕ} (i : Fin (n + 1)) (d : ℕ)
    (x : CompletedChordAlgebra R (Fin (n + 1))) :
    GradedCompletion.component (degreePart R (Fin (n + 2))) d
          (CompletedChordAlgebra.double R i x) =
        (slotOperations R i).1 (GradedCompletion.component (degreePart R (Fin (n + 1))) d x) ∧
      GradedCompletion.component (degreePart R (Fin n)) d (CompletedChordAlgebra.delete R i x) =
        (slotOperations R i).2 (GradedCompletion.component (degreePart R (Fin (n + 1))) d x) :=
  ⟨CompletedChordAlgebra.component_pull R _ d x, CompletedChordAlgebra.component_pull R _ d x⟩

/-- Value. Both maps send the diagram without chords to the diagram without chords. -/
theorem apply_of_one {n : ℕ} (i : Fin (n + 1)) :
    (slotOperations R i).1 (of R (Fin (n + 1)) 1) = of R (Fin (n + 2)) 1 ∧
      (slotOperations R i).2 (of R (Fin (n + 1)) 1) = of R (Fin n) 1 := by
  rw [map_one, map_one, map_one, map_one, map_one]
  exact ⟨rfl, rfl⟩

/-- Property. The diagrams on no strands are the scalars, `P₀` is the ring of coefficients: each
value of `ε : P₁ → P₀` is a scalar, and only one. -/
theorem existsUnique_snd_eq_algebraMap (x : ChordAlgebra R (Fin 1)) :
    ∃! c : R, (slotOperations R (0 : Fin 1)).2 x = algebraMap R (ChordAlgebra R (Fin 0)) c := by
  obtain ⟨c, hc⟩ := (bijective_algebraMap_of_isEmpty R (Fin 0)).2
    ((slotOperations R (0 : Fin 1)).2 x)
  exact ⟨c, hc.symm, fun c' hc' =>
    (bijective_algebraMap_of_isEmpty R (Fin 0)).1 (hc'.symm.trans hc.symm)⟩

/-- Property. The operation `ε : P₁ → P₀` kills every part of positive degree, so it is the
projection to the scalars. -/
theorem snd_eq_zero_of_mem_degreePart {d : ℕ} (hd : d ≠ 0) {x : ChordAlgebra R (Fin 1)}
    (hx : x ∈ degreePart R (Fin 1) d) : (slotOperations R (0 : Fin 1)).2 x = 0 :=
  pull_eq_zero_of_mem_degreePart_of_isEmpty R _ hd hx

/-- Value. On one strand `Δ` sends the chord with both end points on the strand to its four
liftings: each end point goes to the left or to the right copy, and the chord joining the two
copies arises twice. -/
theorem fst_chord_self :
    (slotOperations R (0 : Fin 1)).1 (of R (Fin 1) (chord 0 0)) =
      of R (Fin 2) (chord 0 0) + 2 * of R (Fin 2) (chord 0 1) + of R (Fin 2) (chord 1 1) := by
  rw [fst_of, show lifts (fun a : Fin 2 => some ((0 : Fin 1).predAbove a))
    (chord (0 : Fin 1) 0) = {chord (0 : Fin 2) 0, chord 0 1, chord 0 1, chord 1 1} by decide]
  show of R (Fin 2) (chord 0 0) + (of R (Fin 2) (chord 0 1) +
    (of R (Fin 2) (chord 0 1) + (of R (Fin 2) (chord 1 1) + 0))) = _
  rw [add_zero, two_mul, add_assoc, add_assoc]

end General

/-- Value. `Δ₁ u₁₂ = u₁₃ + u₂₃`: doubling the first of two strands sends the chord joining them
to the sum of the two chords that join a copy of the first strand to the last strand. -/
theorem fst_zero_chord :
    (slotOperations ℚ (0 : Fin 2)).1 (of ℚ (Fin 2) (chord 0 1)) =
      of ℚ (Fin 3) (chord 0 2) + of ℚ (Fin 3) (chord 1 2) := by
  rw [fst_of, show lifts (fun a : Fin 3 => some ((0 : Fin 2).predAbove a))
    (chord (0 : Fin 2) 1) = {chord (0 : Fin 3) 2, chord 1 2} by decide]
  show of ℚ (Fin 3) (chord 0 2) + (of ℚ (Fin 3) (chord 1 2) + 0) = _
  rw [add_zero]

/-- Value. `Δ₂ u₁₂ = u₁₂ + u₁₃`: doubling the second of two strands sends the chord joining
them to the sum of the two chords that join the first strand to a copy of the second. -/
theorem fst_one_chord :
    (slotOperations ℚ (1 : Fin 2)).1 (of ℚ (Fin 2) (chord 0 1)) =
      of ℚ (Fin 3) (chord 0 1) + of ℚ (Fin 3) (chord 0 2) := by
  rw [fst_of, show lifts (fun a : Fin 3 => some ((1 : Fin 2).predAbove a))
    (chord (0 : Fin 2) 1) = {chord (0 : Fin 3) 1, chord 0 2} by decide]
  show of ℚ (Fin 3) (chord 0 1) + (of ℚ (Fin 3) (chord 0 2) + 0) = _
  rw [add_zero]

/-- Value. `ε₃ u₁₂ = u₁₂`: the chord joining the first two of three strands stays when the last
strand is deleted. -/
theorem snd_two_chord_zero_one :
    (slotOperations ℚ (2 : Fin 3)).2 (of ℚ (Fin 3) (chord 0 1)) = of ℚ (Fin 2) (chord 0 1) := by
  rw [snd_of, show lifts (fun a : Fin 2 => some ((2 : Fin 3).succAbove a))
    (chord (0 : Fin 3) 1) = {chord (0 : Fin 2) 1} by decide]
  exact add_zero _

/-- Value. `ε₃ u₁₃ = 0` and `ε₃ u₂₃ = 0`: a chord with an end point on the deleted strand. -/
theorem snd_two_chord_two :
    (slotOperations ℚ (2 : Fin 3)).2 (of ℚ (Fin 3) (chord 0 2)) = 0 ∧
      (slotOperations ℚ (2 : Fin 3)).2 (of ℚ (Fin 3) (chord 1 2)) = 0 :=
  ⟨snd_of_of_count_ne_zero ℚ 2 (by decide), snd_of_of_count_ne_zero ℚ 2 (by decide)⟩

/-- Value. `ε₁ u₂₃ = u₁₂`: when the first strand is deleted the other two become the first and
the second. -/
theorem snd_zero_chord_one_two :
    (slotOperations ℚ (0 : Fin 3)).2 (of ℚ (Fin 3) (chord 1 2)) = of ℚ (Fin 2) (chord 0 1) := by
  rw [snd_of, show lifts (fun a : Fin 2 => some ((0 : Fin 3).succAbove a))
    (chord (1 : Fin 3) 2) = {chord (0 : Fin 2) 1} by decide]
  exact add_zero _

/-- Value. `ε₂ u₁₃ = u₁₂`: when the middle strand is deleted the outer two become the first and
the second. -/
theorem snd_one_chord_zero_two :
    (slotOperations ℚ (1 : Fin 3)).2 (of ℚ (Fin 3) (chord 0 2)) = of ℚ (Fin 2) (chord 0 1) := by
  rw [snd_of, show lifts (fun a : Fin 2 => some ((1 : Fin 3).succAbove a))
    (chord (0 : Fin 3) 2) = {chord (0 : Fin 2) 1} by decide]
  exact add_zero _

/-- Value. `ε` kills the chord with both end points on the one strand. -/
theorem snd_chord_self : (slotOperations ℚ (0 : Fin 1)).2 (of ℚ (Fin 1) (chord 0 0)) = 0 :=
  snd_of_of_count_ne_zero ℚ 0 (by decide)

/-- Example. A diagram with one chord on the deleted strand and one chord off it goes to `0`:
`ε₃ (u₁₂ u₁₃) = 0`, although `ε₃ u₁₂ = u₁₂`; the chords on the strand are not just erased. -/
theorem snd_two_chord_mul_chord :
    (slotOperations ℚ (2 : Fin 3)).2 (of ℚ (Fin 3) (chord 0 1 * chord 0 2)) = 0 := by
  rw [map_mul, map_mul, snd_two_chord_two.1, mul_zero]

/-- Example. `ε₁ Δ₁ u₁₂ = u₁₂` seen on the values: `Δ₁ u₁₂ = u₁₃ + u₂₃`, the first strand is
deleted, `u₁₃` is killed and `u₂₃` becomes `u₁₂`. -/
theorem snd_zero_fst_zero_chord :
    (slotOperations ℚ (0 : Fin 3)).2 ((slotOperations ℚ (0 : Fin 2)).1 (of ℚ (Fin 2) (chord 0 1))) =
      of ℚ (Fin 2) (chord 0 1) := by
  rw [fst_zero_chord, map_add, snd_zero_chord_one_two,
    snd_of_of_count_ne_zero ℚ 0 (by decide), zero_add]

/-- Non-example. `ε` is not injective: it kills the class of the chord on the one strand, which
is not zero. -/
theorem not_injective_snd : ¬ Function.Injective (slotOperations ℚ (0 : Fin 1)).2 := by
  intro h
  exact of_ne_zero ℚ (Fin 1) (chord 0 0) (h (by rw [snd_chord_self, map_zero]))

/-- Non-example. Deleting the first strand is not deleting the last: on `u₂₃` the first gives
`u₁₂` and the second gives `0`. -/
theorem snd_zero_ne_snd_two :
    (slotOperations ℚ (0 : Fin 3)).2 ≠ (slotOperations ℚ (2 : Fin 3)).2 := by
  intro h
  have h1 := DFunLike.congr_fun h (of ℚ (Fin 3) (chord 1 2))
  rw [snd_zero_chord_one_two, snd_two_chord_two.2] at h1
  exact of_ne_zero ℚ (Fin 2) _ h1

/-- Non-example. Doubling is not the insertion of a strand without end points: `Δ₁ u₁₂` is not
the one diagram `u₁₃` in which the end point stays on the first copy. -/
theorem fst_zero_chord_ne_of :
    (slotOperations ℚ (0 : Fin 2)).1 (of ℚ (Fin 2) (chord 0 1)) ≠ of ℚ (Fin 3) (chord 0 2) := by
  rw [fst_zero_chord]
  intro h
  exact of_ne_zero ℚ (Fin 3) (chord 1 2) (add_eq_left.1 h)

end StrandChord.SlotOperationsSanity
