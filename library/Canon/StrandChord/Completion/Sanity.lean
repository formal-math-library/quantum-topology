import Canon.Lemmas.StrandChord.Chords
import Canon.StrandChord.Completion

/-!
# Tests for the completed algebra of chord diagrams and its operations

The classes of diagrams in the completed algebra; values of the operations that delete, double,
permute and add strands on chords; the laws that relate these operations; the first terms of
the elements `R_ij`, their inverses and their images under the operations.
-/

namespace StrandChord

namespace CompletedChordAlgebra

open Diagram

section FormalSums

variable (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι]

/-- The class of a diagram with `d` chords in the completed algebra has this class as term of
degree `d` and no other term. -/
theorem component_ofDiagram_eq (d : ℕ) (D : Diagram ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) d (ofDiagram R D) =
      if d = D.degree then ChordAlgebra.of R ι D else 0 :=
  component_ofDiagram R d D

/-- The classes of diagrams in the completed algebra multiply by stacking, and the class of the
diagram without chords is the unit. -/
theorem ofDiagram_one_and_mul (D E : Diagram ι) :
    ofDiagram R (1 : Diagram ι) = 1 ∧ ofDiagram R (D * E) = ofDiagram R D * ofDiagram R E :=
  ⟨ofDiagram_one R, ofDiagram_mul R D E⟩

end FormalSums

section Operations

variable (R : Type*) [CommRing R]

/-- A cabling map acts on each term of a formal sum. -/
theorem component_pull_eq {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]
    (f : κ → Option ι) (d : ℕ) (x : CompletedChordAlgebra R ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R κ) d (pull R f x) =
      ChordAlgebra.pull R f (GradedCompletion.component (ChordAlgebra.degreePart R ι) d x) :=
  component_pull R f d x

/-- A cabling map sends the class of a diagram to the sum of the classes of its liftings. -/
theorem pull_ofDiagram_eq {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]
    (f : κ → Option ι) (D : Diagram ι) :
    pull R f (ofDiagram R D) = ((D.lifts f).map (ofDiagram R)).sum :=
  pull_ofDiagram R f D

/-- The chord joining the first two of three strands under the deletion of each of the three
strands: deleting one of its two strands kills it, and deleting the third strand leaves the
chord joining the two strands that are left. -/
theorem delete_chord_zero_one (i : Fin 3) :
    delete ℚ i (ofDiagram ℚ (chord 0 1)) = if i = 2 then ofDiagram ℚ (chord 0 1) else 0 := by
  match i with
  | 0 => exact delete_ofDiagram_of_count_ne_zero ℚ 0 (by decide)
  | 1 => exact delete_ofDiagram_of_count_ne_zero ℚ 1 (by decide)
  | 2 =>
    unfold delete
    rw [pull_ofDiagram, show lifts (fun a : Fin 2 => some ((2 : Fin 3).succAbove a))
      (chord (0 : Fin 3) 1) = {chord (0 : Fin 2) 1} by decide]
    exact add_zero _

/-- The chord joining the last two of three strands under the deletion of each of the three
strands: deleting the first strand leaves the chord joining the two strands that are left,
which are renumbered, and deleting one of the last two strands kills it. -/
theorem delete_chord_one_two (i : Fin 3) :
    delete ℚ i (ofDiagram ℚ (chord 1 2)) = if i = 0 then ofDiagram ℚ (chord 0 1) else 0 := by
  match i with
  | 0 =>
    unfold delete
    rw [pull_ofDiagram, show lifts (fun a : Fin 2 => some ((0 : Fin 3).succAbove a))
      (chord (1 : Fin 3) 2) = {chord (0 : Fin 2) 1} by decide]
    exact add_zero _
  | 1 => exact delete_ofDiagram_of_count_ne_zero ℚ 1 (by decide)
  | 2 => exact delete_ofDiagram_of_count_ne_zero ℚ 2 (by decide)

/-- The chord joining the first and the last of three strands under the deletion of each of the
three strands: deleting the middle strand leaves the chord joining the two strands that are
left, and deleting the first or the last strand kills it. -/
theorem delete_chord_zero_two (i : Fin 3) :
    delete ℚ i (ofDiagram ℚ (chord 0 2)) = if i = 1 then ofDiagram ℚ (chord 0 1) else 0 := by
  match i with
  | 0 => exact delete_ofDiagram_of_count_ne_zero ℚ 0 (by decide)
  | 1 =>
    unfold delete
    rw [pull_ofDiagram, show lifts (fun a : Fin 2 => some ((1 : Fin 3).succAbove a))
      (chord (0 : Fin 3) 2) = {chord (0 : Fin 2) 1} by decide]
    exact add_zero _
  | 2 => exact delete_ofDiagram_of_count_ne_zero ℚ 2 (by decide)

/-- Deleting a strand kills every diagram with an end point on it. -/
theorem delete_ofDiagram_eq_zero {n : ℕ} (i : Fin (n + 1)) {D : Diagram (Fin (n + 1))}
    (hD : D.count i ≠ 0) : delete R i (ofDiagram R D) = 0 :=
  delete_ofDiagram_of_count_ne_zero R i hD

/-- Deleting a strand of the diagram without chords gives the diagram without chords. -/
theorem delete_ofDiagram_one {n : ℕ} (i : Fin (n + 1)) :
    delete R i (ofDiagram R (1 : Diagram (Fin (n + 1)))) = ofDiagram R (1 : Diagram (Fin n)) := by
  rw [ofDiagram_one, ofDiagram_one, map_one]

/-- An element that the deletion of a strand sends to the unit begins with the unit, and is
therefore invertible. -/
theorem component_zero_eq_one_of_delete_eq_one {n : ℕ} (i : Fin (n + 1))
    {x : CompletedChordAlgebra R (Fin (n + 1))} (h : delete R i x = 1) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin (n + 1))) 0 x = 1 ∧ IsUnit x :=
  ⟨component_zero_eq_one_of_pull_eq_one R _ h,
    GradedCompletion.isUnit_of_component_zero_eq_one x (component_zero_eq_one_of_pull_eq_one R _ h)⟩

/-- Doubling each of the two strands joined by a chord: doubling the first strand gives the sum
of the chords joining each copy to the last strand, and doubling the second strand gives the sum
of the chords joining the first strand to each copy: `Δ₁ u₁₂ = u₁₃ + u₂₃` and
`Δ₂ u₁₂ = u₁₂ + u₁₃` in the numbering from `1`. -/
theorem double_chord_zero_one (i : Fin 2) :
    double ℚ i (ofDiagram ℚ (chord 0 1)) =
      if i = 0 then ofDiagram ℚ (chord 0 2) + ofDiagram ℚ (chord 1 2)
      else ofDiagram ℚ (chord 0 1) + ofDiagram ℚ (chord 0 2) := by
  match i with
  | 0 =>
    unfold double
    rw [pull_ofDiagram, show lifts (fun a : Fin 3 => some ((0 : Fin 2).predAbove a))
      (chord (0 : Fin 2) 1) = {chord (0 : Fin 3) 2, chord 1 2} by decide]
    show ofDiagram ℚ (chord (0 : Fin 3) 2) + (ofDiagram ℚ (chord (1 : Fin 3) 2) + 0) = _
    rw [add_zero]
    rfl
  | 1 =>
    unfold double
    rw [pull_ofDiagram, show lifts (fun a : Fin 3 => some ((1 : Fin 2).predAbove a))
      (chord (0 : Fin 2) 1) = {chord (0 : Fin 3) 1, chord 0 2} by decide]
    show ofDiagram ℚ (chord (0 : Fin 3) 1) + (ofDiagram ℚ (chord (0 : Fin 3) 2) + 0) = _
    rw [add_zero]
    rfl

/-- The chord joining the first two of three strands under the doubling of each of the three
strands: doubling one of its two strands gives the sum of the two chords that join the copies
to its other strand, and doubling the third strand leaves the chord. -/
theorem double_chord_zero_one_three (i : Fin 3) :
    double ℚ i (ofDiagram ℚ (chord 0 1)) =
      if i = 0 then ofDiagram ℚ (chord 0 2) + ofDiagram ℚ (chord 1 2)
      else if i = 1 then ofDiagram ℚ (chord 0 1) + ofDiagram ℚ (chord 0 2)
      else ofDiagram ℚ (chord 0 1) := by
  match i with
  | 0 =>
    unfold double
    rw [pull_ofDiagram, show lifts (fun a : Fin 4 => some ((0 : Fin 3).predAbove a))
      (chord (0 : Fin 3) 1) = {chord (0 : Fin 4) 2, chord 1 2} by decide]
    show ofDiagram ℚ (chord (0 : Fin 4) 2) + (ofDiagram ℚ (chord (1 : Fin 4) 2) + 0) = _
    rw [add_zero]
    rfl
  | 1 =>
    unfold double
    rw [pull_ofDiagram, show lifts (fun a : Fin 4 => some ((1 : Fin 3).predAbove a))
      (chord (0 : Fin 3) 1) = {chord (0 : Fin 4) 1, chord 0 2} by decide]
    show ofDiagram ℚ (chord (0 : Fin 4) 1) + (ofDiagram ℚ (chord (0 : Fin 4) 2) + 0) = _
    rw [add_zero]
    rfl
  | 2 =>
    unfold double
    rw [pull_ofDiagram, show lifts (fun a : Fin 4 => some ((2 : Fin 3).predAbove a))
      (chord (0 : Fin 3) 1) = {chord (0 : Fin 4) 1} by decide]
    exact add_zero _

/-- Doubling a strand of the diagram without chords gives the diagram without chords. -/
theorem double_ofDiagram_one {n : ℕ} (i : Fin n) :
    double R i (ofDiagram R (1 : Diagram (Fin n))) = ofDiagram R (1 : Diagram (Fin (n + 1))) := by
  rw [ofDiagram_one, ofDiagram_one, map_one]

/-- Doubling the strand of the chord with both end points on one strand: each end point goes to
either copy, which gives the chord on the first copy, the chord on the second copy, and twice
the chord joining the two copies. -/
theorem double_chord_self (i : Fin 1) :
    double ℚ i (ofDiagram ℚ (chord i i)) =
      ofDiagram ℚ (chord 0 0) + ofDiagram ℚ (chord 1 1) + 2 • ofDiagram ℚ (chord 0 1) := by
  obtain rfl : i = 0 := Subsingleton.elim i 0
  unfold double
  rw [pull_ofDiagram, show lifts (fun a : Fin 2 => some ((0 : Fin 1).predAbove a))
    (chord (0 : Fin 1) 0) = {chord (0 : Fin 2) 0, chord 0 1, chord 0 1, chord 1 1} by decide]
  show ofDiagram ℚ (chord (0 : Fin 2) 0) + (ofDiagram ℚ (chord (0 : Fin 2) 1) +
    (ofDiagram ℚ (chord (0 : Fin 2) 1) + (ofDiagram ℚ (chord (1 : Fin 2) 1) + 0))) = _
  rw [add_zero, two_nsmul]
  abel

/-- The cyclic permutation `1 ↦ 2 ↦ 3 ↦ 1` of three strands moves the chord joining the first
two strands to the chord joining the last two. -/
theorem permute_finRotate_chord :
    permute ℚ (finRotate 3) (ofDiagram ℚ (chord (0 : Fin 3) 1)) =
      ofDiagram ℚ (chord (1 : Fin 3) 2) := by
  unfold permute
  rw [pull_ofDiagram, show lifts (fun a : Fin 3 => some ((finRotate 3).symm a))
    (chord (0 : Fin 3) 1) = {chord (1 : Fin 3) 2} by decide]
  show ofDiagram ℚ (chord (1 : Fin 3) 2) + 0 = _
  rw [add_zero]

/-- The reversal `1 ↦ 3`, `2 ↦ 2`, `3 ↦ 1` of three strands, which sends `D` to `D^{321}`,
exchanges the chord joining the first two strands with the chord joining the last two, and
keeps the chord joining the first and the last strand. -/
theorem permute_revPerm_chord :
    permute ℚ Fin.revPerm (ofDiagram ℚ (chord (0 : Fin 3) 1)) =
        ofDiagram ℚ (chord (1 : Fin 3) 2) ∧
      permute ℚ Fin.revPerm (ofDiagram ℚ (chord (1 : Fin 3) 2)) =
        ofDiagram ℚ (chord (0 : Fin 3) 1) ∧
      permute ℚ Fin.revPerm (ofDiagram ℚ (chord (0 : Fin 3) 2)) =
        ofDiagram ℚ (chord (0 : Fin 3) 2) := by
  unfold permute
  rw [pull_ofDiagram, pull_ofDiagram, pull_ofDiagram,
    show lifts (fun a : Fin 3 => some ((Fin.revPerm (n := 3)).symm a)) (chord (0 : Fin 3) 1) =
      {chord (1 : Fin 3) 2} by decide,
    show lifts (fun a : Fin 3 => some ((Fin.revPerm (n := 3)).symm a)) (chord (1 : Fin 3) 2) =
      {chord (0 : Fin 3) 1} by decide,
    show lifts (fun a : Fin 3 => some ((Fin.revPerm (n := 3)).symm a)) (chord (0 : Fin 3) 2) =
      {chord (0 : Fin 3) 2} by decide]
  exact ⟨add_zero _, add_zero _, add_zero _⟩

/-- A permutation of the strands moves the chord joining two different strands to the chord
joining their images. -/
theorem permute_ofDiagram_chord {ι : Type*} [DecidableEq ι] [Fintype ι] (σ : Equiv.Perm ι)
    {i j : ι} (h : i ≠ j) :
    permute R σ (ofDiagram R (chord i j)) = ofDiagram R (chord (σ i) (σ j)) := by
  apply GradedCompletion.ext
  intro d
  unfold permute
  rw [component_pull, component_ofDiagram, component_ofDiagram, degree_chord, degree_chord]
  split_ifs with hd
  · have h1 : ∀ k : ι, Finset.univ.filter (fun a => some (σ.symm a) = some k) = {σ k} := by
      intro k
      ext a
      rw [Finset.mem_filter, Finset.mem_singleton, Option.some_inj, Equiv.symm_apply_eq]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
    rw [ChordAlgebra.pull_of_chord R _ h, h1, h1, Finset.sum_singleton, Finset.sum_singleton]
  · rw [map_zero]

/-- Permuting by `τ` and then by `σ` is permuting by `σ * τ`, and the identity permutation acts
as the identity: the permutations act on the left. -/
theorem permute_mul_and_one {ι : Type*} [DecidableEq ι] [Fintype ι] (σ τ : Equiv.Perm ι)
    (x : CompletedChordAlgebra R ι) :
    permute R σ (permute R τ x) = permute R (σ * τ) x ∧ permute R 1 x = x :=
  ⟨permute_permute R σ τ x, permute_one R x⟩

/-- Deleting a strand that was added, or either copy of a strand that was doubled, gives back
the element. -/
theorem delete_addStrand_and_double {n : ℕ} (i : Fin (n + 1)) (j : Fin n)
    (x : CompletedChordAlgebra R (Fin n)) :
    delete R i (addStrand R i x) = x ∧ delete R j.castSucc (double R j x) = x ∧
      delete R j.succ (double R j x) = x :=
  ⟨delete_addStrand R i x, delete_castSucc_double R j x, delete_succ_double R j x⟩

/-- The double of a strand is symmetric in the two copies: exchanging the two copies of the
doubled strand fixes the double of every element. -/
theorem permute_swap_double {n : ℕ} (i : Fin n) (x : CompletedChordAlgebra R (Fin n)) :
    permute R (Equiv.swap i.castSucc i.succ) (double R i x) = double R i x := by
  unfold permute double
  rw [pull_pull]
  refine congrArg (fun f => pull R f x) (funext fun c => ?_)
  show some (i.predAbove ((Equiv.swap i.castSucc i.succ).symm c)) = some (i.predAbove c)
  rw [Equiv.symm_swap]
  by_cases h1 : c = i.castSucc
  · rw [h1, Equiv.swap_apply_left, Fin.predAbove_succ_self, Fin.predAbove_castSucc_self]
  · by_cases h2 : c = i.succ
    · rw [h2, Equiv.swap_apply_right, Fin.predAbove_succ_self, Fin.predAbove_castSucc_self]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Doubling a strand and then doubling either of its two copies gives the same result: the
doubling is coassociative, `(Δ ⊗ id) Δ = (id ⊗ Δ) Δ` on the doubled strand. -/
theorem double_castSucc_double {n : ℕ} (i : Fin n) (x : CompletedChordAlgebra R (Fin n)) :
    double R i.castSucc (double R i x) = double R i.succ (double R i x) := by
  unfold double
  rw [pull_pull, pull_pull]
  refine congrArg (fun f => pull R f x) (funext fun c => ?_)
  show some (i.predAbove (i.castSucc.predAbove c)) = some (i.predAbove (i.succ.predAbove c))
  have key : ∀ (m : ℕ) (p : Fin m) (j : Fin (m + 1)),
      ((p.predAbove j : Fin m) : ℕ) = if (p : ℕ) < j then (j : ℕ) - 1 else j := by
    intro m p j
    have hlt : p.castSucc < j ↔ (p : ℕ) < j := Fin.lt_def
    by_cases h : p.castSucc < j
    · rw [Fin.predAbove_of_castSucc_lt _ _ h, Fin.val_pred, if_pos (hlt.mp h)]
    · rw [Fin.predAbove_of_le_castSucc _ _ (not_lt.mp h), Fin.coe_castPred,
        if_neg (fun h' => h (hlt.mpr h'))]
  congr 1
  apply Fin.ext
  rw [key, key, key, key, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

/-- Deleting the second of three strands after the cyclic permutation `1 ↦ 2 ↦ 3 ↦ 1` is the
same as deleting the first strand and then exchanging the two strands that are left: the
strand moved to the second place is the first one, and the last strand comes before the
second. -/
theorem delete_one_permute_finRotate (x : CompletedChordAlgebra R (Fin 3)) :
    delete R 1 (permute R (finRotate 3) x) = permute R (Equiv.swap 0 1) (delete R 0 x) := by
  unfold delete permute
  rw [pull_pull, pull_pull]
  exact congrArg (fun f => pull R f x) (by decide)

end Operations

section RMatrix

variable (R : Type*) [CommRing R] [Algebra ℚ R] {ι : Type*} [DecidableEq ι]

/-- The first terms of `R_ij = exp(u_ij / 2)`: the unit, half the chord, and one eighth of the
square of the chord. -/
theorem component_rMatrix (i j : ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 (rMatrix R i j).val = 1 ∧
      GradedCompletion.component (ChordAlgebra.degreePart R ι) 1 (rMatrix R i j).val =
        algebraMap ℚ R 2⁻¹ • ChordAlgebra.of R ι (chord i j) ∧
      GradedCompletion.component (ChordAlgebra.degreePart R ι) 2 (rMatrix R i j).val =
        algebraMap ℚ R 8⁻¹ •
          (ChordAlgebra.of R ι (chord i j) * ChordAlgebra.of R ι (chord i j)) :=
  ⟨component_zero_rMatrix R i j, component_one_rMatrix R i j, component_two_rMatrix R i j⟩

/-- The term of degree one of the element `R` on two strands over the rationals is half the
chord joining the two strands. -/
theorem component_one_rMatrix_rat :
    GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 2)) 1
        (rMatrix ℚ (0 : Fin 2) 1).val =
      (2⁻¹ : ℚ) • ChordAlgebra.of ℚ (Fin 2) (chord 0 1) :=
  component_one_rMatrix ℚ 0 1

/-- The inverse of `R_ij` is `exp(-u_ij / 2)`, and its term of degree one is minus half the
chord. -/
theorem component_one_rMatrix_inv (i j : ι) :
    (rMatrix R i j)⁻¹.val = GradedCompletion.exp (-halfChord R i j) ∧
      GradedCompletion.component (ChordAlgebra.degreePart R ι) 1 (rMatrix R i j)⁻¹.val =
        -(algebraMap ℚ R 2⁻¹ • ChordAlgebra.of R ι (chord i j)) := by
  refine ⟨rfl, ?_⟩
  show GradedCompletion.component _ 1 (GradedCompletion.exp (-halfChord R i j)) = _
  rw [GradedCompletion.component_one_exp, map_neg, component_halfChord, if_pos rfl]

/-- Deleting either strand of the element `R` on two strands gives the unit. -/
theorem delete_rMatrix (i : Fin 2) : delete R i (rMatrix R 0 1).val = 1 := by
  unfold delete
  rw [pull_rMatrix]
  have h : pull R (fun a : Fin 1 => some (i.succAbove a)) (halfChord R (0 : Fin 2) 1) = 0 := by
    unfold halfChord
    rw [map_smul, pull_ofDiagram, show lifts (fun a : Fin 1 => some (i.succAbove a))
      (chord (0 : Fin 2) 1) = 0 by revert i; decide]
    exact smul_zero _
  rw [h, GradedCompletion.exp_zero]

/-- Doubling each of the two strands of the element `R`: doubling the first strand gives the
exponential of half the sum of the two chords that end on the last strand, and doubling the
second strand gives the exponential of half the sum of the two chords that start on the first
strand: `Δ₁ R = exp((u₁₃ + u₂₃) / 2)` and `Δ₂ R = exp((u₁₂ + u₁₃) / 2)` in the numbering
from `1`. -/
theorem double_rMatrix (i : Fin 2) :
    double R i (rMatrix R 0 1).val =
      GradedCompletion.exp (if i = 0 then halfChord R 0 2 + halfChord R 1 2
        else halfChord R 0 1 + halfChord R 0 2) := by
  unfold double
  rw [pull_rMatrix]
  congr 1
  unfold halfChord
  rw [map_smul, pull_ofDiagram]
  match i with
  | 0 =>
    rw [show lifts (fun a : Fin 3 => some ((0 : Fin 2).predAbove a))
      (chord (0 : Fin 2) 1) = {chord (0 : Fin 3) 2, chord 1 2} by decide]
    show _ • (ofDiagram R (chord (0 : Fin 3) 2) + (ofDiagram R (chord (1 : Fin 3) 2) + 0)) = _
    rw [add_zero, smul_add]
    rfl
  | 1 =>
    rw [show lifts (fun a : Fin 3 => some ((1 : Fin 2).predAbove a))
      (chord (0 : Fin 2) 1) = {chord (0 : Fin 3) 1, chord 0 2} by decide]
    show _ • (ofDiagram R (chord (0 : Fin 3) 1) + (ofDiagram R (chord (0 : Fin 3) 2) + 0)) = _
    rw [add_zero, smul_add]
    rfl

/-- A permutation of the strands moves the element `R_ij` to the element `R` of the images of
the two strands. -/
theorem permute_rMatrix [Fintype ι] (σ : Equiv.Perm ι) {i j : ι} (h : i ≠ j) :
    permute R σ (rMatrix R i j).val = (rMatrix R (σ i) (σ j)).val := by
  have h1 : permute R σ (halfChord R i j) = halfChord R (σ i) (σ j) := by
    unfold halfChord
    rw [map_smul, permute_ofDiagram_chord R σ h]
  unfold permute at h1 ⊢
  rw [pull_rMatrix, h1]
  rfl

/-- The element `R_ij` of two different strands is symmetric in the two strands:
`R_ij = R_ji`. -/
theorem rMatrix_symm {i j : ι} (h : i ≠ j) : rMatrix R i j = rMatrix R j i := by
  apply Units.ext
  show GradedCompletion.exp (halfChord R i j) = GradedCompletion.exp (halfChord R j i)
  unfold halfChord
  rw [chord_comm h]

/-- Exchanging two different strands fixes the element `R` of the two strands. -/
theorem permute_swap_rMatrix [Fintype ι] {i j : ι} (h : i ≠ j) :
    permute R (Equiv.swap i j) (rMatrix R i j).val = (rMatrix R i j).val := by
  rw [permute_rMatrix R _ h, Equiv.swap_apply_left, Equiv.swap_apply_right,
    rMatrix_symm R h.symm]

/-- The element `R₁₂` on three strands under the deletion of each of the three strands:
deleting the third strand gives the element `R` on the two strands that are left, and deleting
one of the first two strands gives the unit. -/
theorem delete_rMatrix_three (i : Fin 3) :
    delete R i (rMatrix R 0 1).val = if i = 2 then (rMatrix R 0 1).val else 1 := by
  unfold delete
  rw [pull_rMatrix]
  have key : pull R (fun a : Fin 2 => some (i.succAbove a)) (halfChord R (0 : Fin 3) 1) =
      if i = 2 then halfChord R (0 : Fin 2) 1 else 0 := by
    unfold halfChord
    rw [map_smul, pull_ofDiagram]
    match i with
    | 0 =>
      rw [show lifts (fun a : Fin 2 => some ((0 : Fin 3).succAbove a))
        (chord (0 : Fin 3) 1) = 0 by decide]
      exact smul_zero _
    | 1 =>
      rw [show lifts (fun a : Fin 2 => some ((1 : Fin 3).succAbove a))
        (chord (0 : Fin 3) 1) = 0 by decide]
      exact smul_zero _
    | 2 =>
      rw [show lifts (fun a : Fin 2 => some ((2 : Fin 3).succAbove a))
        (chord (0 : Fin 3) 1) = {chord (0 : Fin 2) 1} by decide]
      show _ • (ofDiagram R (chord (0 : Fin 2) 1) + 0) = _
      rw [add_zero]
      rfl
  rw [key]
  split_ifs
  · rfl
  · exact GradedCompletion.exp_zero

end RMatrix

end CompletedChordAlgebra

end StrandChord
