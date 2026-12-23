/-
Tests for symmetric elements of the completed algebra of chord diagrams on two strands.
-/
import Canon.StrandChord.Symmetric
import Canon.StrandChord.Associator
import Canon.Lemmas.StrandChord.TwistAssociator
import Canon.Lemmas.StrandChord.Completed
import Canon.Lemmas.StrandChord.PullComp
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for symmetric chord diagrams on two strands

* Examples: the unit; half the chord that joins the two strands; the element
  `R = exp(Ω₁₂ / 2)` and its inverse, over the complex numbers.
* Not symmetric: the chord with both end points on the first strand, whose exchange is the chord
  on the second strand; the difference of these two chords, which the exchange sends to its
  negative.
* The symmetric elements form a subalgebra; `D + D²¹` is symmetric for every `D`; the inverse of
  an invertible symmetric element is symmetric, as the source states; deleting either strand of
  a symmetric element gives the same result.
* The use in the source: the twist of an associator by an invertible symmetric element that
  becomes `1` when either strand is deleted is an associator.
-/

namespace StrandChord

namespace SymmetricSanity

open Diagram CompletedChordAlgebra

/-! ### Examples -/

/-- The unit, the diagram without chords, is symmetric. -/
theorem isSymmetric_one : IsSymmetric (1 : CompletedChordAlgebra ℚ (Fin 2)) :=
  map_one _

/-- Half the chord joining the two strands, `Ω₁₂ / 2`, is symmetric: the exchange of the strands
gives the chord from the second strand to the first, which is the same diagram. -/
theorem isSymmetric_halfChord (R : Type*) [CommRing R] [Algebra ℚ R] :
    IsSymmetric (halfChord R (0 : Fin 2) 1) := by
  unfold IsSymmetric
  rw [permute_halfChord R _ (by decide)]
  show halfChord R (1 : Fin 2) 0 = halfChord R (0 : Fin 2) 1
  unfold halfChord
  rw [chord_comm (by decide : (1 : Fin 2) ≠ 0)]

/-- Over the complex numbers, the element `R = exp(Ω₁₂ / 2)` and its inverse are symmetric. -/
theorem isSymmetric_rMatrix :
    IsSymmetric (rMatrix ℂ (0 : Fin 2) 1).val ∧ IsSymmetric (rMatrix ℂ (0 : Fin 2) 1)⁻¹.val := by
  have h : IsSymmetric (rMatrix ℂ (0 : Fin 2) 1)⁻¹.val := by
    unfold IsSymmetric
    rw [permute_rMatrix_inv ℂ _ (by decide)]
    show (GradedCompletion.exp (-halfChord ℂ (1 : Fin 2) 0)) =
      GradedCompletion.exp (-halfChord ℂ (0 : Fin 2) 1)
    unfold halfChord
    rw [chord_comm (by decide : (1 : Fin 2) ≠ 0)]
  refine ⟨?_, h⟩
  have h' := permute_inv_of_permute_eq ℂ (F := (rMatrix ℂ (0 : Fin 2) 1)⁻¹) h
  rwa [inv_inv] at h'

/-! ### Elements that are not symmetric -/

/-- Deleting the second strand keeps the chord on the first strand. -/
theorem delete_one_ofDiagram_chord :
    delete ℚ 1 (ofDiagram ℚ (chord (0 : Fin 2) 0)) = ofDiagram ℚ (chord (0 : Fin 1) 0) := by
  unfold delete
  rw [pull_ofDiagram,
    show (chord (0 : Fin 2) 0).lifts (fun a : Fin 1 => some ((1 : Fin 2).succAbove a)) =
      {chord 0 0} by decide]
  simp

/-- Deleting the first strand keeps the chord on the second strand, as the chord on the only
strand that is left. -/
theorem delete_zero_ofDiagram_chord :
    delete ℚ 0 (ofDiagram ℚ (chord (1 : Fin 2) 1)) = ofDiagram ℚ (chord (0 : Fin 1) 0) := by
  unfold delete
  rw [pull_ofDiagram,
    show (chord (1 : Fin 2) 1).lifts (fun a : Fin 1 => some ((0 : Fin 2).succAbove a)) =
      {chord 0 0} by decide]
  simp

/-- The class of a diagram is not zero in the completed algebra over the rational numbers. -/
theorem ofDiagram_ne_zero {n : ℕ} (D : Diagram (Fin n)) : ofDiagram ℚ D ≠ 0 := by
  intro h
  have h1 := congrArg (GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin n)) D.degree) h
  rw [component_ofDiagram, if_pos rfl, map_zero] at h1
  exact ChordAlgebra.of_ne_zero ℚ (Fin n) D h1

/-- The chord with both end points on the first strand is not symmetric. -/
theorem not_isSymmetric_ofDiagram_chord :
    ¬ IsSymmetric (ofDiagram ℚ (chord (0 : Fin 2) 0)) := by
  intro h
  have h1 := delete_one_eq_delete_zero_of_permute_eq ℚ h
  rw [delete_one_ofDiagram_chord,
    delete_ofDiagram_of_count_ne_zero ℚ 0 (D := chord (0 : Fin 2) 0) (by decide)] at h1
  exact ofDiagram_ne_zero _ h1

/-- The difference of the chord on the first strand and the chord on the second strand, which
the exchange of the strands sends to its negative, is not symmetric. -/
theorem not_isSymmetric_sub :
    ¬ IsSymmetric (ofDiagram ℚ (chord (0 : Fin 2) 0) - ofDiagram ℚ (chord (1 : Fin 2) 1)) := by
  intro h
  have h1 := delete_one_eq_delete_zero_of_permute_eq ℚ h
  rw [map_sub, map_sub, delete_one_ofDiagram_chord, delete_zero_ofDiagram_chord,
    delete_ofDiagram_of_count_ne_zero ℚ 0 (D := chord (0 : Fin 2) 0) (by decide),
    delete_ofDiagram_of_count_ne_zero ℚ 1 (D := chord (1 : Fin 2) 1) (by decide),
    sub_zero, zero_sub] at h1
  have h2 : (2 : ℚ) • ofDiagram ℚ (chord (0 : Fin 1) 0) = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h1]
    exact add_neg_cancel _
  have h3 := congrArg (fun y => (2⁻¹ : ℚ) • y) h2
  simp only [smul_smul, smul_zero] at h3
  norm_num at h3
  exact ofDiagram_ne_zero _ h3

/-! ### Properties -/

section Properties

variable {R : Type*} [CommRing R]

/-- The symmetric elements form a subalgebra: sums, products and scalar multiples of symmetric
elements are symmetric, and the scalars are symmetric. -/
theorem exists_subalgebra_isSymmetric :
    ∃ S : Subalgebra R (CompletedChordAlgebra R (Fin 2)), ∀ D, D ∈ S ↔ IsSymmetric D :=
  ⟨AlgHom.equalizer (permute R (Equiv.swap 0 1)) (AlgHom.id R _), fun _ => Iff.rfl⟩

/-- For every `D` the sum `D + D²¹` is symmetric: exchanging the strands twice gives back `D`. -/
theorem isSymmetric_add_permute (D : CompletedChordAlgebra R (Fin 2)) :
    IsSymmetric (D + permute R (Equiv.swap 0 1) D) := by
  unfold IsSymmetric
  rw [map_add, permute_permute, Equiv.swap_mul_self, permute_one, add_comm]

/-- The inverse of an invertible symmetric element is symmetric. -/
theorem isSymmetric_inv {F : (CompletedChordAlgebra R (Fin 2))ˣ} (h : IsSymmetric F.val) :
    IsSymmetric F⁻¹.val :=
  permute_inv_of_permute_eq R h

/-- Deleting the second strand of a symmetric element gives the same as deleting the first. -/
theorem delete_eq_of_isSymmetric {D : CompletedChordAlgebra R (Fin 2)} (h : IsSymmetric D) :
    delete R 1 D = delete R 0 D :=
  delete_one_eq_delete_zero_of_permute_eq R h

/-- The source's use: twisting an associator by an invertible symmetric element `F` with
`ε₁(F) = ε₂(F) = 1` gives an associator. -/
theorem isAssociator_twist_of_isSymmetric [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}
    (hΦ : IsAssociator R Φ) (F : (CompletedChordAlgebra R (Fin 2))ˣ) (hsym : IsSymmetric F.val)
    (h0 : delete R 0 F.val = 1) (h1 : delete R 1 F.val = 1) :
    IsAssociator R (twist R F Φ) :=
  isAssociator_twist R hΦ F hsym ⟨1, by rw [h0, map_one]⟩ ⟨1, by rw [h1, map_one]⟩

end Properties

end SymmetricSanity

end StrandChord
