/-
Tests for the coboundary on chord diagrams on strands.
-/
import Canon.Published2.ChordAssociator.Coboundary
import Canon.Lemmas.StrandChord.PermuteChord
import Canon.Lemmas.StrandChord.PullComp

/-!
# Tests for `Published2.ChordAssociator.coboundary`

The coboundary is written out on one and on two strands, and applied twice it is zero there. The
diagram with one chord between two strands is a cocycle, its square is not.
-/

namespace Published2.ChordAssociator.CoboundarySanity

open StrandChord StrandChord.CompletedChordAlgebra

variable {R : Type*} [CommRing R]

/-- On one strand the coboundary is `id ⊗ ψ - Δψ + ψ ⊗ id`. -/
theorem coboundary_one (ψ : CompletedChordAlgebra R (Fin 1)) :
    coboundary R 1 ψ = idTensor R ψ - double R 0 ψ + tensorId R ψ := by
  simp [coboundary, sub_eq_add_neg]

/-- On two strands the coboundary is `ψ₂₃ - (Δ ⊗ id)ψ + (id ⊗ Δ)ψ - ψ₁₂`. -/
theorem coboundary_two (ψ : CompletedChordAlgebra R (Fin 2)) :
    coboundary R 2 ψ = idTensor R ψ - double R 0 ψ + double R 1 ψ - tensorId R ψ := by
  simp [coboundary, sub_eq_add_neg, add_assoc, Fin.sum_univ_two, pow_succ]

/-- On three strands. -/
theorem coboundary_three (ψ : CompletedChordAlgebra R (Fin 3)) :
    coboundary R 3 ψ =
      idTensor R ψ - double R 0 ψ + double R 1 ψ - double R 2 ψ + tensorId R ψ := by
  simp [coboundary, sub_eq_add_neg, add_assoc, Fin.sum_univ_three, pow_succ]

/-- Two composites of maps of strands that agree give the same map on chord diagrams. -/
private theorem pull_pull_eq {ι κ κ' μ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq κ']
    [DecidableEq μ] [Fintype κ] [Fintype κ'] [Fintype μ] {f : κ → Option ι} {g : μ → Option κ}
    {f' : κ' → Option ι} {g' : μ → Option κ'} (x : CompletedChordAlgebra R ι)
    (h : (fun c => (g c).bind f) = fun c => (g' c).bind f') :
    pull R g (pull R f x) = pull R g' (pull R f' x) := by
  rw [pull_pull, pull_pull, h]

/-- The coboundary of a coboundary of an element on one strand is zero. -/
theorem coboundary_coboundary_one (ψ : CompletedChordAlgebra R (Fin 1)) :
    coboundary R 2 (coboundary R 1 ψ) = 0 := by
  have h10 : double R 0 (idTensor R ψ) = idTensor R (idTensor R ψ) := pull_pull_eq ψ (by decide)
  have h20 : double R 1 (idTensor R ψ) = idTensor R (double R 0 ψ) := pull_pull_eq ψ (by decide)
  have h21 : double R 1 (double R 0 ψ) = double R 0 (double R 0 ψ) := pull_pull_eq ψ (by decide)
  have h30 : tensorId R (idTensor R ψ) = idTensor R (tensorId R ψ) := pull_pull_eq ψ (by decide)
  have h31 : tensorId R (double R 0 ψ) = double R 0 (tensorId R ψ) := pull_pull_eq ψ (by decide)
  have h32 : tensorId R (tensorId R ψ) = double R 1 (tensorId R ψ) := pull_pull_eq ψ (by decide)
  rw [coboundary_one, coboundary_two]
  simp only [map_add, map_sub, h10, h20, h21, h30, h31, h32]
  abel

/-- The coboundary of a coboundary of an element on two strands is zero. -/
theorem coboundary_coboundary_two (ψ : CompletedChordAlgebra R (Fin 2)) :
    coboundary R 3 (coboundary R 2 ψ) = 0 := by
  have h10 : double R 0 (idTensor R ψ) = idTensor R (idTensor R ψ) := pull_pull_eq ψ (by decide)
  have h20 : double R 1 (idTensor R ψ) = idTensor R (double R 0 ψ) := pull_pull_eq ψ (by decide)
  have h21 : double R 1 (double R 0 ψ) = double R 0 (double R 0 ψ) := pull_pull_eq ψ (by decide)
  have h30 : double R 2 (idTensor R ψ) = idTensor R (double R 1 ψ) := pull_pull_eq ψ (by decide)
  have h31 : double R 2 (double R 0 ψ) = double R 0 (double R 1 ψ) := pull_pull_eq ψ (by decide)
  have h32 : double R 2 (double R 1 ψ) = double R 1 (double R 1 ψ) := pull_pull_eq ψ (by decide)
  have h40 : tensorId R (idTensor R ψ) = idTensor R (tensorId R ψ) := pull_pull_eq ψ (by decide)
  have h41 : tensorId R (double R 0 ψ) = double R 0 (tensorId R ψ) := pull_pull_eq ψ (by decide)
  have h42 : tensorId R (double R 1 ψ) = double R 1 (tensorId R ψ) := pull_pull_eq ψ (by decide)
  have h43 : tensorId R (tensorId R ψ) = double R 2 (tensorId R ψ) := pull_pull_eq ψ (by decide)
  rw [coboundary_two, coboundary_three]
  simp only [map_add, map_sub, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43]
  abel

/-- The image of a chord between two different strands under a map of strands, with the strands over
its two ends given. -/
private theorem pull_ofDiagram_chord {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]
    {f : κ → Option ι} {i j : ι} {s t : Finset κ} (h : i ≠ j)
    (hs : Finset.univ.filter (fun a => f a = some i) = s)
    (ht : Finset.univ.filter (fun b => f b = some j) = t) :
    pull ℚ f (ofDiagram ℚ (Diagram.chord i j)) =
      ∑ a ∈ s, ∑ b ∈ t, ofDiagram ℚ (Diagram.chord a b) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_pull, component_ofDiagram, Diagram.degree_chord]
  simp only [map_sum, component_ofDiagram, Diagram.degree_chord]
  split_ifs
  · rw [ChordAlgebra.pull_of_chord ℚ f h, hs, ht]
  · simp

/-- The values of the four maps on the chord between the two strands. -/
private theorem values : idTensor ℚ (ofDiagram ℚ (Diagram.chord (0 : Fin 2) 1)) =
      ofDiagram ℚ (Diagram.chord (1 : Fin 3) 2) ∧
    double ℚ 0 (ofDiagram ℚ (Diagram.chord (0 : Fin 2) 1)) =
      ofDiagram ℚ (Diagram.chord (0 : Fin 3) 2) + ofDiagram ℚ (Diagram.chord (1 : Fin 3) 2) ∧
    double ℚ 1 (ofDiagram ℚ (Diagram.chord (0 : Fin 2) 1)) =
      ofDiagram ℚ (Diagram.chord (0 : Fin 3) 1) + ofDiagram ℚ (Diagram.chord (0 : Fin 3) 2) ∧
    tensorId ℚ (ofDiagram ℚ (Diagram.chord (0 : Fin 2) 1)) =
      ofDiagram ℚ (Diagram.chord (0 : Fin 3) 1) :=
  ⟨(pull_ofDiagram_chord (s := {1}) (t := {2}) zero_ne_one (by decide) (by decide)).trans
      (by simp),
    (pull_ofDiagram_chord (s := {0, 1}) (t := {2}) zero_ne_one (by decide) (by decide)).trans
      (by simp),
    (pull_ofDiagram_chord (s := {0}) (t := {1, 2}) zero_ne_one (by decide) (by decide)).trans
      (by simp),
    (pull_ofDiagram_chord (s := {0}) (t := {1}) zero_ne_one (by decide) (by decide)).trans
      (by simp)⟩

/-- The diagram with one chord between the two strands is a cocycle. -/
theorem coboundary_chord : coboundary ℚ 2 (ofDiagram ℚ (Diagram.chord (0 : Fin 2) 1)) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := values
  rw [coboundary_two, h1, h2, h3, h4]
  abel

/-- The square of this diagram is not a cocycle. -/
theorem coboundary_chord_sq :
    coboundary ℚ 2 (ofDiagram ℚ (Diagram.chord (0 : Fin 2) 1 * Diagram.chord 0 1)) ≠ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := values
  rw [coboundary_two, ofDiagram_mul, map_mul, map_mul, map_mul, map_mul, h1, h2, h3, h4]
  intro h
  simp only [add_mul, mul_add, ← ofDiagram_mul] at h
  have h5 := congrArg (GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 2) h
  simp only [map_add, map_sub, component_ofDiagram, Diagram.degree_mul, Diagram.degree_chord,
    map_zero, if_true] at h5
  have h6 := congrArg (ChordAlgebra.braidFunctional ℚ) h5
  simp only [map_add, map_sub, ChordAlgebra.braidFunctional_of, map_zero] at h6
  norm_cast at h6

end Published2.ChordAssociator.CoboundarySanity
