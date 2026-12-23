/-
Tests for the action of the symmetric group on chord diagrams on three strands.
-/
import Canon.StrandChord.StrandPermutation
import Canon.StrandChord.Completion.Sanity
import Canon.Lemmas.StrandChord.PermuteChord

/-!
# Tests for the rearrangement of three strands

* On `A(3)`: the chord joining the strands `i` and `j` goes to the chord joining `σ i` and
  `σ j`; the values `u₁₂^{231} = u₂₃`, `u₁₃^{213} = u₂₃` and `(u₁₂ u₂₃)^{231} = u₂₃ u₁₃`; the
  laws of an action of the group `S₃`; each permutation acts by an automorphism that keeps the
  number of chords.
* On `Â(3)`: the action is the action on `A(3)` on the term of each degree, and on the class of a
  diagram; the same values and laws, with `u₁₂^{321} = u₂₃`, `u₂₃^{321} = u₁₂`,
  `u₁₃^{321} = u₁₃` and `u₁₃^{213} = u₂₃`.
* What fails: the action is not trivial, and `u₁₂^{231}` is not `u₁₃`, the value for the inverse
  permutation.
* The elements `R_ij` are permuted as the chords are.
-/

namespace StrandChord.StrandPermutationSanity

open StrandChord CompletedChordAlgebra Diagram

section General

variable (R : Type*) [CommRing R]

/-- Property. On `A(3)` the chord joining two different strands `i` and `j` goes to the chord
joining the strands `σ i` and `σ j`. -/
theorem onChordAlgebra_of_chord (σ : Equiv.Perm (Fin 3)) {i j : Fin 3} (h : i ≠ j) :
    strandPermutation.onChordAlgebra R σ (ChordAlgebra.of R (Fin 3) (chord i j)) =
      ChordAlgebra.of R (Fin 3) (chord (σ i) (σ j)) := by
  have h1 : ∀ k : Fin 3, Finset.univ.filter (fun a => some (σ.symm a) = some k) = {σ k} := by
    intro k
    ext a
    rw [Finset.mem_filter, Finset.mem_singleton, Option.some_inj, Equiv.symm_apply_eq]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  unfold strandPermutation.onChordAlgebra
  rw [ChordAlgebra.pull_of_chord R _ h, h1, h1, Finset.sum_singleton, Finset.sum_singleton]

/-- Property. The laws of an action of the group `S₃` on `A(3)`: acting by `τ` and then by `σ`
is acting by `σ τ`, and the identity permutation acts as the identity. -/
theorem onChordAlgebra_mul_and_one (σ τ : Equiv.Perm (Fin 3)) (x : ChordAlgebra R (Fin 3)) :
    strandPermutation.onChordAlgebra R σ (strandPermutation.onChordAlgebra R τ x) =
        strandPermutation.onChordAlgebra R (σ * τ) x ∧
      strandPermutation.onChordAlgebra R 1 x = x :=
  ⟨ChordAlgebra.pull_pull R _ _ x, DFunLike.congr_fun (ChordAlgebra.pull_some R) x⟩

/-- Property. Each permutation acts on `A(3)` by an automorphism of the algebra, the action of
the inverse permutation being the inverse. -/
theorem onChordAlgebra_bijective (σ : Equiv.Perm (Fin 3)) :
    Function.Bijective (strandPermutation.onChordAlgebra R σ) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨strandPermutation.onChordAlgebra R σ⁻¹, fun x => ?_, fun x => ?_⟩
  · rw [(onChordAlgebra_mul_and_one R σ⁻¹ σ x).1, inv_mul_cancel]
    exact (onChordAlgebra_mul_and_one R 1 1 x).2
  · rw [(onChordAlgebra_mul_and_one R σ σ⁻¹ x).1, mul_inv_cancel]
    exact (onChordAlgebra_mul_and_one R 1 1 x).2

/-- Property. The action on `A(3)` keeps the number of chords: a combination of diagrams with
`d` chords goes to such a combination. This is what lets the action pass to the completion. -/
theorem onChordAlgebra_mem_degreePart (σ : Equiv.Perm (Fin 3)) (d : ℕ)
    (a : ChordAlgebra R (Fin 3)) (ha : a ∈ ChordAlgebra.degreePart R (Fin 3) d) :
    strandPermutation.onChordAlgebra R σ a ∈ ChordAlgebra.degreePart R (Fin 3) d :=
  ChordAlgebra.pull_mem_degreePart R _ d a ha

/-- Property. The action on the completion `Â(3)` is the action on `A(3)` on the term of each
degree of a formal sum. -/
theorem component_strandPermutation (σ : Equiv.Perm (Fin 3)) (d : ℕ)
    (x : CompletedChordAlgebra R (Fin 3)) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) d (strandPermutation R σ x) =
      strandPermutation.onChordAlgebra R σ
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) d x) :=
  component_pull_eq R _ d x

/-- Property. The class in `Â(3)` of a diagram `D` goes to the formal sum whose only term, in
the degree that is the number of chords of `D`, is the image of the class of `D` in `A(3)`. -/
theorem component_strandPermutation_ofDiagram (σ : Equiv.Perm (Fin 3)) (d : ℕ)
    (D : Diagram (Fin 3)) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) d
        (strandPermutation R σ (ofDiagram R D)) =
      if d = D.degree then strandPermutation.onChordAlgebra R σ (ChordAlgebra.of R (Fin 3) D)
      else 0 := by
  rw [component_strandPermutation, component_ofDiagram_eq]
  split_ifs
  · rfl
  · exact map_zero _

/-- Property. On `Â(3)` the chord joining two different strands `i` and `j` goes to the chord
joining the strands `σ i` and `σ j`. -/
theorem strandPermutation_chord (σ : Equiv.Perm (Fin 3)) {i j : Fin 3} (h : i ≠ j) :
    strandPermutation R σ (ofDiagram R (chord i j)) = ofDiagram R (chord (σ i) (σ j)) :=
  permute_ofDiagram_chord R σ h

/-- Property. The laws of an action of the group `S₃` on `Â(3)`: acting by `τ` and then by `σ`
is acting by `σ τ`, and the identity permutation acts as the identity. -/
theorem strandPermutation_mul_and_one (σ τ : Equiv.Perm (Fin 3))
    (x : CompletedChordAlgebra R (Fin 3)) :
    strandPermutation R σ (strandPermutation R τ x) = strandPermutation R (σ * τ) x ∧
      strandPermutation R 1 x = x :=
  permute_mul_and_one R σ τ x

/-- Property. Each permutation acts on `Â(3)` by an automorphism of the algebra, the action of
the inverse permutation being the inverse. -/
theorem strandPermutation_bijective (σ : Equiv.Perm (Fin 3)) :
    Function.Bijective (strandPermutation R σ) := by
  refine Function.bijective_iff_has_inverse.2 ⟨strandPermutation R σ⁻¹, fun x => ?_, fun x => ?_⟩
  · rw [(strandPermutation_mul_and_one R σ⁻¹ σ x).1, inv_mul_cancel]
    exact (strandPermutation_mul_and_one R 1 1 x).2
  · rw [(strandPermutation_mul_and_one R σ σ⁻¹ x).1, mul_inv_cancel]
    exact (strandPermutation_mul_and_one R 1 1 x).2

/-- Property. On `Â(3)` the action is the action `StrandChord.CompletedChordAlgebra.permute` of
the permutations of any finite set of strands, for three strands. -/
theorem strandPermutation_eq_permute (σ : Equiv.Perm (Fin 3))
    (x : CompletedChordAlgebra R (Fin 3)) : strandPermutation R σ x = permute R σ x :=
  rfl

end General

/-- Value. In `A(3)`, `u₁₂^{231} = u₂₃`: the cyclic permutation `1 ↦ 2 ↦ 3 ↦ 1` moves the chord
joining the first two strands to the chord joining the last two. -/
theorem onChordAlgebra_finRotate_chord :
    strandPermutation.onChordAlgebra ℚ (finRotate 3) (ChordAlgebra.of ℚ (Fin 3) (chord 0 1)) =
      ChordAlgebra.of ℚ (Fin 3) (chord 1 2) := by
  rw [onChordAlgebra_of_chord ℚ _ (by decide)]
  rfl

/-- Value. In `A(3)`, `u₁₃^{213} = u₂₃`, for the exchange of the first two strands. -/
theorem onChordAlgebra_swap_chord :
    strandPermutation.onChordAlgebra ℚ (Equiv.swap 0 1) (ChordAlgebra.of ℚ (Fin 3) (chord 0 2)) =
      ChordAlgebra.of ℚ (Fin 3) (chord 1 2) := by
  rw [onChordAlgebra_of_chord ℚ _ (by decide)]
  rfl

/-- Example. In `A(3)`, a diagram with two chords: `(u₁₂ u₂₃)^{231} = u₂₃ u₁₃`, the image of a
stack of diagrams being the stack of the images. -/
theorem onChordAlgebra_finRotate_chord_mul_chord :
    strandPermutation.onChordAlgebra ℚ (finRotate 3)
        (ChordAlgebra.of ℚ (Fin 3) (chord 0 1 * chord 1 2)) =
      ChordAlgebra.of ℚ (Fin 3) (chord 1 2 * chord 2 0) := by
  rw [map_mul, map_mul, map_mul, onChordAlgebra_of_chord ℚ _ (by decide),
    onChordAlgebra_of_chord ℚ _ (by decide)]
  rfl

/-- Two diagrams with one chord that have the same class in `A(3)` have the same class in
`Â(3)`. -/
theorem ofDiagram_eq_of_of_eq {D E : Diagram (Fin 3)} (hD : D.degree = 1) (hE : E.degree = 1)
    (h : ChordAlgebra.of ℚ (Fin 3) D = ChordAlgebra.of ℚ (Fin 3) E) :
    ofDiagram ℚ D = ofDiagram ℚ E := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_ofDiagram_eq, component_ofDiagram_eq, hD, hE, h]

/-- In `A(3)` the chords `u₁₂` and `u₁₃` are different from the chord `u₂₃`. -/
theorem of_chord_ne {j : Fin 3} (hj : j ≠ 0) :
    ChordAlgebra.of ℚ (Fin 3) (chord 0 j) ≠ ChordAlgebra.of ℚ (Fin 3) (chord 1 2) := by
  intro h
  have h1 := ofDiagram_eq_of_of_eq (degree_chord _ _) (degree_chord _ _) h
  have h0 : ∀ j : Fin 3, j ≠ 0 → j = 1 ∨ j = 2 := by decide
  rcases h0 j hj with rfl | rfl
  · exact ofDiagram_chord_zero_one_ne_chord_one_two ℚ h1
  · exact ofDiagram_chord_zero_two_ne_chord_one_two ℚ h1

/-- Non-example. The action on `A(3)` is not trivial: `u₁₂^{231}` is not `u₁₂`. -/
theorem onChordAlgebra_finRotate_chord_ne :
    strandPermutation.onChordAlgebra ℚ (finRotate 3) (ChordAlgebra.of ℚ (Fin 3) (chord 0 1)) ≠
      ChordAlgebra.of ℚ (Fin 3) (chord 0 1) := by
  rw [onChordAlgebra_finRotate_chord]
  exact (of_chord_ne (by decide)).symm

/-- Non-example. In `A(3)`, `u₁₂^{231}` is not `u₁₃`, the image of `u₁₂` under the inverse
permutation `1 ↦ 3`, `2 ↦ 1`, `3 ↦ 2`: the strand `a` moves to the place `σ a`, not to
`σ⁻¹ a`. -/
theorem onChordAlgebra_finRotate_chord_ne_inv :
    strandPermutation.onChordAlgebra ℚ (finRotate 3) (ChordAlgebra.of ℚ (Fin 3) (chord 0 1)) ≠
      ChordAlgebra.of ℚ (Fin 3) (chord 0 2) := by
  rw [onChordAlgebra_finRotate_chord]
  exact (of_chord_ne (by decide)).symm

/-- Value. In `Â(3)`, `u₁₂^{231} = u₂₃`. -/
theorem strandPermutation_finRotate_chord :
    strandPermutation ℚ (finRotate 3) (ofDiagram ℚ (chord (0 : Fin 3) 1)) =
      ofDiagram ℚ (chord (1 : Fin 3) 2) :=
  permute_finRotate_chord

/-- Value. In `Â(3)`, `u₁₂^{321} = u₂₃`, `u₂₃^{321} = u₁₂` and `u₁₃^{321} = u₁₃`, for the
reversal `1 ↦ 3`, `2 ↦ 2`, `3 ↦ 1` of the strands. -/
theorem strandPermutation_revPerm_chord :
    strandPermutation ℚ Fin.revPerm (ofDiagram ℚ (chord (0 : Fin 3) 1)) =
        ofDiagram ℚ (chord (1 : Fin 3) 2) ∧
      strandPermutation ℚ Fin.revPerm (ofDiagram ℚ (chord (1 : Fin 3) 2)) =
        ofDiagram ℚ (chord (0 : Fin 3) 1) ∧
      strandPermutation ℚ Fin.revPerm (ofDiagram ℚ (chord (0 : Fin 3) 2)) =
        ofDiagram ℚ (chord (0 : Fin 3) 2) :=
  permute_revPerm_chord

/-- Value. In `Â(3)`, `u₁₃^{213} = u₂₃`, for the exchange of the first two strands. -/
theorem strandPermutation_swap_chord :
    strandPermutation ℚ (Equiv.swap 0 1) (ofDiagram ℚ (chord (0 : Fin 3) 2)) =
      ofDiagram ℚ (chord (1 : Fin 3) 2) := by
  rw [strandPermutation_chord ℚ _ (by decide)]
  rfl

/-- Non-example. The action on `Â(3)` is not trivial: `u₁₂^{231}` is not `u₁₂`. -/
theorem strandPermutation_finRotate_chord_ne :
    strandPermutation ℚ (finRotate 3) (ofDiagram ℚ (chord (0 : Fin 3) 1)) ≠
      ofDiagram ℚ (chord (0 : Fin 3) 1) := by
  rw [strandPermutation_finRotate_chord]
  exact (ofDiagram_chord_zero_one_ne_chord_one_two ℚ).symm

/-- Non-example. In `Â(3)`, `u₁₂^{231}` is not `u₁₃`, the image of `u₁₂` under the inverse
permutation. -/
theorem strandPermutation_finRotate_chord_ne_inv :
    strandPermutation ℚ (finRotate 3) (ofDiagram ℚ (chord (0 : Fin 3) 1)) ≠
      ofDiagram ℚ (chord (0 : Fin 3) 2) := by
  rw [strandPermutation_finRotate_chord]
  exact (ofDiagram_chord_zero_two_ne_chord_one_two ℚ).symm

/-- Property. The elements `R_ij = exp (u_ij / 2)` are permuted as the chords are: the image of
`R_ij` is the element `R` of the strands `σ i` and `σ j`. -/
theorem strandPermutation_rMatrix (R : Type*) [CommRing R] [Algebra ℚ R]
    (σ : Equiv.Perm (Fin 3)) {i j : Fin 3} (h : i ≠ j) :
    strandPermutation R σ (rMatrix R i j).val = (rMatrix R (σ i) (σ j)).val :=
  permute_rMatrix R σ h

end StrandChord.StrandPermutationSanity
