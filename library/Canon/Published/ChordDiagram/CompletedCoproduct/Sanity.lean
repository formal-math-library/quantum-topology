/-
Tests for the coproduct of the completed algebra of chord diagrams.
-/
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Lemmas.StrandChord.Antipode
import Canon.Lemmas.StrandChord.Completed
import Canon.Published.ChordDiagram.CompletedCoproduct

/-!
# Tests for the coproduct of the completed algebra of chord diagrams

In the completed tensor square `Â ⊗̂ Â`, the element `x ⊗ y` is `(x ⊗ 1) * (1 ⊗ y)`, which is
`gradedLeft _ x * gradedRight _ y`.

* The value on a formal sum is the formal sum of the values of the coproduct of `A`, and the value on
  a diagram is the sum over the divisions of its chords.
* The map is a homomorphism of algebras.
* The exponential of half a chord, which has infinitely many terms, is group-like.
* A chord is primitive, and neither a chord nor a stack of two chords is group-like.
-/

namespace Published.ChordDiagram.CompletedCoproductSanity

open StatementNotions StrandChord ChordAlgebra CompletedChordAlgebra Diagram GradedCompletion
open scoped TensorProduct

variable (R : Type*) [CommRing R] (ι : Type*) [DecidableEq ι]

/-- Property. The term of degree `d` of the coproduct of a formal sum is the coproduct of its term
of degree `d`. -/
theorem component_completedComul (d : ℕ) (x : CompletedChordAlgebra R ι) :
    component (tensorFiltration (degreePart R ι) (degreePart R ι)) d (completedComul R ι x) =
      comul R ι (component (degreePart R ι) d x) :=
  component_mapL _ _ d x

/-- The tensor product of two diagrams, as an element of the completed tensor square, has one
term. -/
theorem component_tmul_ofDiagram (d : ℕ) (D E : Diagram ι) :
    component (tensorFiltration (degreePart R ι) (degreePart R ι)) d
        (gradedLeft (degreePart R ι) (ofDiagram R D) *
          gradedRight (degreePart R ι) (ofDiagram R E)) =
      if d = D.degree + E.degree then of R ι D ⊗ₜ[R] of R ι E else 0 := by
  rw [component_mul]
  simp only [component_gradedLeft, component_gradedRight, component_ofDiagram,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem (D.degree, E.degree)
      (Finset.HasAntidiagonal.mem_antidiagonal.2 h.symm)]
    · rw [if_pos rfl, if_pos rfl]
    · intro q _ hq
      split_ifs with h1 h2
      · exact absurd (Prod.ext h1 h2) hq
      all_goals simp
  · refine Finset.sum_eq_zero fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    split_ifs with h1 h2
    · exact absurd (by rw [← hq, h1, h2]) h
    all_goals simp

/-- Value. A diagram `D` goes to the sum, over the sets `C` of its chords, of the diagram with the
chords `C` tensor the diagram with the other chords. -/
theorem completedComul_ofDiagram (D : Diagram ι) :
    completedComul R ι (ofDiagram R D) = ∑ C ∈ D.chords.powerset,
      gradedLeft (degreePart R ι) (ofDiagram R (ofRaw C)) *
        gradedRight (degreePart R ι) (ofDiagram R (ofRaw (D.chords \ C))) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_completedComul, component_ofDiagram, map_sum]
  have h : ∀ C ∈ D.chords.powerset, (ofRaw C).degree + (ofRaw (D.chords \ C)).degree = D.degree :=
    fun C hC => by
      have hC' := Finset.mem_powerset.1 hC
      rw [degree_ofRaw (D.isValid_chords.subset hC'),
        degree_ofRaw (D.isValid_chords.subset Finset.sdiff_subset), add_comm]
      exact Finset.card_sdiff_add_card_eq_card hC'
  rw [Finset.sum_congr rfl fun C hC => by rw [component_tmul_ofDiagram, h C hC]]
  split_ifs with hd
  · exact comul_of R ι D
  · rw [map_zero, Finset.sum_const_zero]

/-- Property. The coproduct of the completed algebra is a homomorphism of algebras. -/
theorem completedComul_mul (x y : CompletedChordAlgebra R ι) :
    completedComul R ι (x * y) = completedComul R ι x * completedComul R ι y := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_completedComul, component_mul, component_mul, map_sum]
  exact Finset.sum_congr rfl fun q _ => by
    rw [comul_mul, component_completedComul, component_completedComul]

/-- Property. The unit goes to the unit. -/
theorem completedComul_one : completedComul R ι 1 = 1 := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_completedComul, component_one, component_one]
  split_ifs
  · exact comul_one R ι
  · exact map_zero _

/-- Value. A diagram with one chord is primitive. -/
theorem completedComul_ofDiagram_chord (i j : ι) :
    completedComul R ι (ofDiagram R (chord i j)) =
      gradedLeft (degreePart R ι) (ofDiagram R (chord i j)) +
        gradedRight (degreePart R ι) (ofDiagram R (chord i j)) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_completedComul, map_add, component_gradedLeft, component_gradedRight,
    component_ofDiagram]
  split_ifs
  · exact comul_of_chord R i j
  · simp

/-- Example. The exponential of half a chord is group-like. -/
theorem completedComul_rMatrix [Algebra ℚ R] (i j : ι) :
    completedComul R ι (rMatrix R i j).val =
      gradedLeft (degreePart R ι) (rMatrix R i j).val *
        gradedRight (degreePart R ι) (rMatrix R i j).val := by
  have h0 := component_zero_halfChord R i j
  have h : completedComul R ι (halfChord R i j) = gradedLeft (degreePart R ι) (halfChord R i j) +
      gradedRight (degreePart R ι) (halfChord R i j) := by
    unfold halfChord
    rw [map_smul, map_smul, map_smul, completedComul_ofDiagram_chord, smul_add]
  let δ : ChordAlgebra R ι →ₐ[R] ChordAlgebra R ι ⊗[R] ChordAlgebra R ι :=
    AlgHom.ofLinearMap (comul R ι) (comul_one R ι) (comul_mul R)
  have hδ : ∀ d, ∀ a ∈ degreePart R ι d,
      δ a ∈ tensorFiltration (degreePart R ι) (degreePart R ι) d :=
    fun _ _ hx => comul_mem_tensorFiltration hx
  have hΔ (x : CompletedChordAlgebra R ι) :
      completedComul R ι x = GradedCompletion.map δ hδ x :=
    GradedCompletion.ext fun d => by
      rw [component_completedComul, component_map]
      rfl
  have hl : gradedLeft (degreePart R ι) (GradedCompletion.exp (halfChord R i j)) =
      GradedCompletion.exp (gradedLeft (degreePart R ι) (halfChord R i j)) := map_exp _ _ _
  have hr : gradedRight (degreePart R ι) (GradedCompletion.exp (halfChord R i j)) =
      GradedCompletion.exp (gradedRight (degreePart R ι) (halfChord R i j)) := map_exp _ _ _
  change completedComul R ι (GradedCompletion.exp (halfChord R i j)) =
    gradedLeft _ (GradedCompletion.exp (halfChord R i j)) *
      gradedRight _ (GradedCompletion.exp (halfChord R i j))
  rw [hΔ, map_exp, ← hΔ, h, hl, hr]
  refine exp_add ?_ ?_ (commute_gradedLeft_gradedRight _ _)
  · rw [component_gradedLeft, h0, TensorProduct.zero_tmul]
  · rw [component_gradedRight, h0, TensorProduct.tmul_zero]

/-- Non-example. A diagram with one chord is not group-like. -/
theorem completedComul_ofDiagram_chord_ne (i j : ι) [Nontrivial R] :
    completedComul R ι (ofDiagram R (chord i j)) ≠
      gradedLeft (degreePart R ι) (ofDiagram R (chord i j)) *
        gradedRight (degreePart R ι) (ofDiagram R (chord i j)) := by
  intro h
  have h1 := congrArg (component (tensorFiltration (degreePart R ι) (degreePart R ι)) 2) h
  rw [component_completedComul, component_tmul_ofDiagram, component_ofDiagram, degree_chord,
    if_neg (by decide), if_pos rfl, map_zero] at h1
  have h2 := congrArg (augmentationSq R ι) h1
  rw [augmentationSq_tmul_of, map_zero] at h2
  exact zero_ne_one h2

end Published.ChordDiagram.CompletedCoproductSanity
