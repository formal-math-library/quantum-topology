import Canon.Lemmas.Links2.StrandPlacement
import Canon.Lemmas.StrandChord.TwistAssociator
import Canon.Published2.StrandPlacement

/-!
# Tests for chord diagrams placed on chosen strands

Values on diagrams of order two, in which the order of the chord ends and the order of the chosen
strands matter; the number of chord ends on each strand; placing twice, and taking the other strands
away again.  The operations in the axioms of an associator are cases: the permutations of the
strands, the operations that add a strand without chords, and the elements `R_ij`.
-/

namespace Published2.StrandPlacement.Tests

open StrandChord StrandChord.Diagram CompletedChordAlgebra

section Diagrams

variable {ι κ μ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

/-- A diagram of order two on two strands, placed on the first and the last of three strands. -/
theorem placeDiagram_order_two :
    placeDiagram (Fin.succAboveEmb 1) (chord (0 : Fin 2) 1 * chord 0 0) =
      chord 0 2 * chord 0 0 := by
  decide

/-- The same diagram, placed on the last and the first of three strands. -/
theorem placeDiagram_order_two_rev :
    placeDiagram (Fin.revPerm.toEmbedding.trans (Fin.succAboveEmb 1))
      (chord (0 : Fin 2) 1 * chord 0 0) = chord 2 0 * chord 2 2 := by
  decide

/-- The two placed diagrams differ: the order of the chosen strands matters. -/
theorem placeDiagram_order_two_ne :
    placeDiagram (Fin.succAboveEmb 1) (chord (0 : Fin 2) 1 * chord 0 0) ≠
      placeDiagram (Fin.revPerm.toEmbedding.trans (Fin.succAboveEmb 1)) (chord 0 1 * chord 0 0) := by
  decide

/-- A placed diagram has as many chords as the diagram. -/
theorem degree_placeDiagram (e : ι ↪ κ) (D : Diagram ι) :
    (placeDiagram e D).degree = D.degree := by
  rw [degree, chords_placeDiagram]
  exact Finset.card_image_of_injective _ (Sym2.map.injective (move_injective e))

/-- A placed diagram has on the strand `e i` as many chord ends as the diagram on the strand `i`,
and none on the strands that are not chosen. -/
theorem count_placeDiagram_eq (e : ι ↪ κ) (D : Diagram ι) :
    (∀ i, (placeDiagram e D).count (e i) = D.count i) ∧
      ∀ a ∉ Set.range e, (placeDiagram e D).count a = 0 :=
  ⟨count_placeDiagram e D, fun _ => count_placeDiagram_of_notMem_range e D⟩

/-- Placing a diagram twice is placing it along the composite. -/
theorem placeDiagram_placeDiagram (e : ι ↪ κ) (f : κ ↪ μ) (D : Diagram ι) :
    placeDiagram f (placeDiagram e D) = placeDiagram (e.trans f) D := by
  apply ext_chords
  rw [chords_placeDiagram, chords_placeDiagram, chords_placeDiagram, Finset.image_image]
  exact Finset.image_congr fun _ _ => Sym2.map_map ..

end Diagrams

section Algebra

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]

/-- The class of a diagram is sent to the class of the placed diagram. -/
theorem place_class (e : ι ↪ κ) (D : Diagram ι) :
    place R e (ChordAlgebra.of R ι D) = ChordAlgebra.of R κ (placeDiagram e D) :=
  place_of R e D

/-- A chord with both ends on the only strand, placed on the first of two strands. -/
theorem place_first_chord :
    place ℚ Fin.castSuccEmb (ChordAlgebra.of ℚ (Fin 1) (chord 0 0)) =
      ChordAlgebra.of ℚ (Fin 2) (chord 0 0) :=
  (place_of ℚ Fin.castSuccEmb _).trans (congrArg _ (placeDiagram_chord _ 0 0))

/-- Taking the strands that are not chosen away gives back the element. -/
theorem pull_place [Fintype ι] (e : ι ↪ κ) (x : ChordAlgebra R ι) :
    ChordAlgebra.pull R (fun i => some (e i)) (place R e x) = x := by
  have h : (fun i => (some (e i)).bind (Function.partialInv e)) = some :=
    funext fun i => Function.partialInv_left e.injective i
  rw [place, ChordAlgebra.pull_pull, h, ChordAlgebra.pull_some]
  rfl

/-- Placing is injective. -/
theorem place_injective [Fintype ι] (e : ι ↪ κ) : Function.Injective (place R e) :=
  Function.LeftInverse.injective (pull_place R e)

/-- Not all elements are placed elements: the chord that joins two strands does not come from the
first strand. -/
theorem chord_notMem_range_place :
    ChordAlgebra.of ℚ (Fin 2) (chord 0 1) ∉ Set.range (place ℚ (Fin.castSuccEmb (n := 1))) := by
  rintro ⟨x, hx⟩
  have h := pull_place ℚ Fin.castSuccEmb x
  rw [hx, ChordAlgebra.pull_of, show lifts _ (chord (0 : Fin 2) 1) = 0 by decide] at h
  rw [← h] at hx
  exact ChordAlgebra.of_ne_zero ℚ (Fin 2) _ (hx.symm.trans (map_zero _))

end Algebra

section Series

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]

/-- Every term of a formal sum is placed as an element of the algebra. -/
theorem component_placeSeries (e : ι ↪ κ) (d : ℕ) (x : CompletedChordAlgebra R ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R κ) d (placeSeries R e x) =
      place R e (GradedCompletion.component (ChordAlgebra.degreePart R ι) d x) :=
  component_pull R _ d x

/-- A chord with both ends on the only strand, placed on the first of two strands. -/
theorem placeSeries_first_chord :
    placeSeries ℚ Fin.castSuccEmb (ofDiagram ℚ (chord (0 : Fin 1) 0)) =
      ofDiagram ℚ (chord (0 : Fin 2) 0) := by
  rw [placeSeries, pull_ofDiagram,
    lifts_of_isPartialInv (Fin.castSuccEmb (n := 1)).injective.isPartialInv, placeDiagram_chord]
  exact Multiset.sum_singleton _

/-- The permutations of the strands are cases. -/
theorem placeSeries_perm (σ : Equiv.Perm κ) : placeSeries R σ.toEmbedding = permute R σ :=
  placeSeries_eq_pull R fun i a => by
    rw [Option.some_inj, Equiv.symm_apply_eq, eq_comm]
    rfl

/-- Adding a strand without chords at the place `i` is a case: `id ⊗ Φ` for the first place and
`Φ ⊗ id` for the last one. -/
theorem placeSeries_succAbove {n : ℕ} (i : Fin (n + 1)) :
    placeSeries R i.succAboveEmb = addStrand R i := by
  refine placeSeries_eq_pull R fun j a => ?_
  rcases Fin.eq_self_or_eq_succAbove i a with rfl | ⟨b, rfl⟩
  · rw [Fin.insertNth_apply_same]
    exact iff_of_false (by simp) (Fin.succAbove_ne _ _)
  · rw [Fin.insertNth_apply_succAbove, Option.some_inj, eq_comm]
    exact (Fin.succAbove_right_injective.eq_iff).symm

/-- The element `R_ij` is the element `R` on two strands placed on the strands `i` and `j`. -/
theorem placeSeries_rMatrix [Algebra ℚ R] {i j : κ} (h : Function.Injective ![i, j]) :
    placeSeries R ⟨![i, j], h⟩ (rMatrix R 0 1).val = (rMatrix R i j).val := by
  refine pull_rMatrix_of_lifts R ?_
  rw [lifts_of_isPartialInv (e := ⟨![i, j], h⟩) (Function.Injective.isPartialInv h),
    placeDiagram_chord]
  rfl

end Series

end Published2.StrandPlacement.Tests
