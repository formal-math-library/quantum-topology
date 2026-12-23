/-
Tests for the reversal of all the strands of chord diagrams.
-/
import Canon.Published5.StrandReversal
import Canon.StrandChord.SignChange
import Canon.Lemmas.Published5.StrandReversal
import Canon.Lemmas.StrandChord.BraidWeight
import Canon.Lemmas.StrandChord.ClosureTurn
import Canon.Lemmas.StrandChord.ReverseStrands

/-!
# Tests for the reversal of all the strands of chord diagrams

* One strand, closed to a circle: the reversal is Bar-Natan's involution, which reads the chord
  diagram on the circle in the opposite direction (`closure_reverseStrands`).
* Finitely many strands: the reversal is the product, over all the strands, of the operations `S_i`,
  each of which reverses one strand (`reverseStrands_eq_prod`). On formal sums of chord diagrams it
  is the product of the maps `S_C` of all the strands, term by term (`component_reverseStrands`).
* Examples: on one strand, two crossing chords below a third chord go to two crossing chords above
  it; a single chord is fixed, whether it joins two strands or a strand to itself; on three strands,
  two chords that meet the middle strand are exchanged, and this is another element of the algebra.
* The reversal fixes the unit, keeps the number of the chords, is its own inverse and exchanges the
  factors of a product. It is not multiplicative.
-/

namespace Published5

namespace StrandReversalSanity

open StrandChord Diagram

/-! ### Comparison with the sources -/

/-- One strand, closed to a circle: the end points of the chords of the reversed diagram are met
along the circle in the opposite order. -/
theorem closure_reverseStrands (R : Type*) [CommRing R] (D : Diagram (Fin 1)) :
    ChordAlgebra.closure R [0] (reverseStrands R (Fin 1) (ChordAlgebra.of R (Fin 1) D)) =
      ChordDiagram.Space.ofWords R fun _ : Fin 1 => (D.closureWord [0]).reverse := by
  have ho : ∀ s : Fin 1, s ∈ [(0 : Fin 1)] := fun s => by simp [Subsingleton.elim s 0]
  have hglue : reverseStrands.diagram D = D.glue (fun s => (s, 0)) fun _ => true := by
    rw [glue_self_eq_ofRaw]
    simp only [if_true]
    rfl
  have hword : D.closureWord [0] = ChordDiagram.firstPlaces (D.strandLetters 0) := by
    rw [closureWord_eq_firstPlaces ho (List.nodup_singleton 0), List.flatMap_singleton]
  rw [reverseStrands_of, hglue, ChordAlgebra.closure_of_eq_ofWords R ho,
    closureWord_glue_turn ho (List.nodup_singleton 0), hword]
  simp only [if_true, List.flatMap_singleton]
  rw [ChordDiagram.firstPlaces.eq_def (D.strandLetters 0), ← List.map_reverse]
  exact ChordDiagram.Space.ofWords_firstPlaces R _ _ fun s hs t _ h =>
    (List.idxOf_inj (List.mem_reverse.mp hs)).1 h

/-- On finitely many strands, the reversal of all of them is the product of the operations `S_i`,
which reverse one strand and multiply by `-1` to the number of the end points on it. -/
theorem reverseStrands_eq_prod (R : Type*) [CommRing R] (p : ℕ) :
    (reverseStrands R (Fin p)).toLinearMap = ((List.finRange p).map fun i =>
      (signChange R p i : Module.End R (LinesAlgebra R p))).prod := by
  have inj : Function.Injective fun s : Fin p => (s, 0) := fun _ _ e => (Prod.mk.inj e).1
  have key : ∀ l : List (Fin p), l.Nodup →
      (l.map fun i => (signChange R p i : Module.End R (LinesAlgebra R p))).prod =
        ChordAlgebra.glue R (fun s => (s, 0)) fun s => decide (s ∈ l) := by
    intro l hl
    induction l with
    | nil =>
      refine LinearMap.ext fun x => ?_
      simp only [List.map_nil, List.prod_nil, List.not_mem_nil, decide_false]
      exact (ChordAlgebra.glue_self R (fun _ => 0) x).symm
    | cons i l ih =>
      obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
      rw [List.map_cons, List.prod_cons, ih hl]
      refine LinearMap.ext fun x => ?_
      rw [Module.End.mul_apply, signChange, ChordAlgebra.liftLinear_turnLine]
      refine ChordAlgebra.glue_glue R inj inj _ _ inj (fun _ => rfl)
        (fun _ _ _ h => absurd h (lt_irrefl _)) (fun s => ?_) x
      by_cases hs : s = i
      · subst hs
        simp [hi]
      · simp [hs]
  rw [key _ (List.nodup_finRange p)]
  refine LinearMap.ext fun x => ?_
  rw [LinearEquiv.coe_coe, reverseStrands_eq_glue]
  simp only [List.mem_finRange, decide_true]

/-- The product of the maps `S_C` of all the strands on a formal sum of chord diagrams, which
Le, Murakami and Ohtsuki use for tangles, reverses all the strands of every term. -/
theorem component_reverseStrands {n : ℕ} (d : ℕ) (x : CompletedChordAlgebra ℂ (Fin n)) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin n)) d
        (ElementaryTangle.reverseStrands Finset.univ x) =
      reverseStrands ℂ (Fin n)
        (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin n)) d x) := by
  rw [ElementaryTangle.component_reverseStrands, reverseStrands_eq_glue]
  simp only [Finset.mem_univ, decide_true]

/-! ### Examples -/

/-- A diagram of three chords on one strand: two crossing chords below a third chord. -/
def crossedBelow : Diagram (Fin 1) :=
  ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3)), s((0, 4), (0, 5))}

/-- A diagram of three chords on one strand: two crossing chords above a third chord. -/
def crossedAbove : Diagram (Fin 1) :=
  ofRaw {s((0, 0), (0, 1)), s((0, 2), (0, 4)), s((0, 3), (0, 5))}

/-- On one strand, two crossing chords below a third chord go to two crossing chords above it. -/
theorem reverseStrands_crossedBelow :
    reverseStrands ℚ (Fin 1) (ChordAlgebra.of ℚ (Fin 1) crossedBelow) =
      ChordAlgebra.of ℚ (Fin 1) crossedAbove := by
  rw [reverseStrands_of, show reverseStrands.diagram crossedBelow = crossedAbove by decide]

/-- A single chord is fixed: the chord that joins the strands `0` and `1`, and the chord with both
end points on the strand `0`. -/
theorem reverseStrands_chord :
    reverseStrands ℚ (Fin 2) (ChordAlgebra.of ℚ (Fin 2) (chord 0 1)) =
        ChordAlgebra.of ℚ (Fin 2) (chord 0 1) ∧
      reverseStrands ℚ (Fin 2) (ChordAlgebra.of ℚ (Fin 2) (chord 0 0)) =
        ChordAlgebra.of ℚ (Fin 2) (chord 0 0) := by
  rw [reverseStrands_of, reverseStrands_of,
    show reverseStrands.diagram (chord (0 : Fin 2) 1) = chord 0 1 by decide,
    show reverseStrands.diagram (chord (0 : Fin 2) 0) = chord 0 0 by decide]
  exact ⟨rfl, rfl⟩

/-- On three strands, the chord joining the strands `0` and `1` on top of the chord joining the
strands `1` and `2`: the two chords are exchanged. -/
theorem reverseStrands_chord_mul_chord :
    reverseStrands ℚ (Fin 3) (ChordAlgebra.of ℚ (Fin 3) (chord 0 1 * chord 1 2)) =
      ChordAlgebra.of ℚ (Fin 3) (chord 1 2 * chord 0 1) := by
  rw [reverseStrands_of,
    show reverseStrands.diagram (chord 0 1 * chord 1 2 : Diagram (Fin 3)) =
      chord 1 2 * chord 0 1 by decide]

/-- The two diagrams of the last example are different elements of the algebra: a weight system
takes the values `1` and `0` on them. -/
theorem chord_mul_chord_ne :
    ChordAlgebra.of ℚ (Fin 3) (chord 1 2 * chord 0 1) ≠
      ChordAlgebra.of ℚ (Fin 3) (chord 0 1 * chord 1 2) := by
  intro h
  have h' := congrArg (ChordAlgebra.braidFunctional ℚ) h
  rw [ChordAlgebra.braidFunctional_of, ChordAlgebra.braidFunctional_of,
    show braidWeight (chord (1 : Fin 3) 2 * chord 0 1) = 0 by decide,
    show braidWeight (chord (0 : Fin 3) 1 * chord 1 2) = 1 by decide] at h'
  norm_num at h'

/-- The reversal is not the identity. -/
theorem reverseStrands_ne_refl : reverseStrands ℚ (Fin 3) ≠ LinearEquiv.refl ℚ _ := by
  intro h
  have h' := reverseStrands_chord_mul_chord
  rw [h] at h'
  exact chord_mul_chord_ne h'.symm

/-! ### Properties -/

section Properties

variable (R : Type*) [CommRing R] (X : Type*) [DecidableEq X]

/-- The reversal fixes the unit, the class of the diagram without chords. -/
theorem reverseStrands_one : reverseStrands R X 1 = 1 := by
  rw [reverseStrands_eq_glue]
  exact ChordAlgebra.glue_one (fun _ _ e => (Prod.mk.inj e).1) _

/-- The reversal keeps the number of the chords. -/
theorem reverseStrands_mem_degreePart (n : ℕ) {x : ChordAlgebra R X}
    (hx : x ∈ ChordAlgebra.degreePart R X n) :
    reverseStrands R X x ∈ ChordAlgebra.degreePart R X n := by
  rw [reverseStrands_eq_glue]
  exact ChordAlgebra.glue_mem_degreePart R _ _ n x hx

/-- The reversal is an involution. -/
theorem reverseStrands_reverseStrands (x : ChordAlgebra R X) :
    reverseStrands R X (reverseStrands R X x) = x :=
  (reverseStrands R X).symm_apply_apply x

/-- The reversal exchanges the factors of a product. -/
theorem reverseStrands_mul_rev (x y : ChordAlgebra R X) :
    reverseStrands R X (x * y) = reverseStrands R X y * reverseStrands R X x :=
  reverseStrands_mul R x y

end Properties

/-- The reversal is not multiplicative: on three strands, the two chords of the example above are
fixed, and their product is not. -/
theorem reverseStrands_mul_ne :
    reverseStrands ℚ (Fin 3) (ChordAlgebra.of ℚ (Fin 3) (chord 0 1) *
        ChordAlgebra.of ℚ (Fin 3) (chord 1 2)) ≠
      reverseStrands ℚ (Fin 3) (ChordAlgebra.of ℚ (Fin 3) (chord 0 1)) *
        reverseStrands ℚ (Fin 3) (ChordAlgebra.of ℚ (Fin 3) (chord 1 2)) := by
  rw [← map_mul, reverseStrands_chord_mul_chord, reverseStrands_of, reverseStrands_of,
    show reverseStrands.diagram (chord (0 : Fin 3) 1) = chord 0 1 by decide,
    show reverseStrands.diagram (chord (1 : Fin 3) 2) = chord 1 2 by decide, ← map_mul]
  exact chord_mul_chord_ne

end StrandReversalSanity

end Published5
