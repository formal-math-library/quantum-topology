/-
Tests for the element of an elementary tangle diagram with any orientation.
-/
import Canon.StrandChord.OrientedTangleValue
import Canon.StrandChord.ElementaryTangleValue.Sanity

/-!
# Tests for `Z(T)` of an elementary tangle diagram with any orientation

* The link with `StrandChord.ElementaryTangle.value`: the element is the one of its part 5, the
  product of the orientation-reversal maps of the reversed components on the element of the
  diagram of Figure 2.
* The diagrams of Figure 2, no component reversed: the crossings give `x⁺_{k,n}` and `x⁻_{k,n}`
  above the crossing, whose two strands exchange their numbers, the cup and the cap the elements
  `u_{k,n}` and `v_{k,n}` with two strands joined, one of them turned.
* The rule `Z(T) = S_C(Z(T'))` holds whenever the orientation of one component `C` changes, in
  either direction; in every degree `S_C` is the operation `S` of `StrandChord.signChange`, and
  used twice it gives the element back; one reversed component `C` gives `S_C` of the element of
  Figure 2; the elements are the only ones that follow the rule and have the values of
  Figure 2.
* The reversed components may be taken one after another in any order; two reversed strands of
  a positive crossing give `S_D(S_C(Z(X⁺_{k,n})))`.
* Values: every element begins with `1`; the positive crossing of two strands has the term
  `-Ω / 2` of degree one when one strand is reversed and `Ω / 2` when both are, so reversing one
  strand changes the element; the two crossings differ; the cup of the last two of three
  points, with its arc or its strand reversed, has explicit terms of degree two.
* The third Reidemeister move: three neighbouring strands that cross each other have the same
  product of elements for both orders of the crossings.
-/

namespace StrandChord

namespace OrientedTangleValueSanity

open _root_.StrandChord.Diagram LinesAlgebra CompletedChordAlgebra ElementaryTangle
open ElementaryTangleValueSanity

variable {m : ℕ}

/-! ### The link with the product formula -/

/-- The orientation-reversal maps of the strands of a set, applied one after another in the
order of the strands, give the product of these maps. -/
theorem foldl_sort_reverseStrand {n : ℕ} (rev : Finset (Fin n))
    (x : CompletedChordAlgebra ℂ (Fin n)) :
    rev.sort.foldl (fun z c => reverseStrand n c z) x = reverseStrands rev x := by
  have h := foldl_reverseStrand rev.sort ∅ x
  rw [reverseStrands_empty, flipped_of_nodup _ (Finset.sort_nodup _ _) ∅
    (fun _ _ => Finset.notMem_empty _), Finset.empty_union, Finset.sort_toFinset] at h
  exact h

/-- The element got from the rule is the one of part 5 of `StrandChord.ElementaryTangle.value`,
the product of the orientation-reversal maps of the reversed components on the element of the
diagram of Figure 2. -/
theorem orientedValue_eq_value (T : ElementaryTangle m) : orientedValue T = value T := by
  cases T with
  | pos k rev =>
    exact (foldl_sort_reverseStrand rev _).trans ((value_eq_reverseStrands k).1 rev).symm
  | neg k rev =>
    exact (foldl_sort_reverseStrand rev _).trans ((value_eq_reverseStrands k).2.1 rev).symm
  | cup k rev =>
    exact (foldl_sort_reverseStrand rev _).trans ((value_eq_reverseStrands k).2.2.1 rev).symm
  | cap k rev =>
    exact (foldl_sort_reverseStrand rev _).trans ((value_eq_reverseStrands k).2.2.2 rev).symm

/-! ### The diagrams of Figure 2 -/

/-- For the orientation of Figure 2 the elements are those of the parts 1 to 4: for the crossings
`x⁺_{k,n}` and `x⁻_{k,n}` above the crossing, whose strands `k` and `k + 1` are the components
`k + 1` and `k`; for the cup `u_{k,n}` with its strand `k + 1`, turned upside down, followed by
its strand `k`; for the cap `v_{k,n}` with its strand `k + 1` followed by its strand `k`, turned
upside down. -/
theorem orientedValue_figure (k : Fin m) :
    orientedValue (pos k ∅) = permute ℂ (Equiv.swap k.castSucc k.succ) (xPlus k) ∧
      orientedValue (neg k ∅) = permute ℂ (Equiv.swap k.castSucc k.succ) (xMinus k) ∧
      orientedValue (cup k ∅) =
        glue ℂ (arcPiece k) (fun s => decide (s = k.succ)) (uElement k) ∧
      orientedValue (cap k ∅) =
        glue ℂ (arcPiece k) (fun s => decide (s = k.castSucc)) (vElement k) := by
  rw [orientedValue_eq_value, orientedValue_eq_value, orientedValue_eq_value,
    orientedValue_eq_value]
  exact ⟨(value_pos k).1, (value_pos k).2, value_cup k, value_cap k⟩

/-! ### The rule -/

/-- The rule `Z(T) = S_C(Z(T'))`: when `T` is obtained from `T'` by changing the orientation of
the one component `C`, whichever it was, the element changes by the orientation-reversal map of
`C`. -/
theorem orientedValue_symmDiff_singleton (k : Fin m) :
    (∀ (rev : Finset (Fin (m + 1))) (c : Fin (m + 1)),
        orientedValue (pos k (symmDiff rev {c})) =
          reverseStrand (m + 1) c (orientedValue (pos k rev))) ∧
      (∀ (rev : Finset (Fin (m + 1))) (c : Fin (m + 1)),
        orientedValue (neg k (symmDiff rev {c})) =
          reverseStrand (m + 1) c (orientedValue (neg k rev))) ∧
      (∀ (rev : Finset (Fin m)) (c : Fin m),
        orientedValue (cup k (symmDiff rev {c})) =
          reverseStrand m c (orientedValue (cup k rev))) ∧
      (∀ (rev : Finset (Fin m)) (c : Fin m),
        orientedValue (cap k (symmDiff rev {c})) =
          reverseStrand m c (orientedValue (cap k rev))) := by
  obtain ⟨h1, h2, h3, h4⟩ := value_symmDiff_singleton k
  refine ⟨fun rev c => ?_, fun rev c => ?_, fun rev c => ?_, fun rev c => ?_⟩
  · rw [orientedValue_eq_value, orientedValue_eq_value]
    exact h1 rev c
  · rw [orientedValue_eq_value, orientedValue_eq_value]
    exact h2 rev c
  · rw [orientedValue_eq_value, orientedValue_eq_value]
    exact h3 rev c
  · rw [orientedValue_eq_value, orientedValue_eq_value]
    exact h4 rev c

/-- The rule in every degree, for the operation `S` of `StrandChord.signChange`: changing the
orientation of one component `C` applies `S_C` to every term of the element, so a diagram gets
its end points on `C` in the opposite order and the sign `-1` to the number of these end
points. -/
theorem component_orientedValue_symmDiff_singleton (k : Fin m) (d : ℕ) :
    (∀ (rev : Finset (Fin (m + 1))) (c : Fin (m + 1)),
        GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) d
            (orientedValue (pos k (symmDiff rev {c}))) =
          signChange ℂ (m + 1) c
            (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) d
              (orientedValue (pos k rev)))) ∧
      (∀ (rev : Finset (Fin (m + 1))) (c : Fin (m + 1)),
        GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) d
            (orientedValue (neg k (symmDiff rev {c}))) =
          signChange ℂ (m + 1) c
            (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) d
              (orientedValue (neg k rev)))) ∧
      (∀ (rev : Finset (Fin m)) (c : Fin m),
        GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) d
            (orientedValue (cup k (symmDiff rev {c}))) =
          signChange ℂ m c
            (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) d
              (orientedValue (cup k rev)))) ∧
      (∀ (rev : Finset (Fin m)) (c : Fin m),
        GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) d
            (orientedValue (cap k (symmDiff rev {c}))) =
          signChange ℂ m c
            (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) d
              (orientedValue (cap k rev)))) := by
  obtain ⟨h1, h2, h3, h4⟩ := orientedValue_symmDiff_singleton k
  exact ⟨fun rev c => (congrArg _ (h1 rev c)).trans (component_reverseStrand _ _ d _),
    fun rev c => (congrArg _ (h2 rev c)).trans (component_reverseStrand _ _ d _),
    fun rev c => (congrArg _ (h3 rev c)).trans (component_reverseStrand _ _ d _),
    fun rev c => (congrArg _ (h4 rev c)).trans (component_reverseStrand _ _ d _)⟩

/-- Changing the orientation of a component twice gives the element back: `S_C(S_C(Z(T)))` is
`Z(T)`. -/
theorem reverseStrand_reverseStrand_orientedValue (T : ElementaryTangle m)
    (c : Fin T.components) :
    reverseStrand T.components c (reverseStrand T.components c (orientedValue T)) =
      orientedValue T :=
  reverseStrand_reverseStrand _ c _

/-- One reversed component `C`: the element is `S_C` of the element of the diagram of
Figure 2. -/
theorem orientedValue_singleton (k : Fin m) :
    (∀ c : Fin (m + 1), orientedValue (pos k {c}) =
        reverseStrand (m + 1) c (orientedValue (pos k ∅))) ∧
      (∀ c : Fin (m + 1), orientedValue (neg k {c}) =
        reverseStrand (m + 1) c (orientedValue (neg k ∅))) ∧
      (∀ c : Fin m, orientedValue (cup k {c}) = reverseStrand m c (orientedValue (cup k ∅))) ∧
      (∀ c : Fin m, orientedValue (cap k {c}) = reverseStrand m c (orientedValue (cap k ∅))) := by
  obtain ⟨h1, h2, h3, h4⟩ := orientedValue_symmDiff_singleton k
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩
  · rw [← h1 ∅ c, ← Finset.bot_eq_empty, bot_symmDiff]
  · rw [← h2 ∅ c, ← Finset.bot_eq_empty, bot_symmDiff]
  · rw [← h3 ∅ c, ← Finset.bot_eq_empty, bot_symmDiff]
  · rw [← h4 ∅ c, ← Finset.bot_eq_empty, bot_symmDiff]

/-- The elements are determined by the rule: an assignment of elements to the elementary tangle
diagrams that has the values of `StrandChord.ElementaryTangle.value` on the diagrams of
Figure 2 and changes by `S_C` whenever one more component `C` is reversed is `Z`. -/
theorem eq_orientedValue_of_rule
    (Z : (T : ElementaryTangle m) → CompletedChordAlgebra ℂ (Fin T.components))
    (h0 : ∀ k : Fin m, Z (pos k ∅) = value (pos k ∅) ∧ Z (neg k ∅) = value (neg k ∅) ∧
      Z (cup k ∅) = value (cup k ∅) ∧ Z (cap k ∅) = value (cap k ∅))
    (h1 : ∀ k : Fin m,
      (∀ (rev : Finset (Fin (m + 1))) (c : Fin (m + 1)), c ∉ rev →
        Z (pos k (insert c rev)) = reverseStrand (m + 1) c (Z (pos k rev))) ∧
      (∀ (rev : Finset (Fin (m + 1))) (c : Fin (m + 1)), c ∉ rev →
        Z (neg k (insert c rev)) = reverseStrand (m + 1) c (Z (neg k rev))) ∧
      (∀ (rev : Finset (Fin m)) (c : Fin m), c ∉ rev →
        Z (cup k (insert c rev)) = reverseStrand m c (Z (cup k rev))) ∧
      (∀ (rev : Finset (Fin m)) (c : Fin m), c ∉ rev →
        Z (cap k (insert c rev)) = reverseStrand m c (Z (cap k rev))))
    (T : ElementaryTangle m) : Z T = orientedValue T :=
  (eq_value_of_rule Z h0 h1 T).trans (orientedValue_eq_value T).symm

/-! ### One component after another, in any order -/

/-- `Z(T) = S_{C_r}(⋯ S_{C_1}(Z(T₀)) ⋯)` for the reversed components `C_1, …, C_r` of `T` in any
order, each of them once, `T₀` being the diagram of Figure 2. -/
theorem orientedValue_eq_foldl (k : Fin m) :
    (∀ (rev : Finset (Fin (m + 1))) (l : List (Fin (m + 1))), l.Nodup →
        (∀ c, c ∈ l ↔ c ∈ rev) →
        orientedValue (pos k rev) =
          l.foldl (fun z c => reverseStrand (m + 1) c z) (orientedValue (pos k ∅))) ∧
      (∀ (rev : Finset (Fin (m + 1))) (l : List (Fin (m + 1))), l.Nodup →
        (∀ c, c ∈ l ↔ c ∈ rev) →
        orientedValue (neg k rev) =
          l.foldl (fun z c => reverseStrand (m + 1) c z) (orientedValue (neg k ∅))) ∧
      (∀ (rev : Finset (Fin m)) (l : List (Fin m)), l.Nodup → (∀ c, c ∈ l ↔ c ∈ rev) →
        orientedValue (cup k rev) =
          l.foldl (fun z c => reverseStrand m c z) (orientedValue (cup k ∅))) ∧
      (∀ (rev : Finset (Fin m)) (l : List (Fin m)), l.Nodup → (∀ c, c ∈ l ↔ c ∈ rev) →
        orientedValue (cap k rev) =
          l.foldl (fun z c => reverseStrand m c z) (orientedValue (cap k ∅))) := by
  obtain ⟨h1, h2, h3, h4⟩ := foldl_reverseStrand_figure k
  refine ⟨fun rev l hl h => ?_, fun rev l hl h => ?_, fun rev l hl h => ?_,
    fun rev l hl h => ?_⟩
  · rw [orientedValue_eq_value, orientedValue_eq_value]
    exact (h1 rev l hl h).symm
  · rw [orientedValue_eq_value, orientedValue_eq_value]
    exact (h2 rev l hl h).symm
  · rw [orientedValue_eq_value, orientedValue_eq_value]
    exact (h3 rev l hl h).symm
  · rw [orientedValue_eq_value, orientedValue_eq_value]
    exact (h4 rev l hl h).symm

/-- Two reversed strands of a positive crossing: `Z(T) = S_D(S_C(Z(X⁺_{k,n})))`. -/
theorem orientedValue_pos_pair (k : Fin m) {c d : Fin (m + 1)} (h : c ≠ d) :
    orientedValue (pos k {c, d}) =
      reverseStrand (m + 1) d (reverseStrand (m + 1) c (orientedValue (pos k ∅))) :=
  (orientedValue_eq_foldl k).1 {c, d} [c, d] (by simp [h]) (fun a => by simp)

/-! ### Values -/

/-- Every element begins with `1`, the diagram without chords, whatever the orientation. -/
theorem component_zero_orientedValue (T : ElementaryTangle m) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin T.components)) 0
      (orientedValue T) = 1 := by
  rw [orientedValue_eq_value]
  exact component_zero_value T

/-- The positive crossing of two strands with one strand reversed, either of the two, has the
term `-Ω / 2` of degree one, and with both strands reversed the term `Ω / 2`, that of Figure 2:
each reversed strand carries one end point of the chord. -/
theorem component_one_orientedValue_pos_reversed :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 2)) 1
          (orientedValue (pos (0 : Fin 1) {0})) = -((2⁻¹ : ℂ) • omega ℂ (0 : Fin 2) 1) ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 2)) 1
          (orientedValue (pos (0 : Fin 1) {1})) = -((2⁻¹ : ℂ) • omega ℂ (0 : Fin 2) 1) ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 2)) 1
          (orientedValue (pos (0 : Fin 1) {0, 1})) = (2⁻¹ : ℂ) • omega ℂ (0 : Fin 2) 1 := by
  rw [orientedValue_eq_value, orientedValue_eq_value, orientedValue_eq_value]
  exact component_one_value_pos_reversed

/-- Reversing one strand of the positive crossing of two strands changes the element. -/
theorem orientedValue_pos_reversed_ne :
    @Ne (CompletedChordAlgebra ℂ (Fin 2)) (orientedValue (pos (0 : Fin 1) {0}))
      (orientedValue (pos (0 : Fin 1) ∅)) := by
  rw [orientedValue_eq_value, orientedValue_eq_value]
  exact value_pos_reversed_ne

/-- The two crossings of a pair of strands have different elements. -/
theorem orientedValue_pos_ne_orientedValue_neg (k : Fin m) :
    @Ne (CompletedChordAlgebra ℂ (Fin (m + 1))) (orientedValue (pos k ∅))
      (orientedValue (neg k ∅)) := by
  rw [orientedValue_eq_value, orientedValue_eq_value]
  exact value_pos_ne_value_neg k

/-- On three points, the cup of the last two points with its arc reversed has the term
`(E₂ - E₁') / 24` of degree two, where `E₁'` is `E₁` with the arc reversed; with the strand
reversed instead, the term is `-(E₁ - E₂) / 24`. -/
theorem component_two_orientedValue_cup_reversed :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 2)) 2
          (orientedValue (cup (1 : Fin 2) {1})) =
        (24⁻¹ : ℂ) • (ChordAlgebra.of ℂ (Fin 2) arcAcross - ChordAlgebra.of ℂ (Fin 2) arcLast) ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 2)) 2
          (orientedValue (cup (1 : Fin 2) {0})) =
        -((24⁻¹ : ℂ) • (ChordAlgebra.of ℂ (Fin 2) arcFirst -
          ChordAlgebra.of ℂ (Fin 2) arcAcross)) := by
  rw [orientedValue_eq_value, orientedValue_eq_value]
  exact component_two_value_cup_reversed

end OrientedTangleValueSanity

end StrandChord

namespace ComplementaryLemmas

namespace OrientedTangleValueSanity

open StrandChord StrandChord.CompletedChordAlgebra StrandChord.ElementaryTangle

/-- The element of the positive crossing of the strands `k` and `k + 1` among `m + 1` strands, all
pointing down. -/
noncomputable def downCrossing {m : ℕ} (k : Fin m) : CompletedChordAlgebra ℂ (Fin (m + 1)) :=
  orientedValue (pos k ∅)

/-- **The third Reidemeister move**, for strands that point down.  The product of the elements of
three crossings, from the top down, is an element of the algebra of chord diagrams on their
components, numbered by their lower ends: the two components that enter a crossing exchange the
numbers that they have above it.  For three neighbouring strands that cross each other it does not
depend on the order of the crossings. -/
theorem orientedValue_third_move {m : ℕ} (k k' : Fin m) (h : (k : ℕ) + 1 = k') :
    permute ℂ (Equiv.swap k.castSucc k.succ)
        (permute ℂ (Equiv.swap k'.castSucc k'.succ) (downCrossing k) * downCrossing k') *
          downCrossing k =
      permute ℂ (Equiv.swap k'.castSucc k'.succ)
        (permute ℂ (Equiv.swap k.castSucc k.succ) (downCrossing k') * downCrossing k) *
          downCrossing k' := by
  have e := ElementaryTangleValueSanity.braidValue_third_move k k' h
  have hd : ∀ k : Fin m, ElementaryTangleValueSanity.crossingValue (k, true) = downCrossing k :=
    fun k => (StrandChord.OrientedTangleValueSanity.orientedValue_eq_value (pos k ∅)).symm
  simp only [ElementaryTangleValueSanity.braidValue, List.foldl_cons, List.foldl_nil, map_one,
    one_mul, hd] at e
  exact e

end OrientedTangleValueSanity

end ComplementaryLemmas
