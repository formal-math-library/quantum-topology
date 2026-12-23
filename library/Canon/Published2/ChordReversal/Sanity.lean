/-
Tests for the orientation-reversal maps of chord diagrams on circles.
-/
import Canon.Lemmas.Links2.ChordReversal
import Canon.Published2.ChordReversal

/-!
# Tests for the orientation reversal of chord diagrams

* The reversed diagram and the values of the maps, read off from any Gauss code of a diagram.
* Examples on two and on four circles.
* The reversals are involutions, they compose, and they keep the number of chords.
* They are the orientation-reversal maps of Jacobi diagrams, and the sign-change operations of chord
  diagrams on lines become them when the lines are closed up.
-/

namespace Published2.ChordReversal.Sanity

open ChordDiagram

variable (R : Type*) [CommRing R] {k : ℕ}

/-- The reversed diagram is read off from any Gauss code of the diagram. -/
theorem diagram_of_code (s : Finset (Fin k)) {w : Fin k → List ℕ} (hw : IsCode w) :
    diagram s (OnCircles.mk w hw) =
      OnCircles.mk (fun c => if c ∈ s then (w c).reverse else w c) (isCode_reverse s hw) :=
  diagram_mk s hw

/-- Example. A circle on which three chords end, from three other circles. The reversed diagram is
another diagram. -/
theorem diagram_three :
    diagram {0} (OnCircles.mk ![[0, 1, 2], [0], [1], [2]] (by decide)) =
        OnCircles.mk ![[2, 1, 0], [0], [1], [2]] (by decide) ∧
      diagram {0} (OnCircles.mk ![[0, 1, 2], [0], [1], [2]] (by decide)) ≠
        OnCircles.mk ![[0, 1, 2], [0], [1], [2]] (by decide) := by
  rw [diagram_mk]
  decide

/-- Example. The diagram does not change when one of the three other circles is reversed. -/
theorem diagram_three_one :
    diagram {1} (OnCircles.mk ![[0, 1, 2], [0], [1], [2]] (by decide)) =
      OnCircles.mk ![[0, 1, 2], [0], [1], [2]] (by decide) := by
  rw [diagram_mk]
  decide

/-- The map on the space of chord diagrams has a sign `-1` for each end of a chord on the reversed
circles, that is, for each letter of their words. -/
theorem reversal_of_code (s : Finset (Fin k)) {w : Fin k → List ℕ} (hw : IsCode w) :
    reversal R s (Space.of R (OnCircles.mk w hw)) =
      (∏ c ∈ s, (-1) ^ (w c).length : R) • Space.of R (diagram s (OnCircles.mk w hw)) := by
  rw [reversal_of_mk, diagram_mk, Finset.prod_pow_eq_pow_sum]

/-- Example. A chord that joins two circles changes its sign when one of them is reversed. -/
theorem reversal_joining :
    reversal R {0} (Space.of R (OnCircles.mk ![[0], [0]] (by decide))) =
      -Space.of R (OnCircles.mk ![[0], [0]] (by decide)) := by
  have h : OnCircles.mk (reverseOn {0} ![[0], [0]]) (by decide) =
      OnCircles.mk ![[0], [0]] (by decide) := by decide
  rw [reversal_of_mk, h]
  simp

/-- Example. It keeps its sign when both circles are reversed. -/
theorem reversal_joining_both :
    reversal R {0, 1} (Space.of R (OnCircles.mk ![[0], [0]] (by decide))) =
      Space.of R (OnCircles.mk ![[0], [0]] (by decide)) := by
  have h : OnCircles.mk (reverseOn {0, 1} ![[0], [0]]) (by decide) =
      OnCircles.mk ![[0], [0]] (by decide) := by decide
  rw [reversal_of_mk, h]
  simp

/-- The map on the space of unframed chord diagrams is induced by the map on the space of chord
diagrams. -/
theorem reducedReversal_of_class (s : Finset (Fin k)) (x : Space R k) :
    reducedReversal R s (Space.toReduced R k x) = Space.toReduced R k (reversal R s x) :=
  reducedReversal_toReduced R s x

/-- Example. The joining chord on the space of unframed chord diagrams. -/
theorem reducedReversal_joining :
    reducedReversal R {0} (ReducedSpace.of R (OnCircles.mk ![[0], [0]] (by decide))) =
      -ReducedSpace.of R (OnCircles.mk ![[0], [0]] (by decide)) := by
  rw [← Space.toReduced_of, reducedReversal_toReduced, reversal_joining, map_neg]

/-- Example. The joining chord keeps its sign when both circles are reversed. -/
theorem reducedReversal_joining_both :
    reducedReversal R {0, 1} (ReducedSpace.of R (OnCircles.mk ![[0], [0]] (by decide))) =
      ReducedSpace.of R (OnCircles.mk ![[0], [0]] (by decide)) := by
  rw [← Space.toReduced_of, reducedReversal_toReduced, reversal_joining_both]

/-- Property. Reversing no circle changes nothing. -/
theorem reversal_empty (x : Space R k) : reversal R ∅ x = x := by
  refine LinearMap.congr_fun (Space.hom_ext (ψ := LinearMap.id) fun D => ?_) x
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [reversal_of_mk, Finset.sum_empty, pow_zero, one_smul, LinearMap.id_apply]
  rfl

/-- Property. Reversing twice gives the diagram back. -/
theorem reversal_involutive (s : Finset (Fin k)) : Function.Involutive (reversal R s) := fun x => by
  rw [reversal_reversal, symmDiff_self]
  exact reversal_empty R x

/-- Property. The reversal of a set of circles is the composite of the reversals of its circles. -/
theorem reversal_insert {s : Finset (Fin k)} {c : Fin k} (hc : c ∉ s) (x : Space R k) :
    reversal R (insert c s) x = reversal R {c} (reversal R s x) := by
  rw [reversal_reversal, (Finset.disjoint_singleton_left.2 hc).symmDiff_eq_sup, Finset.insert_eq,
    Finset.sup_eq_union]

/-- Property. The number of chords is kept. -/
theorem reversal_mem {n : ℕ} (s : Finset (Fin k)) {x : Space R k} (hx : x ∈ Space.degree R k n) :
    reversal R s x ∈ Space.degree R k n :=
  reversal_mem_degree R s hx

/-- Link. The reversal of a circle is the orientation-reversal map of Jacobi diagrams. -/
theorem ofChordSpace_reversal_eq (c : Fin k) (x : Space R k) :
    Jacobi.SupportSpace.ofChordSpace R k (reversal R {c} x) =
      Jacobi.SupportSpace.reversal R (fun _ => true) c (Jacobi.SupportSpace.ofChordSpace R k x) :=
  ofChordSpace_reversal R c x

/-- Link. When every line is closed up to a circle, the sign-change operation of a line becomes the
reversal of its circle. -/
theorem closures_signChange_eq (c : Fin k) (x : StrandChord.LinesAlgebra R k) :
    StrandChord.ChordAlgebra.closures R id (fun i => [i]) (StrandChord.signChange R k c x) =
      reversal R {c} (StrandChord.ChordAlgebra.closures R id (fun i => [i]) x) :=
  closures_signChange R c x

end Published2.ChordReversal.Sanity
