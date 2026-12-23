/-
Tests for long knot diagrams.
-/
import Canon.Lemmas.Links3.VirtualTangle.Wire
import Canon.Published3.LongKnot.Diagram

/-!
# Tests for long knot diagrams

* Examples: the long trefoil knot and the long virtual trefoil knot.  The strand of the first meets
  its three crossings twice, alternately below and above the other strand.
* A strand that is clasped with a circle is no long knot diagram, nor is a strand beside a circle.
* A diagram with two ends is a long knot diagram exactly when one reaches an end from everywhere by
  going straight on at the crossings and no circle misses the crossings.  This does not depend on
  the record of the diagram.
* The straight line is the only long knot diagram without crossings.
-/

namespace Published3.LongKnotDiagram.Sanity

open BarNatan VirtualTangleDiagram

/-! ### Examples -/

/-- The long trefoil knot. -/
def trefoil : LongKnotDiagram where
  numCrossings := 3
  arcs := TangleDiagram.tableArcs 2 3 ![2, 9, 0, 8, 11, 10, 13, 12, 3, 1, 5, 4, 7, 6] (by decide)
    (by decide)
  oddOver := fun _ => true
  skeleton_loops := by decide +kernel

/-- The long virtual trefoil knot, with two crossings. -/
def virtualTrefoil : LongKnotDiagram where
  numCrossings := 2
  arcs := TangleDiagram.tableArcs 2 2 ![2, 9, 0, 8, 6, 7, 4, 5, 3, 1] (by decide) (by decide)
  oddOver := fun _ => true
  skeleton_loops := by decide +kernel

/-- A strand that is clasped with a circle: a diagram of the Hopf link, cut open at one component.
-/
def clasp : VirtualTangleDiagram 2 where
  numCrossings := 2
  arcs := TangleDiagram.tableArcs 2 2 ![3, 8, 9, 0, 7, 6, 5, 4, 1, 2] (by decide) (by decide)
  oddOver := fun _ => true

/-- A strand beside a circle. -/
def besideCircle : VirtualTangleDiagram 2 where
  numCrossings := 0
  arcs := { pair := Sum.map ![1, 0] id, loops := 1 }
  oddOver := Fin.elim0

/-- The number of the crossing that the strand reaches after `n` others, and whether the strand is
over there.  It is `none` when the strand has reached the end. -/
def passage (D : VirtualTangleDiagram 2) (n : ℕ) : Option (ℕ × Bool) :=
  (D.straightOn^[n + 1] (Sum.inl 0)).elim (fun _ => none)
    fun x => some (x.1, D.oddOver x.1 == decide (x.2 = 1 ∨ x.2 = 3))

/-- The strand of the long trefoil knot meets each of the three crossings twice, alternately below
and above the other strand, and then reaches the end. -/
theorem passage_trefoil : (fun n : Fin 7 => passage trefoil.toVirtualTangleDiagram n) =
    ![some (0, false), some (2, true), some (1, false), some (0, true), some (2, false),
      some (1, true), none] := by
  decide +kernel

/-- The strand of the long virtual trefoil knot passes below at both crossings and then above. -/
theorem passage_virtualTrefoil :
    (fun n : Fin 5 => passage virtualTrefoil.toVirtualTangleDiagram n) =
      ![some (0, false), some (1, false), some (0, true), some (1, true), none] := by
  decide +kernel

/-- The long trefoil knot can be drawn without virtual crossings, the long virtual trefoil knot
cannot. -/
theorem isDrawable_trefoil : trefoil.arcs.IsDrawable ∧ ¬ virtualTrefoil.arcs.IsDrawable := by
  constructor <;> decide +kernel

/-- A strand that is clasped with a circle, or that runs beside a circle, is no long knot diagram.
-/
theorem ne_clasp (K : LongKnotDiagram) :
    K.toVirtualTangleDiagram ≠ clasp ∧ K.toVirtualTangleDiagram ≠ besideCircle := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> exact absurd (h ▸ K.skeleton_loops) (by decide +kernel)

/-! ### Which diagrams are long knot diagrams -/

/-- A virtual tangle diagram with two ends is a long knot diagram exactly when no circle misses the
crossings and one reaches an end from everywhere by going straight on at the crossings. -/
theorem exists_eq_iff (D : VirtualTangleDiagram 2) :
    (∃ K : LongKnotDiagram, K.toVirtualTangleDiagram = D) ↔
      D.arcs.loops = 0 ∧ ∀ x, ∃ n q, D.straightOn^[n] x = Sum.inl q := by
  rw [← skeleton_loops_eq_zero_iff]
  exact ⟨fun ⟨K, h⟩ => h ▸ K.skeleton_loops, fun h => ⟨⟨D, h⟩, rfl⟩⟩

/-- Other records of a long knot diagram are long knot diagrams. -/
theorem exists_of_isIso (K : LongKnotDiagram) (D : VirtualTangleDiagram 2)
    (h : K.IsIso D) : ∃ L : LongKnotDiagram, L.toVirtualTangleDiagram = D := by
  obtain ⟨hl, e, r, hp, -⟩ := h
  obtain ⟨h0, h1⟩ := (exists_eq_iff _).1 ⟨K, rfl⟩
  have hs (x : ArcEnd (Fin K.numCrossings) (fun _ => 4) 2) :
      D.straightOn (TangleDiagram.relabel e r x) = TangleDiagram.relabel e r (K.straightOn x) := by
    refine Eq.trans (congrArg D.arcs.pair ?_) (hp _)
    rcases x with q | ⟨c, p⟩
    · rfl
    · exact congrArg (fun p' => (Sum.inr ⟨e c, p'⟩ : ArcEnd (Fin D.numCrossings) (fun _ => 4) 2))
        (add_right_comm p (r c) 2)
  refine (exists_eq_iff D).2 ⟨hl ▸ h0, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := (TangleDiagram.relabelEquiv (k := 2) e r).surjective y
  obtain ⟨n, q, hn⟩ := h1 x
  refine ⟨n, q, ?_⟩
  have := Function.Semiconj.iterate_right (f := TangleDiagram.relabel e r)
    (fun x => (hs x).symm) n x
  exact this.symm.trans (congrArg (TangleDiagram.relabel e r) hn)

/-- The straight line is the only long knot diagram without crossings. -/
theorem isIso_trivial_iff (K : LongKnotDiagram) :
    K.IsIso trivial.toVirtualTangleDiagram ↔ K.numCrossings = 0 := by
  constructor
  · rintro ⟨-, e, -⟩
    exact Fin.equiv_iff_eq.1 ⟨e⟩
  · intro h0
    obtain ⟨hl, -⟩ := (exists_eq_iff _).1 ⟨K, rfl⟩
    obtain ⟨⟨n, A, o⟩, hK⟩ := K
    obtain rfl : n = 0 := h0
    refine ⟨hl, Equiv.refl _, fun _ => 0, ?_, fun c => c.elim0⟩
    rintro (q | ⟨c, -⟩)
    · have h := A.pair_ne (Sum.inl q)
      change _ = TangleDiagram.relabel _ _ (A.pair (Sum.inl q))
      generalize A.pair (Sum.inl q) = x at h ⊢
      rcases x with p | ⟨c, -⟩
      · have h' : p ≠ q := fun h' => h (congrArg Sum.inl h')
        change (Sum.inl (![1, 0] q) : ArcEnd (Fin 0) (fun _ => 4) 2) = Sum.inl p
        fin_cases p <;> fin_cases q <;> first | rfl | exact absurd rfl h'
      · exact c.elim0
    · exact c.elim0

end Published3.LongKnotDiagram.Sanity
