import Canon.Lemmas.Links3.Topology.NestedContinua
import Canon.Published3.Topology.DefiningSequence
import Canon.TopologicalFour.Skyscraper.BingWhitehead
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Decompositions given by defining sequences: tests

The classes outside the intersection are single points.  When the sets of the sequence are compact
subsets of a Hausdorff space, two points are equivalent if they stay in one component at all stages.
The intervals `[0, 1 + 1 / (n + 1)]` define the decomposition of the line into the interval `[0, 1]`
and points.  At the levels outside of `C` nothing is identified.
-/

namespace Published3

open Set

section Sequence

variable {X : Type*} [TopologicalSpace X] {M : ℕ → Set X} {x y : X}

/-- The points outside the intersection are elements of the decomposition. -/
theorem sequenceDecomposition_of_notMem (hx : x ∉ ⋂ n, M n) :
    sequenceDecomposition M x y ↔ x = y := by
  refine or_iff_left fun h => ?_
  rw [connectedComponentIn_eq_empty hx] at h
  exact h

/-- In the intersection the elements of the decomposition are the connected components. -/
theorem sequenceDecomposition_of_mem (hx : x ∈ ⋂ n, M n) :
    sequenceDecomposition M x y ↔ y ∈ connectedComponentIn (⋂ n, M n) x :=
  or_iff_right_of_imp fun h => h ▸ mem_connectedComponentIn hx

/-- For compact sets two points are identified if they are in one component at every stage. -/
theorem sequenceDecomposition_iff_forall [T2Space X] (hM : Antitone M) (hc : ∀ n, IsCompact (M n)) :
    sequenceDecomposition M x y ↔ x = y ∨ ∀ n, y ∈ connectedComponentIn (M n) x :=
  or_congr_right (mem_connectedComponentIn_iInter_iff hM hc)

/-- The classes are the elements of the decomposition of a mixed Bing–Whitehead sequence. -/
theorem sequenceDecomposition_eq_mixedElement :
    {y | sequenceDecomposition M x y} = TopologicalFour.mixedElement M x :=
  ext fun _ => or_congr_left eq_comm

end Sequence

/-- A sequence of intervals that shrinks to the unit interval: this interval becomes a point. -/
theorem sequenceDecomposition_Icc (x y : ℝ) :
    sequenceDecomposition (fun n => Icc 0 (1 + 1 / (n + 1) : ℝ)) x y ↔
      x = y ∨ x ∈ Icc 0 1 ∧ y ∈ Icc 0 1 := by
  have h : ⋂ n : ℕ, Icc (0 : ℝ) (1 + 1 / (n + 1)) = Icc 0 1 := by
    ext z
    rw [mem_iInter]
    refine ⟨fun h => ⟨(h 0).1, le_of_forall_pos_le_add fun ε hε => ?_⟩, fun h n =>
      ⟨h.1, h.2.trans (le_add_of_nonneg_right (by positivity))⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact (h n).2.trans (by linarith)
  refine or_congr_right ?_
  rw [h]
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · rw [isPreconnected_Icc.connectedComponentIn hx]
    exact (and_iff_right hx).symm
  · rw [connectedComponentIn_eq_empty hx]
    exact ⟨False.elim, fun h => hx h.1⟩

/-- Two disjoint intervals are not identified with each other. -/
theorem not_sequenceDecomposition_union :
    ¬ sequenceDecomposition (fun _ => Icc (0 : ℝ) 1 ∪ Icc 2 3) 0 2 := by
  rintro (h | h)
  · norm_num at h
  · rw [iInter_const] at h
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∪ Icc 2 3 := by norm_num
    have h1 := isPreconnected_connectedComponentIn.ordConnected.out (mem_connectedComponentIn h0) h
      (show (3 / 2 : ℝ) ∈ Icc 0 2 by norm_num)
    have h2 := connectedComponentIn_subset _ _ h1
    norm_num at h2

section Levels

variable {X L : Type*} (r : Setoid X) {C : Set L} {x y : X} {s t : L}

/-- At a level in `C` the decomposition is repeated. -/
theorem levelDecomposition_of_mem (ht : t ∈ C) :
    levelDecomposition r C (x, t) (y, t) ↔ r x y :=
  ⟨fun h => h.2.elim (fun h : x = y => h ▸ r.refl x) And.right, fun h => ⟨rfl, Or.inr ⟨ht, h⟩⟩⟩

/-- At the other levels nothing is identified. -/
theorem levelDecomposition_of_notMem (ht : t ∉ C) :
    levelDecomposition r C (x, t) (y, t) ↔ x = y :=
  ⟨fun h => h.2.elim id fun h => (ht h.1).elim, fun h => ⟨rfl, Or.inl h⟩⟩

/-- Points at different levels are not identified. -/
theorem not_levelDecomposition_of_ne (h : s ≠ t) : ¬ levelDecomposition r C (x, s) (y, t) :=
  fun h' => h h'.1

end Levels

end Published3
