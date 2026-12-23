import Canon.Diagram.Presents.Sanity
import Canon.Knot.Standard
import Canon.Lemmas.Braid.PlatMoves.Descent
import Canon.Lemmas.Checks.CodeMoves.Reidemeister
import Canon.Lemmas.Khovanov.Odd.TrefoilWitness
import Canon.Lemmas.KhovanovRozansky.UnknotDiagram
import Canon.Lemmas.Knot.TrefoilChiral
import Canon.Published3.Braid.PlatClosureOf

/-!
# Tests of the plat closure of a braid

The plat closure does not depend on the word of the braid, and it is one link up to the directions
and the numbering of its components.  The trivial braid closes to as many circles as there are
pairs of strands, and the third power of the middle generator on four strands to the right-handed
trefoil.
-/

namespace Published3.Braid.IsPlatClosure.Tests

open _root_.Braid Diagram Checks.CodeMoves
open scoped Manifold

variable {n k : ℕ} {β : BraidGroup (2 * n)}
  {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}

/-- Every word of the braid may be used to form the plat closure. -/
theorem isPlatClosure_mk_iff (w : List (Fin (2 * n - 1) × Bool)) :
    IsPlatClosure (BraidGroup.mk (2 * n) (FreeGroup.mk w)) L ↔
      ∃ o, (platClosure n w).IsDiagramOf o L := by
  refine ⟨fun ⟨w', h, hL⟩ => ?_, fun h => ⟨w, rfl, h⟩⟩
  exact (exists_isDiagramOf_iff_of_reidemeisterEquivalent
    (platClosure_reidemeisterEquivalent_of_mk_eq h)).1 hL

/-- Every braid on an even number of strands has a plat closure. -/
theorem exists_isPlatClosure (β : BraidGroup (2 * n)) :
    ∃ (k : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k),
      IsPlatClosure β L := by
  obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective (artinRelators (2 * n)) β
  obtain ⟨w, rfl⟩ := Quot.exists_rep x
  obtain ⟨o⟩ := (platClosure n w).nonempty_orientation
  obtain ⟨k, L, h⟩ := (platClosure n w).exists_isDiagramOf o
  exact ⟨k, L, w, rfl, o, h⟩

/-- The plat closure is unique up to isotopy and up to the directions and the numbering of the
components, all of which are allowed. -/
theorem isPlatClosure_iff (h : IsPlatClosure β L) :
    IsPlatClosure β L' ↔ L.UnorientedEquivalent L' := by
  obtain ⟨w, rfl, o, h⟩ := h
  refine (isPlatClosure_mk_iff w).trans
    ⟨fun ⟨_, h'⟩ => (reidemeisterEquivalent_iff_unorientedEquivalent h h').1 (.refl _), fun h' => ?_⟩
  exact Skein.KauffmanSphere.isDiagramOf_of_unorientedEquivalent h h'

/-- The trivial braid on `2n` strands closes to links with `n` components only. -/
theorem eq_of_isPlatClosure_one (h : IsPlatClosure (1 : BraidGroup (2 * n)) L) : k = n := by
  obtain ⟨o, h⟩ := (isPlatClosure_mk_iff []).1 h
  rw [← KhovanovRozansky.loops_eq_of_isDiagramOf_of_numCrossings_eq_zero h rfl]
  simp [platClosure]

/-- The trivial braid on two strands closes to the unknot. -/
theorem isPlatClosure_one_unknot : IsPlatClosure (1 : BraidGroup (2 * 1)) Knot.unknot := by
  refine (isPlatClosure_mk_iff []).2 ?_
  have h : (Example.unlink 1).Iso (platClosure 1 []) := by decide
  obtain ⟨o⟩ := (Example.unlink 1).nonempty_orientation
  exact (exists_isDiagramOf_iff_of_iso h).1 ⟨o, PD.PresentsSanity.isDiagramOf_unknot o⟩

/-- The third power of the middle generator on four strands closes to the right-handed trefoil,
and not to the left-handed one. -/
theorem isPlatClosure_trefoil :
    IsPlatClosure (BraidGroup.σ 1 ^ 3 : BraidGroup (2 * 2)) Knot.rightTrefoil ∧
      ¬IsPlatClosure (BraidGroup.σ 1 ^ 3 : BraidGroup (2 * 2)) Knot.leftTrefoil := by
  have h0 : BraidGroup.σ 1 ^ 3 =
      BraidGroup.mk (2 * 2) (FreeGroup.mk [(1, true), (1, true), (1, true)]) := rfl
  have h : IsPlatClosure (BraidGroup.σ 1 ^ 3 : BraidGroup (2 * 2)) Knot.rightTrefoil := by
    rw [h0, isPlatClosure_mk_iff]
    have h1 : (Example.trefoilCode false).Iso (platClosure 2 [(1, true), (1, true), (1, true)]) :=
      ⟨by decide, Equiv.refl (Fin 3), fun _ => 3, by decide, by decide⟩
    exact (exists_isDiagramOf_iff_of_iso h1).1 ⟨_, KhovanovOdd.isDiagramOf_trefoilCode_false⟩
  refine ⟨h, fun h' => ?_⟩
  obtain h' | h' := Knot.Link.unorientedEquivalent_iff.1 ((isPlatClosure_iff h).1 h')
  · exact Knot.not_isotopic_leftTrefoil_rightTrefoil h'.symm
  · exact Knot.not_isotopic_leftTrefoil_reverse_rightTrefoil h'.symm

end Published3.Braid.IsPlatClosure.Tests
