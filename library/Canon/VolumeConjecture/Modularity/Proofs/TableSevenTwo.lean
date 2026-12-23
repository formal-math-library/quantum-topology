import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Knot.DoubleTwist
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.TargetClosures

/-!
# The words of `7_2` in the table are double twist knots

The words of the table for `7_2` and for its mirror image are joined by checked chains to words
with seven crossings, whose diagrams are those of the double twist knots `J(-2, 5)` and `J(2, -5)`.

## Main results

* `VolumeConjecture.Expansion.SignedWord.isDoubleTwist_of_isClosureKnot_sevenTwo`
-/

open scoped Manifold

namespace VolumeConjecture.Expansion.SignedWord

open Knot

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A word with the diagram of a double twist knot presents that double twist knot. -/
theorem IsCodeOf.isDoubleTwist {W : SignedWord} {k l : ℤ} (hK : W.IsCodeOf K)
    (hiso : W.diagram.toUnorientedDiagram.IsIso (doubleTwistDiagram k l).toUnoriented) :
    IsDoubleTwist k l K := by
  obtain ⟨-, L, hL, hLK⟩ := hK
  obtain ⟨o, ho⟩ := Diagram.PD.exists_isDiagramOf_iff_represents.2
    (Canon.UnorientedDiagram.Represents.of_linkDiagram hL hiso)
  rcases hLK with h | h
  · exact ⟨o, L, h.symm, ho⟩
  · obtain ⟨o₂, ho₂⟩ := Skein.KauffmanSphere.isDiagramOf_reorient ho fun _ => true
    exact ⟨o₂, L.reverse, by rw [Link.toSphere_reverse]; exact h.symm, ho₂⟩

set_option maxRecDepth 10000 in
/-- The word with seven crossings that is carried to that of `7_2` has the diagram of
`J(-2, 5)`. -/
theorem isIso_doubleTwist_neg_two_five :
    (⟨[1, 2, 5, 0, 7, 8, 11, 12, 3, 4, 13, 10, 9, 6],
      [false, false, false, false, false, false, false]⟩ : SignedWord).diagram.toUnorientedDiagram.IsIso
        (doubleTwistDiagram (-2) 5).toUnoriented :=
  ⟨by decide +kernel,
    (⟨![0, 5, 6, 1, 2, 3, 4], ![0, 3, 4, 5, 6, 1, 2], by decide, by decide⟩ : Fin 7 ≃ Fin 7),
    ![false, false, false, true, false, true, false], by decide +kernel⟩

set_option maxRecDepth 10000 in
/-- The word with seven crossings that is carried to that of the mirror image of `7_2` has the
diagram of `J(2, -5)`. -/
theorem isIso_doubleTwist_two_neg_five :
    (⟨[1, 2, 5, 0, 7, 8, 11, 12, 3, 4, 13, 10, 9, 6],
      [true, true, true, true, true, true, true]⟩ : SignedWord).diagram.toUnorientedDiagram.IsIso
        (doubleTwistDiagram 2 (-5)).toUnoriented :=
  ⟨by decide +kernel,
    (⟨![0, 6, 5, 1, 2, 3, 4], ![0, 3, 4, 5, 6, 2, 1], by decide, by decide⟩ : Fin 7 ≃ Fin 7),
    ![false, false, false, true, false, true, false], by decide +kernel⟩

/-- The chain from the seven crossings to the word of `7_2`. -/
theorem chainEnd?_sevenTwo :
    chainEnd? ⟨[1, 2, 5, 0, 7, 8, 11, 12, 3, 4, 13, 10, 9, 6],
        [false, false, false, false, false, false, false]⟩
      [.insertBigon 0 12 false true, .slide 0 8 2, .slide 8 0 1, .eraseLoop 0,
       .insertLoop 6 false true, .slide 4 8 3, .slide 5 3 8, .turn 1] =
      some tableTargetsSeven[0] := by
  decide +kernel

/-- The chain from the seven crossings to the word of the mirror image of `7_2`. -/
theorem chainEnd?_sevenTwo_mirror :
    chainEnd? ⟨[1, 2, 5, 0, 7, 8, 11, 12, 3, 4, 13, 10, 9, 6],
        [true, true, true, true, true, true, true]⟩
      [.insertBigon 2 10 false true, .slide 2 8 6, .slide 1 6 7, .eraseLoop 6,
       .insertLoop 15 true false, .slide 4 8 3, .slide 8 4 0, .turn 10] =
      some tableTargetsSeven[1] := by
  decide +kernel

/-- **The words of `7_2` in the table present `J(2, -5)` or its mirror image.** -/
theorem isDoubleTwist_of_isClosureKnot_sevenTwo {x : Σ m : ℕ, List (Fin (m - 1) × Bool)}
    (hx : x = tableBraidsSeven[0] ∨ x = tableBraidsSeven[1]) (hK : IsClosureKnot x K) :
    IsDoubleTwist 2 (-5) K ∨ IsDoubleTwist (-2) 5 K := by
  have key : ∀ {V W : SignedWord} {ms : List Move}, V.IsCodeOf K → W.IsPlanarWord →
      chainEnd? W ms = some V → W.IsCodeOf K :=
    fun hV hW h => hV.of_equivalent (equivalent_of_chainEnd? h hW).1.symm hW.1
  rcases hx with rfl | rfl
  · have hV : IsClosureTarget tableTargetsSeven[0] (tableBraidsSeven[0]).2 := by decide +kernel
    exact .inr ((key (hV.isCodeOf hK) (by decide +kernel) chainEnd?_sevenTwo).isDoubleTwist
      isIso_doubleTwist_neg_two_five)
  · have hV : IsClosureTarget tableTargetsSeven[1] (tableBraidsSeven[1]).2 := by decide +kernel
    exact .inl ((key (hV.isCodeOf hK) (by decide +kernel) chainEnd?_sevenTwo_mirror).isDoubleTwist
      isIso_doubleTwist_two_neg_five)

end VolumeConjecture.Expansion.SignedWord
