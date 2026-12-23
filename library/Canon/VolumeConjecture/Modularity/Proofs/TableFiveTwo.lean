import Canon.Knot.SmallTwistKnots
import Canon.VolumeConjecture.Modularity.Proofs.TableSevenTwo

/-!
# The words of `5_2` in the table present a knot `5_2`

The words of the table for `5_2` and for its mirror image are joined by checked chains to words
with five crossings, whose diagrams are those of the double twist knots `J(2, -3)` and `J(-2, 3)`.

## Main results

* `VolumeConjecture.Expansion.SignedWord.isFiveTwo_of_isClosureKnot`
-/

open scoped Manifold

namespace VolumeConjecture.Expansion.SignedWord

open Knot

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

set_option maxRecDepth 10000 in
/-- The word with five crossings that is carried to that of `5_2` has the diagram of `J(2, -3)`. -/
theorem isIso_doubleTwist_two_neg_three :
    (⟨[1, 2, 5, 0, 7, 8, 3, 4, 9, 6],
      [true, true, true, true, true]⟩ : SignedWord).diagram.toUnorientedDiagram.IsIso
        (doubleTwistDiagram 2 (-3)).toUnoriented :=
  ⟨by decide +kernel,
    (⟨![0, 4, 3, 1, 2], ![0, 3, 4, 2, 1], by decide, by decide⟩ : Fin 5 ≃ Fin 5),
    ![false, false, false, true, false], by decide +kernel⟩

set_option maxRecDepth 10000 in
/-- The word with five crossings that is carried to that of the mirror image of `5_2` has the
diagram of `J(-2, 3)`. -/
theorem isIso_doubleTwist_neg_two_three :
    (⟨[1, 2, 5, 0, 7, 8, 3, 4, 9, 6],
      [false, false, false, false, false]⟩ : SignedWord).diagram.toUnorientedDiagram.IsIso
        (doubleTwistDiagram (-2) 3).toUnoriented :=
  ⟨by decide +kernel,
    (⟨![0, 3, 4, 1, 2], ![0, 3, 4, 1, 2], by decide, by decide⟩ : Fin 5 ≃ Fin 5),
    ![false, false, false, true, false], by decide +kernel⟩

/-- **The words of `5_2` in the table present a knot `5_2`.** -/
theorem isFiveTwo_of_isClosureKnot {x : Σ m : ℕ, List (Fin (m - 1) × Bool)}
    (hx : x ∈ tableBraidsFive) (hK : IsClosureKnot x K) : IsFiveTwo K := by
  have key : ∀ {V W : SignedWord} {ms : List Move}, V.IsCodeOf K → W.IsPlanarWord →
      chainEnd? W ms = some V → W.IsCodeOf K :=
    fun hV hW h => hV.of_equivalent (equivalent_of_chainEnd? h hW).1.symm hW.1
  simp only [tableBraidsFive, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have hV : IsClosureTarget tableTargetsFive[0] (tableBraidsFive[0]).2 := by decide +kernel
    exact .inl ((key (hV.isCodeOf hK) (by decide +kernel)
      (ms := [.insertLoop 5 true false, .slide 3 5 4, .slide 0 4 5, .turn 9])
      (by decide +kernel)).isDoubleTwist isIso_doubleTwist_two_neg_three)
  · have hV : IsClosureTarget tableTargetsFive[1] (tableBraidsFive[1]).2 := by decide +kernel
    exact .inr ((key (hV.isCodeOf hK) (by decide +kernel)
      (ms := [.insertLoop 0 false true, .slide 0 5 3, .slide 5 0 4, .turn 4])
      (by decide +kernel)).isDoubleTwist isIso_doubleTwist_neg_two_three)

end VolumeConjecture.Expansion.SignedWord
