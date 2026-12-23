import Canon.TangleGeneral.Higher.Proofs.Pairs.SignedForced
import Canon.TangleGeneral.Higher.Proofs.Pairs.TopSigned
import Canon.TangleGeneral.Higher.Proofs.Pairs.TopSigns

/-!
# The old data at the top axis are forced

At the turn of a graph and at the reflected one the top marks of either sign read the negative
squares, as they stand or after mirroring.  As every component of the parameters with a sign has
one of these four parameters, the old data with either sign are forced, in every dimension.

## Main results

* `TangleGeneral.Higher.exists_forced_member_signedOldCells`: **the old data are forced.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open HigherCat (extSimplexTop)
open CobordismGeneral.Generation (cubeOld cubeRegion)
open TangleGeneral.Generation (chirality)
open TangleGeneral.Local (classesOver)
open TangleGeneral.Values (shape cubeUnitClasses axisFlip graphTurn)
open CartesianMonoidalCategory (fst)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Higher

variable {j m : ℕ}

/-- **The top marks of either sign read the squares** on a line along the axis of space, as they
stand or after mirroring. -/
theorem readsSquares_or_mirrored {b : Bool} {v : Mark (j + 1) (m + 1)} {σ : ℝ} (hσ : σ ≠ 0)
    {D : (Fin (m + 2) → ℝ) →L[ℝ] (Fin (j + 1 + (m + 1)) → ℝ)}
    (hD : lineVector D = Pi.single ⟨j, by omega⟩ σ) (hv : v.1 = topCovectors b D) :
    ReadsSquares m v ∨ ReadsSquares m v.mirrored :=
  (mul_ne_zero (show chirality b ≠ 0 by cases b <;> simp [chirality]) hσ).lt_or_gt.symm.imp
    (readsSquares_of_lineVector hD hv) (readsSquares_mirrored_of_lineVector hD hv)

/-- **The old data at the top axis with either sign are forced**, in every dimension from two. -/
theorem exists_forced_member_signedOldCells {C : Local.Diagram (j + 1 + (m + 2))}
    (hC : IsTangleTarget (j + 1) C) (G : InnerProduct (j + 1 + (m + 2)))
    (hle : cubeOld (j + 1 + m) ≤ cubeRegion (j + 1 + m))
    (a : (withSign (rowFrameSet (j + 1) (m + 1) (Fin.last (m + 1)) : SSet.{0})) _⦋0⦌) :
    ∃ (a' : (withSign (rowFrameSet (j + 1) (m + 1) (Fin.last (m + 1)) : SSet.{0})) _⦋0⦌)
      (w : (shape (cubeOld (j + 1 + m))).toDiagram ⟶
        (markedPart (j + 1) (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)).toDiagram),
      SSet.π₀.mk a' = SSet.π₀.mk a ∧
      mapSpace.ofHom w = (Local.member _ _ _).app (op ⦋0⦌)
        (a', mapSpace.ofHom (signedOldCells (k := j + 1) (n := m) G
          (𝟙 (rowFrameSet (j + 1) (m + 1) (Fin.last (m + 1)) : SSet.{0})) hle)) ∧
      classesOver (Canon.InjectiveReplacement.obj C) w
        (cubeUnitClasses (j := j + 1 + m)
          (Values.plane_replacement hC (Nat.le_add_right (j + 1) (m + 1))).1) = Set.univ := by
  let R : SSet.{0} := (rowFrameSet (j + 1) (m + 1) (Fin.last (m + 1)) : SSet.{0})
  let turns := fun x : R _⦋0⦌ ↦ (∀ s t, (smoothPoint x s).1.1 t = graphTurn j (m + 1) t) ∨
    ∀ s t, (smoothPoint x s).1.1 t = (axisFlip j).comp (graphTurn j (m + 1) t)
  have hS : ∀ z : (withSign R) _⦋0⦌, ∃ a', SSet.π₀.mk a' = SSet.π₀.mk z ∧
      (∀ s, let v := (show C(ExtSimplex 0, Mark (j + 1) (m + 1)) from
          (signedMarks (k := j + 1) (n := m) G (𝟙 R)).app _ a') s
        ReadsSquares m v ∨ ReadsSquares m v.mirrored) ∧
      turns a'.1 := fun z ↦ by
    obtain ⟨x, e, hx⟩ := forall_component_of_graphFrames (P := turns)
      (Or.inl fun _ _ ↦ rfl) (Or.inr fun _ _ ↦ rfl) z.1
    refine ⟨(signIncl R z.2).app _ x, mk_signIncl_eq z e, fun s ↦ ?_, hx⟩
    rcases hx with hx | hx
    · exact readsSquares_or_mirrored (pow_ne_zero _ (by norm_num)) lineVector_graphDir
        (congrArg (topCovectors z.2) ((pairFamily_member_of_graphTurn (𝟙 R) true hx).1 _))
    · exact readsSquares_or_mirrored (neg_ne_zero.2 (pow_ne_zero _ (by norm_num)))
        lineVector_axisFlip_graphDir
        (congrArg (topCovectors z.2) ((pairFamily_member_of_flippedTurn (𝟙 R) true hx).1 _))
  cases m with
  | zero =>
    exact exists_forced_member_of_eitherSign_dimensionTwo (c := 0) hC (fst _ _) hle
      (signedMarks (k := j + 1) (n := 0) G (𝟙 _))
      (signedOldCells (k := j + 1) (n := 0) G (𝟙 _) hle) rfl (Fin.val_last _) le_rfl hS a
  | succ n =>
    exact exists_forced_member_of_eitherSign (c := n + 1) hC (fst _ _) hle
      (signedMarks (k := j + 1) (n := n + 1) G (𝟙 _))
      (signedOldCells (k := j + 1) (n := n + 1) G (𝟙 _) hle) rfl (Fin.val_last _) le_rfl hS a

end TangleGeneral.Higher

end
