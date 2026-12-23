/-
Tests for the split union of link diagrams.
-/
import Canon.Published3.Diagram.SplitUnion
import Canon.Diagram.Resolve
import Canon.Diagram.Witnesses.Standard
import Canon.LinkPoly.KauffmanBracket
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Tangle.ResolveSemantics

namespace Published3

namespace SplitUnionSanity

open Diagram Diagram.Example

/-! ### Examples -/

/-- The left-handed trefoil beside a Hopf link: five crossings, three components, two pieces. -/
theorem trefoil_hopf :
    (splitUnion trefoilLeft hopf).numCrossings = 5 ∧
      (splitUnion trefoilLeft hopf).numComponentsB = 3 ∧
      (splitUnion trefoilLeft hopf).numPieces = 2 := by decide

/-- Two round circles beside each other are the crossingless diagram of the unlink with two
components. -/
theorem unknot_unknot : (splitUnion unknot unknot).Iso (unlink 2) := by decide

/-- The split union of a diagram with the round circle is the diagram with a circle added. -/
theorem unknot_right (D : PD) : (splitUnion D unknot).Iso D.addLoop := by
  refine ⟨rfl, Equiv.refl _, fun _ => 0, fun (c : D.Crossing) i => ?_,
    fun (c : D.Crossing) i => ?_⟩
  · have h : D.edge (c, i) = (splitUnion D unknot).edge (c, i) :=
      (FurtherTheory.Sawollek.edge_inlDart (D₁ := D) (D₂ := unknot) (c, i)).symm
    rw [← h, add_zero, add_zero]
    rfl
  · have h : D.isOver (c, i) = (splitUnion D unknot).isOver (c, i) :=
      (FurtherTheory.Sawollek.isOver_inlDart (D₁ := D) (D₂ := unknot) (c, i)).symm
    rw [← h, add_zero]
    rfl

/-- The standard diagram of the Hopf link is connected: it is not the split union of two diagrams
with crossings. -/
theorem not_iso_hopf (D₁ D₂ : PD) (h₁ : 0 < D₁.numCrossings) (h₂ : 0 < D₂.numCrossings) :
    ¬ (splitUnion D₁ D₂).Iso hopf := by
  rintro ⟨-, e, r, he, -⟩
  have hn : D₁.numCrossings + D₂.numCrossings = 2 := Fin.equiv_iff_eq.1 ⟨e⟩
  have hc : ∀ (c : Fin 2) (i : ZMod 4), (hopfEdge (c, i)).1 ≠ c := by decide
  have h := he (PD.sumDart D₁ D₂ (.inl (⟨0, h₁⟩, 0))).1 0
  have hx : ((splitUnion D₁ D₂).edge (PD.sumDart D₁ D₂ (.inl (⟨0, h₁⟩, 0)))).1 =
      (PD.sumDart D₁ D₂ (.inl (⟨0, h₁⟩, 0))).1 := by
    have hd : (D₁.edge (⟨0, h₁⟩, 0)).1 = ⟨0, h₁⟩ :=
      Fin.ext (by have := (D₁.edge (⟨0, h₁⟩, 0)).1.2; simp only; omega)
    exact (congrArg Prod.fst (FurtherTheory.Sawollek.edge_inlDart (D₂ := D₂) (⟨0, h₁⟩, 0))).trans
      (congrArg (Fin.castAdd D₂.numCrossings) hd)
  exact hc _ _ ((congrArg Prod.fst h).trans (congrArg e hx))

/-! ### Circles, components and the Kauffman bracket -/

variable {D₁ D₂ : PD}

/-- The cycles of a permutation of the darts that keeps both diagrams are those of its two
parts. -/
theorem numCycles_parts (σ : Equiv.Perm (splitUnion D₁ D₂).Dart) (σ₁ : Equiv.Perm D₁.Dart)
    (σ₂ : Equiv.Perm D₂.Dart)
    (h₁ : ∀ d, σ (PD.sumDart D₁ D₂ (.inl d)) = PD.sumDart D₁ D₂ (.inl (σ₁ d)))
    (h₂ : ∀ d, σ (PD.sumDart D₁ D₂ (.inr d)) = PD.sumDart D₁ D₂ (.inr (σ₂ d))) :
    numCycles σ = numCycles σ₁ + numCycles σ₂ := by
  rw [← numCycles_sumCongr]
  refine (numCycles_eq_of_conj (PD.sumDart D₁ D₂) (Equiv.Perm.sumCongr σ₁ σ₂) σ ?_).symm
  rintro (d | d)
  · exact h₁ d
  · exact h₂ d

theorem edge_inl (d : D₁.Dart) :
    (splitUnion D₁ D₂).edge (PD.sumDart D₁ D₂ (.inl d)) = PD.sumDart D₁ D₂ (.inl (D₁.edge d)) :=
  FurtherTheory.Sawollek.edge_inlDart d

theorem edge_inr (d : D₂.Dart) :
    (splitUnion D₁ D₂).edge (PD.sumDart D₁ D₂ (.inr d)) = PD.sumDart D₁ D₂ (.inr (D₂.edge d)) :=
  FurtherTheory.Sawollek.edge_inrDart d

theorem smooth_inl (s₁ : D₁.State) (s₂ : D₂.State) (d : D₁.Dart) :
    (splitUnion D₁ D₂).smooth (Fin.addCases s₁ s₂) (PD.sumDart D₁ D₂ (.inl d)) =
      PD.sumDart D₁ D₂ (.inl (D₁.smooth s₁ d)) := by
  have h : (splitUnion D₁ D₂).isOver (PD.sumDart D₁ D₂ (.inl d)) = D₁.isOver d :=
    FurtherTheory.Sawollek.isOver_inlDart d
  have h' : (Fin.addCases s₁ s₂ : (splitUnion D₁ D₂).State) (PD.sumDart D₁ D₂ (.inl d)).1 =
      s₁ d.1 := Fin.addCases_left _
  unfold PD.smooth
  rw [h, h']
  split_ifs <;> rfl

theorem smooth_inr (s₁ : D₁.State) (s₂ : D₂.State) (d : D₂.Dart) :
    (splitUnion D₁ D₂).smooth (Fin.addCases s₁ s₂) (PD.sumDart D₁ D₂ (.inr d)) =
      PD.sumDart D₁ D₂ (.inr (D₂.smooth s₂ d)) := by
  have h : (splitUnion D₁ D₂).isOver (PD.sumDart D₁ D₂ (.inr d)) = D₂.isOver d :=
    FurtherTheory.Sawollek.isOver_inrDart d
  have h' : (Fin.addCases s₁ s₂ : (splitUnion D₁ D₂).State) (PD.sumDart D₁ D₂ (.inr d)).1 =
      s₂ d.1 := Fin.addCases_right _
  unfold PD.smooth
  rw [h, h']
  split_ifs <;> rfl

/-- The circles of a state of a split union are those of its two parts. -/
theorem numCircles_splitUnion (s₁ : D₁.State) (s₂ : D₂.State) :
    (splitUnion D₁ D₂).numCircles (Fin.addCases s₁ s₂) = D₁.numCircles s₁ + D₂.numCircles s₂ := by
  have h := numCycles_parts ((splitUnion D₁ D₂).smoothPerm (Fin.addCases s₁ s₂) *
      (splitUnion D₁ D₂).edgePerm) (D₁.smoothPerm s₁ * D₁.edgePerm) (D₂.smoothPerm s₂ * D₂.edgePerm)
    (fun d => (congrArg _ (edge_inl d)).trans (smooth_inl s₁ s₂ (D₁.edge d)))
    (fun d => (congrArg _ (edge_inr d)).trans (smooth_inr s₁ s₂ (D₂.edge d)))
  have h₁ := numCycles_mul_eq (α := D₁.edgePerm) (τ := D₁.smoothPerm s₁) D₁.edge_edge D₁.edge_ne
    (D₁.smooth_involutive s₁) (D₁.smooth_ne s₁)
  have h₂ := numCycles_mul_eq (α := D₂.edgePerm) (τ := D₂.smoothPerm s₂) D₂.edge_edge D₂.edge_ne
    (D₂.smooth_involutive s₂) (D₂.smooth_ne s₂)
  have hl : (splitUnion D₁ D₂).loops = D₁.loops + D₂.loops := rfl
  unfold PD.numCircles
  rw [h, hl]
  omega

/-- The components of a split union are those of its two parts. -/
theorem numComponents_splitUnion :
    (splitUnion D₁ D₂).numComponentsB = D₁.numComponentsB + D₂.numComponentsB := by
  have h := numCycles_parts ((splitUnion D₁ D₂).oppPerm * (splitUnion D₁ D₂).edgePerm)
    (D₁.oppPerm * D₁.edgePerm) (D₂.oppPerm * D₂.edgePerm)
    (fun d => congrArg (splitUnion D₁ D₂).opp (edge_inl d))
    (fun d => congrArg (splitUnion D₁ D₂).opp (edge_inr d))
  have h₁ := numCycles_mul_eq (α := D₁.edgePerm) (τ := D₁.oppPerm) D₁.edge_edge D₁.edge_ne
    D₁.opp_opp D₁.opp_ne
  have h₂ := numCycles_mul_eq (α := D₂.edgePerm) (τ := D₂.oppPerm) D₂.edge_edge D₂.edge_ne
    D₂.opp_opp D₂.opp_ne
  have hl : (splitUnion D₁ D₂).loops = D₁.loops + D₂.loops := rfl
  unfold PD.numComponentsB
  rw [h, hl]
  omega

/-- The Kauffman state sum is multiplicative under split union. -/
theorem bracketAt_splitUnion {R : Type*} [CommRing R] (A : Rˣ) :
    LinkPoly.bracketAt A (splitUnion D₁ D₂) = LinkPoly.bracketAt A D₁ * LinkPoly.bracketAt A D₂ := by
  have hcard (s₁ : D₁.State) (s₂ : D₂.State) (b : Bool) :
      (Finset.univ.filter fun c => (Fin.addCases s₁ s₂ : (splitUnion D₁ D₂).State) c = b).card =
        (Finset.univ.filter fun c => s₁ c = b).card +
          (Finset.univ.filter fun c => s₂ c = b).card := by
    simp only [Finset.card_filter]
    refine (Fin.sum_univ_add _).trans ?_
    simp only [Fin.addCases_left, Fin.addCases_right]
  unfold LinkPoly.bracketAt
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine (Fintype.sum_equiv (Fin.appendEquiv D₁.numCrossings D₂.numCrossings) _ _ ?_).symm
  rintro ⟨s₁, s₂⟩
  change _ = (A : R) ^ (Finset.univ.filter fun c =>
      (Fin.addCases s₁ s₂ : (splitUnion D₁ D₂).State) c = false).card *
    ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c =>
      (Fin.addCases s₁ s₂ : (splitUnion D₁ D₂).State) c = true).card *
    (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ (splitUnion D₁ D₂).numCircles (Fin.addCases s₁ s₂)
  rw [hcard, hcard, numCircles_splitUnion]
  ring

/-- The Kauffman bracket is multiplicative under split union. -/
theorem kauffmanBracket_splitUnion :
    LinkPoly.kauffmanBracket (splitUnion D₁ D₂) =
      LinkPoly.kauffmanBracket D₁ * LinkPoly.kauffmanBracket D₂ :=
  bracketAt_splitUnion _

/-! ### Orientations -/

/-- Two circles without crossings keep their directions. -/
theorem loopDir_unlink :
    (List.finRange 2).map (orientedSplitUnion ⟨unlink 1, unlinkOrientation 1 fun _ => true⟩
      ⟨unlink 1, unlinkOrientation 1 fun _ => false⟩).2.loopDir = [true, false] := by decide

/-- The positive and the negative Hopf link beside each other: each crossing has the sign of its
own diagram. -/
theorem sign_hopf_hopf :
    (List.finRange 4).map ((splitUnion hopf hopf).sign
      (orientedSplitUnion ⟨hopf, hopfOrientation⟩ ⟨hopf, hopfOrientationNeg⟩).2) =
        [1, 1, -1, -1] := by decide

/-- The left-handed trefoil beside itself, once with each orientation: the first strands leave
their crossings at the darts `2` and `3`, the others at the darts `0` and `1`. -/
theorem out_trefoil_trefoil :
    (List.finRange 6).map (fun c : Fin 6 => (orientedSplitUnion
      ⟨trefoilLeft, trefoilLeftOrientation⟩ ⟨trefoilLeft, trefoilLeftOrientationRev⟩).2.out
        (c, 1)) = [false, false, false, true, true, true] := by decide

/-- The writhe of a split union is the sum of the writhes of its two parts. -/
theorem writhe_orientedSplitUnion (X Y : Σ D : PD, D.Orientation) :
    (orientedSplitUnion X Y).1.writhe (orientedSplitUnion X Y).2 =
      X.1.writhe X.2 + Y.1.writhe Y.2 := by
  have hi (i : ZMod 4) (c : X.1.Crossing) : (orientedSplitUnion X Y).2.out
      (Fin.castAdd Y.1.numCrossings c, i) = X.2.out (c, i) :=
    congrArg (Sum.elim X.2.out Y.2.out) (PD.sumDart_symm_castAdd X.1 Y.1 c i)
  have hj (i : ZMod 4) (c : Y.1.Crossing) : (orientedSplitUnion X Y).2.out
      (Fin.natAdd X.1.numCrossings c, i) = Y.2.out (c, i) :=
    congrArg (Sum.elim X.2.out Y.2.out) (PD.sumDart_symm_natAdd X.1 Y.1 c i)
  refine (Fin.sum_univ_add _).trans (congrArg₂ _ (Finset.sum_congr rfl fun c _ => ?_)
    (Finset.sum_congr rfl fun c _ => ?_))
  · have h : (splitUnion X.1 Y.1).oddOver (Fin.castAdd Y.1.numCrossings c) = X.1.oddOver c :=
      FurtherTheory.Sawollek.isOver_inlDart (c, 1)
    unfold PD.sign
    rw [hi, hi, ← h]
    rfl
  · have h : (splitUnion X.1 Y.1).oddOver (Fin.natAdd X.1.numCrossings c) = Y.1.oddOver c :=
      FurtherTheory.Sawollek.isOver_inrDart (c, 1)
    unfold PD.sign
    rw [hj, hj, ← h]
    rfl

end SplitUnionSanity

end Published3
