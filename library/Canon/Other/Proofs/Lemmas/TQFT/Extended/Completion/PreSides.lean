import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.PastingOccurrence
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Completion.PreOrders

/-!
# The sides of the cusp flips are occurrences of a saddle

In the bicategory presented by the relations of precoherent data each side of a cusp flip, in
either order of the ends, is a saddle between pastings of coherence cells and cusps.

## Main results

* `Bord2.Oriented.Pre.isPastingOf_cusps`.
* `Bord2.Oriented.Pre.occ_flipCuspSaddle`, `occ_flipSaddleCusp`, `occ_flipCuspSaddleRev`,
  `occ_flipSaddleCuspRev`, `occ_saddleTurn`.
-/

namespace Canon.Bord2.Oriented.Pre

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free

set_option maxHeartbeats 1600000 in
-- The pasted comparisons of zigzags are unfolded.
/-- The eight cusps of both orders are pastings. -/
theorem isPastingOf_cusps :
    (IsPastingOf cusps data.elbowCells.cuspFst.hom ∧
      IsPastingOf cusps data.elbowCells.cuspFst.inv) ∧
    (IsPastingOf cusps data.elbowCells.cuspFst'.hom ∧
      IsPastingOf cusps data.elbowCells.cuspFst'.inv) ∧
    (IsPastingOf cusps data.turnedCells.cuspFst.hom ∧
      IsPastingOf cusps data.turnedCells.cuspFst.inv) ∧
    (IsPastingOf cusps data.turnedCells.cuspFst'.hom ∧
      IsPastingOf cusps data.turnedCells.cuspFst'.inv) :=
  let e := Free.ofHom (P := restrict cusps) (a := .tensor plusWord minusWord) Elbow.ev
  let c := Free.ofHom (P := restrict cusps) (b := .tensor plusWord minusWord) Elbow.coev
  let p₀ : (restrict cusps).Free := ⟨plusWord⟩
  let m₀ : (restrict cusps).Free := ⟨minusWord⟩
  let i := zigzagSndCongr (a := m₀) (b := p₀) (Iso.refl (braiding m₀ p₀ ≫ e)) (coevBraidTwice c)
    ≪≫ zigzagFlip e (c ≫ braiding p₀ m₀)
  let j := (zigzagFlip (a := m₀) (b := p₀) (braiding m₀ p₀ ≫ e) c).symm ≪≫
    zigzagSndCongr (evBraidTwice e).symm (Iso.refl _)
  have hi := isPastingOf_includeCell (P := prePresentation) (p := cusps) (a := posPt) (b := posPt)
    i.hom
  have hi' := isPastingOf_includeCell (P := prePresentation) (p := cusps) (a := posPt) (b := posPt)
    i.inv
  have hj := isPastingOf_includeCell (P := prePresentation) (p := cusps) (a := negPt) (b := negPt)
    j.hom
  have hj' := isPastingOf_includeCell (P := prePresentation) (p := cusps) (a := negPt) (b := negPt)
    j.inv
  ⟨⟨.of .plusDeath, .of .plusBirth⟩,
    ⟨hi.comp (.comp (.of .plusDeath) (.id _)), (IsPastingOf.id _).comp
        (.comp (.of .plusBirth) hi')⟩,
    ⟨hj.comp (.comp (.of .minusDeath) (.id _)),
      (IsPastingOf.id _).comp (.comp (.of .minusBirth) hj')⟩,
    ⟨.of .minusDeath, .of .minusBirth⟩⟩

variable {a₀ b₀ : PreFree} {u v : a₀ ⟶ b₀} {η : u ⟶ v}

section

variable {a b : PreFree} {f g h : a ⟶ b}

/-- An occurrence after a pasting is one. -/
theorem occ_pasting_comp {θ : f ⟶ g} {x : g ⟶ h} (hθ : IsPastingOf cusps θ)
    (hx : IsOccurrence cusps η x) : IsOccurrence cusps η (θ ≫ x) := by
  obtain ⟨i, rfl, hi⟩ := exists_iso_eq hθ
  exact hx.pasting_comp hi

/-- An occurrence before a pasting is one. -/
theorem occ_comp_pasting {x : f ⟶ g} {θ : g ⟶ h} (hθ : IsPastingOf cusps θ)
    (hx : IsOccurrence cusps η x) : IsOccurrence cusps η (x ≫ θ) := by
  obtain ⟨i, rfl, hi⟩ := exists_iso_eq hθ
  exact hx.comp_pasting hi

end

variable {a b : PreFree} {e : tensorObj a b ⟶ unit} {c : unit ⟶ tensorObj a b}
  {e' : tensorObj b a ⟶ unit} {c' : unit ⟶ tensorObj b a} {d : ElbowCells a b e c e' c'}

set_option maxHeartbeats 1600000 in
-- The sides are long pastings.
/-- The first side of a flip is an occurrence of what its saddle is an occurrence of. -/
theorem occ_flipCuspSaddle (hp : IsPastingOf cusps d.cuspFst'.inv)
    (hs : IsOccurrence cusps η d.saddle.hom) : IsOccurrence cusps η d.flipCuspSaddle := by
  simp only [ElbowCells.flipCuspSaddle, bicategoricalComp, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    tensorIso_hom, tensorIso_inv, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  repeat' first
    | exact hs
    | (refine occ_pasting_comp ?_ ?_;
        on_goal 1 => ((repeat' first | with_reducible exact hp | constructor); done))
    | (refine occ_comp_pasting ?_ ?_;
        on_goal 1 => ((repeat' first | with_reducible exact hp | constructor); done))
    | with_reducible apply IsOccurrence.whiskerLeft
    | with_reducible apply IsOccurrence.whiskerRight
    | with_reducible apply IsOccurrence.tensor_id
    | with_reducible apply IsOccurrence.id_tensor

set_option maxHeartbeats 1600000 in
-- The sides are long pastings.
/-- The second side of a flip is an occurrence of what its saddle is an occurrence of. -/
theorem occ_flipSaddleCusp (hp : IsPastingOf cusps d.cuspFst.hom)
    (hs : IsOccurrence cusps η d.saddle'.inv) : IsOccurrence cusps η d.flipSaddleCusp := by
  simp only [ElbowCells.flipSaddleCusp, bicategoricalComp, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    tensorIso_hom, tensorIso_inv, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  repeat' first
    | exact hs
    | (refine occ_pasting_comp ?_ ?_;
        on_goal 1 => ((repeat' first | with_reducible exact hp | constructor); done))
    | (refine occ_comp_pasting ?_ ?_;
        on_goal 1 => ((repeat' first | with_reducible exact hp | constructor); done))
    | with_reducible apply IsOccurrence.whiskerLeft
    | with_reducible apply IsOccurrence.whiskerRight
    | with_reducible apply IsOccurrence.tensor_id
    | with_reducible apply IsOccurrence.id_tensor

set_option maxHeartbeats 1600000 in
-- The sides are long pastings.
/-- The first side of a reversed flip is an occurrence of what its saddle is an occurrence of. -/
theorem occ_flipCuspSaddleRev (hp : IsPastingOf cusps d.cuspFst.inv)
    (hs : IsOccurrence cusps η d.saddle'.hom) : IsOccurrence cusps η d.flipCuspSaddleRev := by
  simp only [ElbowCells.flipCuspSaddleRev, bicategoricalComp, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    tensorIso_hom, tensorIso_inv, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  repeat' first
    | exact hs
    | (refine occ_pasting_comp ?_ ?_;
        on_goal 1 => ((repeat' first | with_reducible exact hp | constructor); done))
    | (refine occ_comp_pasting ?_ ?_;
        on_goal 1 => ((repeat' first | with_reducible exact hp | constructor); done))
    | with_reducible apply IsOccurrence.whiskerLeft
    | with_reducible apply IsOccurrence.whiskerRight
    | with_reducible apply IsOccurrence.tensor_id
    | with_reducible apply IsOccurrence.id_tensor

set_option maxHeartbeats 1600000 in
-- The sides are long pastings.
/-- The second side of a reversed flip is an occurrence of what its saddle is an occurrence of. -/
theorem occ_flipSaddleCuspRev (hp : IsPastingOf cusps d.cuspFst'.hom)
    (hs : IsOccurrence cusps η d.saddle.inv) : IsOccurrence cusps η d.flipSaddleCuspRev := by
  simp only [ElbowCells.flipSaddleCuspRev, bicategoricalComp, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    tensorIso_hom, tensorIso_inv, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  repeat' first
    | exact hs
    | (refine occ_pasting_comp ?_ ?_;
        on_goal 1 => ((repeat' first | with_reducible exact hp | constructor); done))
    | (refine occ_comp_pasting ?_ ?_;
        on_goal 1 => ((repeat' first | with_reducible exact hp | constructor); done))
    | with_reducible apply IsOccurrence.whiskerLeft
    | with_reducible apply IsOccurrence.whiskerRight
    | with_reducible apply IsOccurrence.tensor_id
    | with_reducible apply IsOccurrence.id_tensor

set_option maxHeartbeats 1600000 in
-- The turned saddles are long pastings.
/-- Both turned saddles are occurrences of what the saddles are occurrences of. -/
theorem occ_saddleTurn {p : CellPair (e ≫ c) (𝟙 (tensorObj a b))} :
    (IsOccurrence cusps η p.hom → IsOccurrence cusps η (saddleTurn p).hom) ∧
      (IsOccurrence cusps η p.inv → IsOccurrence cusps η (saddleTurn p).inv) := by
  constructor <;> intro hs <;>
  simp only [saddleTurn, CellPair.hom, CellPair.inv, bicategoricalComp,
    BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc] <;>
  repeat' first
    | exact hs
    | (refine occ_pasting_comp ?_ ?_; on_goal 1 => ((repeat' constructor); done))
    | (refine occ_comp_pasting ?_ ?_; on_goal 1 => ((repeat' constructor); done))
    | with_reducible apply IsOccurrence.whiskerLeft
    | with_reducible apply IsOccurrence.whiskerRight

end Canon.Bord2.Oriented.Pre
