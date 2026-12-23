import Canon.TangleGeneral.Higher.Proofs.Birth.NewReach
import Canon.TangleGeneral.Higher.Proofs.Birth.StepLegs
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMeetPairs
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Space
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.Invariance

/-!
# The middle leg of the births in a meet of the top axis

On the new middle of the part at the births in a meet of the top axis, a deformation reached from
the squeeze which ends on a slot at the starts of moving long boxes reads the turns with the signs
there by a weak equivalence, as soon as these boxes start at values of a family of members with
moving marks whose signed scaled turns are those of the meet up to homotopy.

## Main results

* `TangleGeneral.Higher.signedTurns_mem_of_start`: the turns and determinants of such a family.
* `TangleGeneral.Higher.isWeakEquivalence_topSlot_reading_of_isReached`: **the middle leg at the
  top axis.**
* `TangleGeneral.Higher.isWeakEquivalence_topSlot_reading_of_end`: the same from parameters of all
  the families.
* `TangleGeneral.Higher.isWeakEquivalence_topMeetSlot_reading_of_end`: **the last input of the pairs
  of a meet of the top axis**, at the moved configurations with signed marks.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open CobordismGeneral
open HigherCat (extSimplexTop)
open CobordismGeneral.Generation (cubeIndex cubeRegion cubeLong_le)
open TangleGeneral.Values (shape shapeMap)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Diagram Sub)
open TangleGeneral.Generation (IsOnBoundary OffBoundary newPart partSlot)
open TangleGeneral.Continuous

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}
  (hone : ∃ i : s, g i = 1) {T : SSet.{0}} (E : MemberFamily k (m + 1) T)
  (μ : T ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (m + 1)))
  {a : Fin (k + (m + 2)) → SimplexCategory} {J : ∀ l i, IntSimplex (a i).len l}
  (hJ : ∀ {l l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) i, (J l i).spatial f = J l' i)
  {Y : Diagram (k + (m + 2))} {ρ : Y ⟶ HigherCat.representable.{0} a}
  (hplaced : E.IsPlacedOver J ρ) (η : HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⟶ Y)
  {C : (shape (cubeRegion (k + m))).toDiagram ⋙ tensorRight T ⟶
    (birthMiddle (Fin.last (m + 1)) (isCentreCondition_mem (markedSub
      (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
        (baseMap 0 k (m + 2))))).toDiagram}
  {H : HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙ tensorRight (T ⊗ Δ[1]) ⟶
    markedTangles (k := k) (n := m + 2) (baseMap 0 k (m + 2)) (Mark k (m + 1))}
  (hstart : cellPathEnd (cubeIndex (k + m + 2)) SSet.ι₀ ≫ H = Functor.whiskerRight
    (longCell (k + m) ≫ shapeMap (cubeLong_le (k + m))) (tensorRight T) ≫ C ≫
      (birthMiddle (Fin.last (m + 1)) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2))))).ι)
  (hlower : ∀ (l : SimplexCategoryᵒᵖ) (u : T.obj l),
    ¬ (markedPart k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)).Mem
      ((H.app (op (cubeIndex (k + m + 2)))).app l
        (ULift.up (𝟙 _), (SSet.ι₀ : T ⟶ T ⊗ Δ[1]).app l u)))
  (hT : cellPathEnd (cubeIndex (k + m + 2)) SSet.ι₀ ≫ H =
    Functor.whiskerRight η (tensorRight T) ≫ movingMark (E.toTang hJ hplaced) μ)

include hone hstart hlower hT

/-- **The scaled turns and determinants at starts in the middle and new lie in the meet.** -/
theorem signedTurns_mem_of_start {L : SimplexCategoryᵒᵖ} (u : T.obj L)
    (x : ExtSimplex L.unop.len) :
    (E.scaledTurns μ u x, E.covectorDets μ u x) ∈ signedTurns fun i : s ↦ g i := by
  have hU : (birthMiddle (Fin.last (m + 1)) (isCentreCondition_mem (markedSub
      (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
        (baseMap 0 k (m + 2))))).Mem
      (((cellPathEnd (cubeIndex (k + m + 2)) SSet.ι₀ ≫ H).app
        (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _), u)) := by
    rw [hstart]
    exact (((Functor.whiskerRight (longCell (k + m) ≫ shapeMap (cubeLong_le (k + m)))
      (tensorRight T) ≫ C).app _).app L _).2
  have hnew : ¬ (markedPart k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)).Mem
      (((cellPathEnd (cubeIndex (k + m + 2)) SSet.ι₀ ≫ H).app
        (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _), u)) := hlower L u
  rw [hT] at hU hnew
  exact MemberFamily.signedTurns_mem E μ (A := signedTurns fun i : s ↦ g i)
    (isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
      (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
        (baseMap 0 k (m + 2))))) hJ hplaced
    (fun z y hz ↦ signedTurnValue_mem
      (G := (middleCondition k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)).inter
        (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s) rfl)
      hone id (fun h ↦ ⟨h.1, fun i ↦ slopeCondition_of_slopeMeet h.2 i.2⟩)
      birthMiddle_le_topMeet z y hz)
    ((η.app (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _)), u)
    ⟨hU, fun h ↦ hnew ((unmarked_newMarking_filtrationCondition _).le _ h)⟩ x

variable [SSet.KanComplex T]
  (hform : ∀ (l : SimplexCategoryᵒᵖ) (y : (T ⊗ Δ[1] : SSet.{0}).obj l),
    (birthFormedSub (baseMap 0 k (m + 2)) (Fin.last (m + 1))
      (IsPairClass (fun i : s ↦ g i) (Fin.last (m + 1)))
      (markedSub (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
        (baseMap 0 k (m + 2)))).Mem
          ((H.app (op (cubeIndex (k + m + 2)))).app l (ULift.up (𝟙 _), y)))
  (hstar : ∀ (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ) {l : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙
      tensorRight (T ⊗ Δ[1])).obj d).obj l),
    ¬ IsOnBoundary (cubeIndex (k + m + 2)) z.1.down →
      (H.app d).app l z ∈ (memberwisePart IsStarMember d).obj l)
  (hρ : ∀ hmem, Canon.IsWeakEquivalence (E.signedReadIn μ (g := fun i : s ↦ g i) hmem))

include hρ

/-- **The middle leg at a slot of a meet of the top axis** from a deformation reached from the
squeeze which ends there at the starts of the long boxes of some parameters of the families. -/
theorem isWeakEquivalence_topSlot_reading_of_isReached
    {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
    (t : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d)
    (S : SimplexData ((birthPart (baseMap 0 k (m + 2)) (Fin.last (m + 1))
        (IsPairClass (fun i : s ↦ g i) (Fin.last (m + 1)))
        (markedSub (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2))) IsStarMember d ⊓
      newPart (isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2))))).mem_of_simplicial d :
        ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex) : SSet))
    {last : S.Stage}
    (hreach : SimplexData.Stage.IsReached
      (birthNewSqueeze (fun _ ↦ toSubmodule_baseGrass) (isOpenCondition_isPairClass _ _)
        (formedSub_le_slopeMeet (π := baseMap 0 k (m + 2)) fun _ ↦ toSubmodule_baseGrass)
        (Nat.le_add_left 1 m)
        (isGoodOffHorizontal_classCondition _ _) (fun _ h ↦ h)
        (isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
            (baseMap 0 k (m + 2))))) S) last)
    (u : (partSlot ((isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem
        (markedSub (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2))))).middleSlot
          (birthPart (baseMap 0 k (m + 2)) (Fin.last (m + 1))
            (IsPairClass (fun i : s ↦ g i) (Fin.last (m + 1)))
            (markedSub (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
              (baseMap 0 k (m + 2))) IsStarMember d)) t : SSet.{0}) ⟶ T)
    (hend : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L)
      (ht : (((isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
            (baseMap 0 k (m + 2))))).middleSlot
            (birthPart (baseMap 0 k (m + 2)) (Fin.last (m + 1))
              (IsPairClass (fun i : s ↦ g i) (Fin.last (m + 1)))
              (markedSub (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                (baseMap 0 k (m + 2))) IsStarMember d)).app L (S.toSimplex D) :
        OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d) = t),
        (S.toSimplex (last.deform (fun _ ↦ 1) D)).1 =
          (((isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
            (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
              (baseMap 0 k (m + 2))))).startModel
            (birthPart (baseMap 0 k (m + 2)) (Fin.last (m + 1))
              (IsPairClass (fun i : s ↦ g i) (Fin.last (m + 1)))
              (markedSub (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                (baseMap 0 k (m + 2))) IsStarMember d)
            (boxStart H) (fun {_} z ↦ boxStart_mem_birthMiddle _ hstart z)
            (not_mem_unmarked_boxStart hlower)
            (fun {_} z ↦ boxStart_mem_birthPart hform hstar z) t).app L
            (u.app L ⟨S.toSimplex D, ht⟩)).1.1) :
    Canon.IsWeakEquivalence ((partSlot (SSet.Subcomplex.homOfLE
        (show birthPart (baseMap 0 k (m + 2)) (Fin.last (m + 1))
              (IsPairClass (fun i : s ↦ g i) (Fin.last (m + 1)))
              (markedSub (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                (baseMap 0 k (m + 2))) IsStarMember d ⊓
            newPart (isCentredStep_birthMiddle (p := Fin.last (m + 1))
              (isCentreCondition_mem (markedSub
                (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                  (baseMap 0 k (m + 2))))).mem_of_simplicial d ≤
          newPart (isCentredStep_birthMiddle (p := Fin.last (m + 1))
            (isCentreCondition_mem (markedSub
              (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                (baseMap 0 k (m + 2))))).mem_of_simplicial d
          from inf_le_right) ≫
        (isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
            (baseMap 0 k (m + 2))))).slotMap d) t).ι ≫
      topMiddleReading hone d) := by
  obtain ⟨c, Ψ, rfl, hjoin₀, hjoin⟩ := hreach
  have hmem := fun {L : SimplexCategoryᵒᵖ} (z : T.obj L) (x : ExtSimplex L.unop.len) ↦
    signedTurns_mem_of_start hone E μ hJ hplaced η hstart hlower hT z x
  refine isWeakEquivalence_boxSlot_reading_of_squeezed _ (isOpenCondition_isPairClass _ _)
    (formedSub_le_slopeMeet (π := baseMap 0 k (m + 2)) fun _ ↦ toSubmodule_baseGrass)
    (fun _ h ↦ h) hstart hlower hform hstar _ (E.signedReadIn μ hmem) (hρ hmem) ?_
    t S Ψ hjoin₀ hjoin u hend
  rw [hT]
  intro l z hz
  exact MemberFamily.meetSignedReading_eq_signedReadIn E μ
    (isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
      (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
        (baseMap 0 k (m + 2))))) hJ hplaced
    (G := (middleCondition k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)).inter
      (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s) rfl)
    hone id (fun h ↦ ⟨h.1, fun i ↦ slopeCondition_of_slopeMeet h.2 i.2⟩)
    birthMiddle_le_topMeet hmem
    ((η.app d).app l z.1, z.2) rfl hz.2

include hform hstar in
/-- **The middle leg of a meet of the top axis** from a deformation reached from the squeeze which
ends at the starts of the long boxes of parameters read from the families, each at its own
slot. -/
theorem isWeakEquivalence_topSlot_reading_of_end
    (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ)
    (S : SimplexData ((birthPart (baseMap 0 k (m + 2)) (Fin.last (m + 1))
        (IsPairClass (fun i : s ↦ g i) (Fin.last (m + 1)))
        (markedSub (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2))) IsStarMember d ⊓
      newPart (isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2))))).mem_of_simplicial d :
        ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex) : SSet))
    {last : S.Stage}
    (hreach : SimplexData.Stage.IsReached
      (birthNewSqueeze (fun _ ↦ toSubmodule_baseGrass) (isOpenCondition_isPairClass _ _)
        (formedSub_le_slopeMeet (π := baseMap 0 k (m + 2)) fun _ ↦ toSubmodule_baseGrass)
        (Nat.le_add_left 1 m)
        (isGoodOffHorizontal_classCondition _ _) (fun _ h ↦ h)
        (isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
            (baseMap 0 k (m + 2))))) S) last)
    (u : ((birthPart (baseMap 0 k (m + 2)) (Fin.last (m + 1))
        (IsPairClass (fun i : s ↦ g i) (Fin.last (m + 1)))
        (markedSub (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2))) IsStarMember d ⊓
      newPart (isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2))))).mem_of_simplicial d :
        ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex) : SSet.{0}) ⟶ T)
    (hend : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      (S.toSimplex (last.deform (fun _ ↦ 1) D)).1 =
        ((boxStart H).app d).app L
          (ULift.up ((((isCentredStep_birthMiddle (p := Fin.last (m + 1))
            (isCentreCondition_mem (markedSub
              (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                (baseMap 0 k (m + 2))))).middleSlot
            (birthPart (baseMap 0 k (m + 2)) (Fin.last (m + 1))
              (IsPairClass (fun i : s ↦ g i) (Fin.last (m + 1)))
              (markedSub (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                (baseMap 0 k (m + 2))) IsStarMember d)).app L (S.toSimplex D) :
              OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d)).1,
            u.app L (S.toSimplex D)))
    (t : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d) :
    Canon.IsWeakEquivalence ((partSlot (SSet.Subcomplex.homOfLE
        (show birthPart (baseMap 0 k (m + 2)) (Fin.last (m + 1))
              (IsPairClass (fun i : s ↦ g i) (Fin.last (m + 1)))
              (markedSub (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                (baseMap 0 k (m + 2))) IsStarMember d ⊓
            newPart (isCentredStep_birthMiddle (p := Fin.last (m + 1))
              (isCentreCondition_mem (markedSub
                (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                  (baseMap 0 k (m + 2))))).mem_of_simplicial d ≤
          newPart (isCentredStep_birthMiddle (p := Fin.last (m + 1))
            (isCentreCondition_mem (markedSub
              (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                (baseMap 0 k (m + 2))))).mem_of_simplicial d
          from inf_le_right) ≫
        (isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
            (baseMap 0 k (m + 2))))).slotMap d) t).ι ≫
      topMiddleReading hone d) :=
  isWeakEquivalence_topSlot_reading_of_isReached hone E μ hJ hplaced η hstart hlower hT hform
    hstar hρ t S hreach ((partSlot _ t).ι ≫ u) fun L D ht ↦ by
      subst ht
      exact hend L D

omit hone hstart hlower hT hρ in
/-- Parameters with a sign form a Kan complex when the parameters do. -/
theorem kanComplex_withSign (S : SSet.{0}) [SSet.KanComplex S] : SSet.KanComplex (withSign S) :=
  have := Canon.kanComplex_discreteSSet Bool
  Canon.kanComplex_tensor

end TangleGeneral.Higher

namespace TangleGeneral.Higher

open CartesianMonoidalCategory

variable {k m : ℕ} {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}
  {S : SSet.{0}} [SSet.KanComplex S] (G : InnerProduct (k + (m + 2)))
  (ι : S ⟶ (rowFrameSet k (m + 1) (Fin.last (m + 1)) : SSet.{0}))
  (A : ∀ {L : SimplexCategoryᵒᵖ}, (withSign S).obj L → (Fin (L.unop.len + 1) → ℝ) →
    (Fin (k + (m + 1)) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ))
  (hA : ∀ {L : SimplexCategoryᵒᵖ} (z : (withSign S).obj L), ContDiff ℝ (⊤ : ℕ∞) (A z))
  (hpos : ∀ {L : SimplexCategoryᵒᵖ} (z : (withSign S).obj L) y,
    ∃ δ, IsRowPositive (Fin.last (m + 1)) (A z y) δ)
  (hAmap : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (z : (withSign S).obj L)
    (t : ExtSimplex L'.unop.len),
    A ((withSign S).map φ z) t.1 = A z (ExtSimplex.map φ.unop.toOrderHom t).1)
  (η : withSign S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Fin (k + (m + 2)) → ℝ))

/-- **The middle leg at the top axis of the moved configurations with signed marks**, from a
deformation reached from the squeeze which ends at the starts of their moving long boxes. -/
theorem isWeakEquivalence_topMeetSlot_reading_of_end (hone : ∃ i : s, g i = 1)
    (hform : ∀ {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
      (z : (((shape (cubeRegion (k + m))).toDiagram ⋙ tensorRight (withSign S)).obj K).obj L),
      (memberwiseSub (π := baseMap 0 k (m + 2))
        (HasBirthFormNear (Fin.last (m + 1))
          (IsPairClass (fun i : s ↦ g i) (Fin.last (m + 1) : Fin (m + 2))))
          (fun g' _ h ↦ h.restrict g')).Mem
            (((movedConfiguration A hA hpos hAmap (fst S _ ≫ ι) (signedMarks G ι) η).app K).app L
              z))
    (hformBend : ∀ (L : SimplexCategoryᵒᵖ) (y : (withSign S ⊗ Δ[1] : SSet.{0}).obj L),
      (memberwiseSub (π := baseMap 0 k (m + 2))
        (HasBirthFormNear (Fin.last (m + 1))
          (IsPairClass (fun i : s ↦ g i) (Fin.last (m + 1) : Fin (m + 2))))
          (fun g' _ h ↦ h.restrict g')).Mem
            (((movedBend A hA hpos hAmap (fst S _ ≫ ι) (signedMarks G ι) η).app
              (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _), y)))
    (hρ : ∀ hmem, Canon.IsWeakEquivalence
      ((movedPairFamily (fst S _ ≫ ι) A hA hpos hAmap).signedReadIn
        (movedMarks A hA hpos hAmap (signedMarks G ι) η) (g := fun i : s ↦ g i) hmem))
    (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ)
    (T : SimplexData ((birthPart (baseMap 0 k (m + 2)) (Fin.last (m + 1))
        (IsPairClass (fun i : s ↦ g i) (Fin.last (m + 1)))
        (markedSub (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2))) IsStarMember d ⊓
      newPart (isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2))))).mem_of_simplicial d :
        ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex) : SSet))
    {last : T.Stage}
    (hreach : SimplexData.Stage.IsReached
      (birthNewSqueeze (fun _ ↦ toSubmodule_baseGrass) (isOpenCondition_isPairClass _ _)
        (formedSub_le_slopeMeet (π := baseMap 0 k (m + 2)) fun _ ↦ toSubmodule_baseGrass)
        (Nat.le_add_left 1 m)
        (isGoodOffHorizontal_classCondition _ _) (fun _ h ↦ h)
        (isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
            (baseMap 0 k (m + 2))))) T) last)
    (u : ((birthPart (baseMap 0 k (m + 2)) (Fin.last (m + 1))
        (IsPairClass (fun i : s ↦ g i) (Fin.last (m + 1)))
        (markedSub (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2))) IsStarMember d ⊓
      newPart (isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2))))).mem_of_simplicial d :
        ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex) : SSet.{0}) ⟶
      withSign S)
    (hend : ∀ (L : SimplexCategoryᵒᵖ) (D : T.Data L),
      (T.toSimplex (last.deform (fun _ ↦ 1) D)).1 =
        ((boxStart (movedBend A hA hpos hAmap (fst S _ ≫ ι) (signedMarks G ι) η)).app d).app L
          (ULift.up ((((isCentredStep_birthMiddle (p := Fin.last (m + 1))
            (isCentreCondition_mem (markedSub
              (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                (baseMap 0 k (m + 2))))).middleSlot
            (birthPart (baseMap 0 k (m + 2)) (Fin.last (m + 1))
              (IsPairClass (fun i : s ↦ g i) (Fin.last (m + 1)))
              (markedSub (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                (baseMap 0 k (m + 2))) IsStarMember d)).app L (T.toSimplex D) :
              OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d)).1,
            u.app L (T.toSimplex D)))
    (t : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d) :
    Canon.IsWeakEquivalence ((partSlot (SSet.Subcomplex.homOfLE
        (show birthPart (baseMap 0 k (m + 2)) (Fin.last (m + 1))
              (IsPairClass (fun i : s ↦ g i) (Fin.last (m + 1)))
              (markedSub (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                (baseMap 0 k (m + 2))) IsStarMember d ⊓
            newPart (isCentredStep_birthMiddle (p := Fin.last (m + 1))
              (isCentreCondition_mem (markedSub
                (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                  (baseMap 0 k (m + 2))))).mem_of_simplicial d ≤
          newPart (isCentredStep_birthMiddle (p := Fin.last (m + 1))
            (isCentreCondition_mem (markedSub
              (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
                (baseMap 0 k (m + 2))))).mem_of_simplicial d
          from inf_le_right) ≫
        (isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
            (baseMap 0 k (m + 2))))).slotMap d) t).ι ≫
      topMiddleReading hone d) := by
  have := kanComplex_withSign S
  have hT := cellPathEnd_movedBend A hA hpos hAmap (fst S _ ≫ ι) (signedMarks G ι) η
    (readsModels_signedMarks G ι) (fun z t ↦ readsTimedRows_signedMarks G ι z t) hform
  refine isWeakEquivalence_topSlot_reading_of_end hone
    (movedPairFamily (fst S _ ≫ ι) A hA hpos hAmap)
    (movedMarks A hA hpos hAmap (signedMarks G ι) η) pairIntervals_spatial
    (isPlacedOver_movedPairFamily_region A hA hpos hAmap (fst S _ ≫ ι))
    (longCell (k + m) ≫ shapeMap (cubeLong_le (k + m))) hT
    (not_mem_movedBend_start A hA hpos hAmap (fst S _ ≫ ι) (signedMarks G ι) η) ?_
    (fun L y ↦ ⟨hformBend L y,
      formedSub_le_slopeMeet (fun _ ↦ toSubmodule_baseGrass) _ (hformBend L y)⟩)
    (fun d {_} z hz ↦
      movedBend_mem_star A hA hpos hAmap (fst S _ ≫ ι) (signedMarks G ι) η d z hz)
    hρ d T hreach u hend t
  exact hT

end TangleGeneral.Higher

end
