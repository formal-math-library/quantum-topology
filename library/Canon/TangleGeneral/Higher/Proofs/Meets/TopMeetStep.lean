import Canon.TangleGeneral.Higher.Proofs.Birth.TiltLeg
import Canon.TangleGeneral.Higher.Proofs.Meets.TopInstance
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMemberReading

/-!
# The step of births in a meet of the top axis from moving families

At the top axis the starts of the long boxes of a family of members with moving marks are read by
their scaled turns with the signs of their covectors.  So pairs attach from the configurations, the
long boxes and the equivalences of these readings at the parameters and at the slots.

## Main results

* `TangleGeneral.Higher.isPairAttached_slopeMeet_of_topMoving`: **the step at the top from moving
  families.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open CobordismGeneral
open HigherCat (extSimplexTop)
open CobordismGeneral.Generation (cubeIndex cubeOld cubeRegion cubeOld_le cubeOld_le_long
  cubeCell_le cubeLong_le)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Diagram Sub IsPairAttached)
open TangleGeneral.Generation (IsOnBoundary OffBoundary newPart partSlot pathEnds IsAttached)
open TangleGeneral.Values (shape shapeMap)
open TangleGeneral.Continuous

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}
  (hone : ∃ i : s, g i = 1)

/-- The middle at the births of a meet of the top axis lies in the meet. -/
theorem birthMiddle_le_topMeet :
    birthMiddle (Fin.last (m + 1)) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2)))) ≤
      markedSub ((middleCondition k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)).inter
        (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s) rfl)
        (baseMap 0 k (m + 2)) :=
  fun _ _ z hz ↦ (markedSub_inter_iff z).2
    ⟨hz.1, middleOneSub_le slopeMeet_of_filtrationCondition z hz⟩

include hone

/-- **The step of births in a meet of the top axis from moving families**, up to the equivalence
of their parameters with the turns with signs and those of the slots. -/
theorem isPairAttached_slopeMeet_of_topMoving {S : SSet.{0}}
    (C : (shape (cubeRegion (k + m))).toDiagram ⋙ tensorRight S ⟶
      (birthMiddle (Fin.last (m + 1)) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2))))).toDiagram)
    {w : (shape (cubeOld (k + m))).toDiagram ⋙ tensorRight S ⟶
      (markedPart k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)).toDiagram}
    (hC : Functor.whiskerRight (shapeMap (cubeOld_le (k + m)) ≫ shapeMap (cubeCell_le (k + m)))
      (tensorRight S) ≫ C = w ≫ Sub.homOfLE (markedPart_le_birthMiddle (p := Fin.last (m + 1))
        (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
            (baseMap 0 k (m + 2))))))
    (H : HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙ tensorRight (S ⊗ Δ[1]) ⟶
      markedTangles (k := k) (n := m + 2) (baseMap 0 k (m + 2)) (Mark k (m + 1)))
    (hstart : cellPathEnd (cubeIndex (k + m + 2)) SSet.ι₀ ≫ H = Functor.whiskerRight
      (longCell (k + m) ≫ shapeMap (cubeLong_le (k + m))) (tensorRight S) ≫ C ≫
        (birthMiddle (Fin.last (m + 1)) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
            (baseMap 0 k (m + 2))))).ι)
    {w₀ : HigherCat.representableBoundary.{0} (cubeIndex (k + m + 2)) ⋙ tensorRight S ⟶
      (markedPart k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)).toDiagram}
    (hfirst : IsAttached
      (Functor.whiskerRight (HigherCat.representableBoundaryι.{0} (cubeIndex (k + m + 2)))
        (tensorRight S)) w₀
      (Functor.whiskerRight (upperLeftCell (k + m) ≫ shapeMap (cubeCell_le (k + m)))
        (tensorRight S) ≫ C)
      (Sub.homOfLE (markedPart_le_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem
        (markedSub (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2)))))))
    (hlower : ∀ (l : SimplexCategoryᵒᵖ) (u : S.obj l),
      ¬ (markedPart k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)).Mem
        ((H.app (op (cubeIndex (k + m + 2)))).app l
          (ULift.up (𝟙 _), (SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app l u)))
    (hfinish : ∀ (l : SimplexCategoryᵒᵖ) (u : S.obj l),
      (markedPart k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)).Mem
        ((H.app (op (cubeIndex (k + m + 2)))).app l
          (ULift.up (𝟙 _), (SSet.ι₁ : S ⟶ S ⊗ Δ[1]).app l u)))
    (hmid : ∀ (l : SimplexCategoryᵒᵖ) (y : (S ⊗ Δ[1] : SSet.{0}).obj l),
      y ∉ (pathEnds S).obj l →
        ¬ (markedSub (middleCondition k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1))
          (baseMap 0 k (m + 2))).Mem
            ((H.app (op (cubeIndex (k + m + 2)))).app l (ULift.up (𝟙 _), y)))
    (hform : ∀ (l : SimplexCategoryᵒᵖ) (y : (S ⊗ Δ[1] : SSet.{0}).obj l),
      (birthFormedSub (baseMap 0 k (m + 2)) (Fin.last (m + 1))
        (IsPairClass (fun i : s ↦ g i) (Fin.last (m + 1)))
        (markedSub (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2)))).Mem
            ((H.app (op (cubeIndex (k + m + 2)))).app l (ULift.up (𝟙 _), y)))
    (hstar : ∀ (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ) {l : SimplexCategoryᵒᵖ}
      (z : ((HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙
        tensorRight (S ⊗ Δ[1])).obj d).obj l),
      ¬ IsOnBoundary (cubeIndex (k + m + 2)) z.1.down →
        (H.app d).app l z ∈ (memberwisePart IsStarMember d).obj l)
    (E : MemberFamily k (m + 1) S)
    (μ : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (m + 1)))
    {a : Fin (k + (m + 2)) → SimplexCategory} {J : ∀ l i, IntSimplex (a i).len l}
    (hJ : ∀ {l l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) i, (J l i).spatial f = J l' i)
    {Y : Diagram (k + (m + 2))} {ι : Y ⟶ HigherCat.representable.{0} a}
    (hplaced : E.IsPlacedOver J ι)
    (η : HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⟶ Y)
    (hT : cellPathEnd (cubeIndex (k + m + 2)) SSet.ι₀ ≫ H =
      Functor.whiskerRight η (tensorRight S) ≫ movingMark (E.toTang hJ hplaced) μ)
    (hρ : ∀ hmem, Canon.IsWeakEquivalence (E.signedReadIn μ (g := fun i : s ↦ g i) hmem))
    (hrZ : ∀ (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ)
      (t : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d),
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
        topMiddleReading hone d)) :
    IsPairAttached w (Functor.whiskerRight (shapeMap (cubeOld_le_long (k + m))) (tensorRight S))
      (Functor.whiskerRight (shapeMap (cubeLong_le (k + m))) (tensorRight S))
      (Sub.homOfLE (markedSub_le_joinMeet
        (G₀ := filtrationCondition k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1))
        (Gs := fun i ↦ slopeCondition k (m + 1) (g i)
          (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)) (baseMap 0 k (m + 2))
        (fun _ ↦ rfl) {s})) := by
  have hU : ∀ (L : SimplexCategoryᵒᵖ) (u : S.obj L),
      (birthMiddle (Fin.last (m + 1)) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2))))).Mem
        (((cellPathEnd (cubeIndex (k + m + 2)) SSet.ι₀ ≫ H).app
          (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _), u)) := fun L u ↦ by
    rw [hstart]
    exact (((Functor.whiskerRight (longCell (k + m) ≫ shapeMap (cubeLong_le (k + m)))
      (tensorRight S) ≫ C).app _).app L _).2
  have hnew : ∀ (L : SimplexCategoryᵒᵖ) (u : S.obj L),
      ¬ (markedPart k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)).Mem
        (((cellPathEnd (cubeIndex (k + m + 2)) SSet.ι₀ ≫ H).app
          (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _), u)) := hlower
  rw [hT] at hU hnew
  have hmem : ∀ {L : SimplexCategoryᵒᵖ} (u : S.obj L) (x : ExtSimplex L.unop.len),
      (E.scaledTurns μ u x, E.covectorDets μ u x) ∈ signedTurns fun i : s ↦ g i :=
    fun {L} u x ↦ MemberFamily.signedTurns_mem E μ (A := signedTurns fun i : s ↦ g i)
      (isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
        (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
          (baseMap 0 k (m + 2))))) hJ hplaced
      (fun z y hz ↦ signedTurnValue_mem
        (G := (middleCondition k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)).inter
          (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s) rfl)
        hone id (fun h ↦ ⟨h.1, fun i ↦ slopeCondition_of_slopeMeet h.2 i.2⟩)
        birthMiddle_le_topMeet z y hz)
      ((η.app (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _)), u)
      ⟨hU L u, fun h ↦ hnew L u ((unmarked_newMarking_filtrationCondition _).le _ h)⟩ x
  refine isPairAttached_birthStep_slopeMeet hone C hC H hstart hfirst hlower hfinish hmid hform
    hstar (fun d ↦ topMiddleReading hone d) (E.signedReadIn μ hmem) (hρ hmem) ?_
    (isWeakEquivalence_birthPart_inf_markedPart_of_isPairClass
      (formedSub_le_slopeMeet fun _ ↦ toSubmodule_baseGrass)) hrZ
  rw [hT]
  intro d l z hz
  exact MemberFamily.meetSignedReading_eq_signedReadIn E μ
    (isCentredStep_birthMiddle (p := Fin.last (m + 1)) (isCentreCondition_mem (markedSub
      (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s)
        (baseMap 0 k (m + 2))))) hJ hplaced
    (G := (middleCondition k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)).inter
      (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) s) rfl)
    hone id (fun h ↦ ⟨h.1, fun i ↦ slopeCondition_of_slopeMeet h.2 i.2⟩) birthMiddle_le_topMeet hmem
    ((η.app d).app l z.1, z.2) rfl hz.2

end TangleGeneral.Higher

end
