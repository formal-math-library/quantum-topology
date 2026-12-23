import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegFront

/-!
# Induction along the front of the new leg

The families which the new leg contracts along the axis come from the shrunk ones by cutting down
and contracting across the axis alone, so what both keep and the shrunk families have, they have.

## Main results

* `TangleGeneral.Higher.squeezeAgainMap_birthLegAcrossStage_induction`: **the induction.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {ι : Type*} [Finite ι]
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {j : ℕ} {B : Sub (markedTangles π (Mark k n))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hn : 1 ≤ n) (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
  (hB : memberwiseSub (HasBirthFormNear p (IsPairClass g j)) (fun g _ h ↦ h.restrict g) ≤ B)
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
  (T : SimplexData (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)
  (flat : SmoothMargins (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet ℝ)
  (hflat : ∀ ⦃L⦄ (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s,
      IsUpperSet {Λ | flat.Allows z s Λ})

/-- **What cutting down and contracting across keep passes from the shrunk family to the one
which contracts along the axis.** -/
theorem squeezeAgainMap_birthLegAcrossStage_induction {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
    {M : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))
      (fun i ↦ (d.unop i).len) L.unop.len → Prop}
    (hcutDown : ∀ σ, M σ → ∀ J hJ hcut, M (LabelledSimplex.cutDown σ J hJ hcut))
    (hacross : ∀ σ, M σ → ∀ J hroom T hT hT01 hcut hmiss,
      M (acrossFamily (σ := σ) (J := J) (T := T) (p := p) hn hroom hT hT01 hcut hmiss))
    (hM : M (shrinkImage (birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB
        (SimplexData.self _)) (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
      (hasMemberCharts_birthNewMap h hn hπ _ hB _)
      (descends_birthNewMap h hn hBP hπ _ hB _ hall) flat hflat (markTwistAction k n)
      (fun _ ↦ 1) z)) :
    M ((squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)).app L z) := by
  obtain ⟨D, rfl⟩ : ∃ D, T.toSimplex D = z := ⟨_, T.toSimplex_choose z⟩
  rw [squeezeAgainMap, trimmedInnerMap_app]
  refine hcutDown _ ?_ _ _ _
  -- contracting across
  rw [birthLegAcrossStage, birthAcrossStage, acrossAgainStage,
    toSimplex_acrossStage T _ hn _ (acrossAgainIntervals_map _ T hn _ _)
      (isAcrossRoom_acrossAgainIntervals _ T hn _ _)]
  refine hacross _ ?_ _ _ _ _ _ _ _
  rw [squeezeAgainMap, trimmedInnerMap_app]
  refine hcutDown _ ?_ _ _ _
  -- narrowing
  rw [toSimplex_narrowAgainStage T (birthHalveStage h hn hπ hB hBP hall T flat hflat) hB hn
    inf_le_left (fun hz ↦ (isBirthSubpart_inf_newPart h hBP).mem_of_points hz)
    (hasBirthForm_birthHalveStage h hn hπ hB hBP hall T flat hflat)]
  unfold NarrowChoice.image IsNarrowing.narrowed
  refine hcutDown _ ?_ _ _ _
  rw [reachedFamily, stageEnd_app, birthHalveStage,
    SimplexData.Stage.toSimplex_after _ _ _ _ rfl, toSimplex_halveStage]
  -- halving and squeezing again
  unfold halvedTangle trimTangle
  refine hcutDown _ ?_ _ _ _
  obtain ⟨C⟩ := nonempty_foldStar_squeezeAgainMap (isBirthSubpart_inf_newPart h hBP) T hn
    (birthShrinkStage h hn hπ hB hBP hall T flat hflat)
    (hasBirthForm_birthShrinkStage h hn hπ hB hBP hall T flat hflat) (T.toSimplex D)
  rw [toSimplex_squeezeAgainStage hB (isBirthSubpart_inf_newPart h hBP) T hn _
    (hasBirthForm_birthShrinkStage h hn hπ hB hBP hall T flat hflat) _ D C]
  unfold squeezeFold
  refine hcutDown _ ?_ _ _ _
  rw [squeezeAgainMap, trimmedInnerMap_app, birthShrinkStage, toSimplex_shrinkStage
    (birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB (SimplexData.self _))
    (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
    (hasMemberCharts_birthNewMap h hn hπ _ hB _)
    (descends_birthNewMap h hn hBP hπ _ hB _ hall) flat hflat (markTwistAction k n) T
    (fun w z ↦ shrinkImage_birthNewMap_mem h hn hBP hall hπ hB (SimplexData.self _) flat hflat w z)]
  exact hcutDown _ hM _ _ _

end TangleGeneral.Higher
