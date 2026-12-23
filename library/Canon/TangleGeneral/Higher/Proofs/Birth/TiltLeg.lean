import Canon.TangleGeneral.Higher.Proofs.Birth.FormMember
import Canon.TangleGeneral.Higher.Proofs.Birth.LabelStage
import Canon.TangleGeneral.Higher.Proofs.Birth.StepLegs
import Canon.TangleGeneral.Higher.Proofs.Birth.TiltKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.TiltStage

/-!
# The old leg of the births of a pair

On the part at the births of a pair over a class which holds the formed tangles, the tilt after
the squeeze of the first map keeps the part, keeps the tangles of the earlier step and ends in
them.  So the tangles of the earlier step in the part include in it by a weak equivalence.

## Main definitions

* `TangleGeneral.Higher.birthTiltStage`: the tilt on the part at the births.

## Main results

* `TangleGeneral.Higher.isWeakEquivalence_birthPart_inf_filtration`: **the old leg.**
* `TangleGeneral.Higher.isWeakEquivalence_birthPart_inf_markedPart_of_isPairClass`: that of the
  step of births.
-/

open CategoryTheory Opposite HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart baseMap)
open TangleGeneral.Local (Sub)

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {ι : Type*} [Finite ι]
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {B : Sub (markedTangles π (Mark k n))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
  (hB : memberwiseSub (HasBirthFormNear p (IsPairClass g p)) (fun g _ h ↦ h.restrict g) ≤ B)
  (S : SimplexData (birthPart π p (IsPairClass g p) B IsStarMember d : SSet)) (hn : 1 ≤ n)

/-- The members of the first map have charts with their data. -/
theorem exists_memberChart_birthFirstMap {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d : SSet).obj L)
    (s : ExtSimplex L.unop.len) :
    ∃ dom φ F sh, IsBirthChart (l := 0) p (memberOverPoint (LabelledSimplex.toPBordSimplex
        ((birthFirstMap hπ (isOpenCondition_isPairClass g p) hB S hn).app L z)).M s)
          dom φ F sh ∧
      HasMemberAxisData p (IsPairClass g p) (simplexMembers ((birthFirstMap hπ
        (isOpenCondition_isPairClass g p) hB S hn).app L z : LabelledSimplex (r := 0)
          (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len) s) dom φ F :=
  exists_memberChart_of_hasBirthForm _ (hasBirthForm_birthFirstMap hπ _ hB S hn z s)

include hB hn in
/-- Its folds have the slopes of their profiles. -/
theorem hasFoldSlopes_birthFirstMap {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d : SSet).obj L)
    (C : FoldStar (LabelledSimplex.toPBordSimplex
      ((birthFirstMap hπ (isOpenCondition_isPairClass g p) hB S hn).app L z))) :
    HasFoldSlopes (LabelledSimplex.toPBordSimplex
      ((birthFirstMap hπ (isOpenCondition_isPairClass g p) hB S hn).app L z)) C.toProfile :=
  (hasMemberCharts_of_hasBirthForm _
    (hasBirthForm_birthFirstMap hπ _ hB S hn z)).hasFoldSlopes hn C

include hB hn in
/-- The tilted families of the first map are in the part. -/
theorem tiltedFamily_birthFirstMap_mem {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d : SSet).obj L)
    (C : FoldStar (LabelledSimplex.toPBordSimplex
      ((birthFirstMap hπ (isOpenCondition_isPairClass g p) hB S hn).app L z))) :
    tiltedFamily ((birthFirstMap hπ (isOpenCondition_isPairClass g p) hB S hn).app L z :
        LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len)
          L.unop.len) C hn (hasFoldSlopes_birthFirstMap hπ hB S hn z C) (markTwistAction k n) w ∈
      (birthPart π p (IsPairClass g p) B IsStarMember d).obj L :=
  tiltedFamily_mem_birthPart hn hπ hB _ w (exists_memberChart_birthFirstMap hπ hB S hn z)

/-- **The tilt on the part at the births.** -/
def birthTiltStage : S.Stage :=
  foldTiltStage hn (markTwistAction k n) S
    (birthFirstMap hπ (isOpenCondition_isPairClass g p) hB S hn)
    (nonempty_foldStar_birthFirstMap hπ _ hB S hn) (hasFoldSlopes_birthFirstMap hπ hB S hn)
    (tiltedFamily_birthFirstMap_mem hπ hB S hn)

/-- Its values. -/
theorem toSimplex_birthTiltStage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L) (C : FoldStar (LabelledSimplex.toPBordSimplex
      ((birthFirstMap hπ (isOpenCondition_isPairClass g p) hB S hn).app L (S.toSimplex D)))) :
    (S.toSimplex ((birthTiltStage hπ hB S hn).deform w D)).1 =
      tiltedFamily ((birthFirstMap hπ (isOpenCondition_isPairClass g p) hB S hn).app L
          (S.toSimplex D) : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
            (fun i ↦ (d.unop i).len) L.unop.len)
        C hn (hasFoldSlopes_birthFirstMap hπ hB S hn _ C) (markTwistAction k n) w :=
  toSimplex_foldTiltStage hn (markTwistAction k n) S _
    (nonempty_foldStar_birthFirstMap hπ _ hB S hn) (hasFoldSlopes_birthFirstMap hπ hB S hn)
    (tiltedFamily_birthFirstMap_mem hπ hB S hn) w D C

/-- **The tilt keeps the earlier step.** -/
theorem birthTiltStage_keep {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L)
    (h : (markedSub (filtrationCondition k n ((p : ℕ) + 1)) π).Mem (S.toSimplex D).1) :
    (markedSub (filtrationCondition k n ((p : ℕ) + 1)) π).Mem
      (S.toSimplex ((birthTiltStage hπ hB S hn).deform w D)).1 := by
  have hold : (markedSub (filtrationCondition k n ((p : ℕ) + 1)) π).Mem
      ((birthFirstMap hπ (isOpenCondition_isPairClass g p) hB S hn).app L (S.toSimplex D)) :=
    (unmarked_newMarking_filtrationCondition _).le _
      ((unmarked_birthFirstMap_iff hπ _ hB S hn _).2
        ((unmarked_newMarking_filtrationCondition _).ge _ h))
  obtain ⟨C⟩ := nonempty_foldStar_birthFirstMap hπ (isOpenCondition_isPairClass g p) hB S hn
    (S.toSimplex D)
  rw [toSimplex_birthTiltStage hπ hB S hn w D C]
  exact fun s ↦ isMarkedAt_tiltedFamily hn _ w
    (exists_memberChart_birthFirstMap hπ hB S hn _) hπ hold s

/-- **The tilt ends in the earlier step.** -/
theorem birthTiltStage_one {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    (markedSub (filtrationCondition k n ((p : ℕ) + 1)) π).Mem
      (S.toSimplex ((birthTiltStage hπ hB S hn).deform (fun _ ↦ 1) D)).1 := by
  obtain ⟨C⟩ := nonempty_foldStar_birthFirstMap hπ (isOpenCondition_isPairClass g p) hB S hn
    (S.toSimplex D)
  rw [toSimplex_birthTiltStage hπ hB S hn _ D C]
  exact fun s ↦ isMarkedAt_tiltedFamily_one hn _
    (exists_memberChart_birthFirstMap hπ hB S hn _) hπ s

include hπ hB hn in
/-- **The old leg of the births of a pair**: the tangles of the earlier step in the part include
in it by a weak equivalence. -/
theorem isWeakEquivalence_birthPart_inf_filtration
    (d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (inf_le_left : birthPart π p (IsPairClass g p) B IsStarMember d ⊓
          (markedSub (filtrationCondition k n ((p : ℕ) + 1)) π).set d ≤
        birthPart π p (IsPairClass g p) B IsStarMember d)) :=
  isWeakEquivalence_birthPart_inf_markedSub hπ (isOpenCondition_isPairClass g p) hB
    (SimplexData.self _) hn (isGoodOffHorizontal_classCondition _ _)
    (birthTiltStage hπ hB _ hn)
    (fun _ D ↦ toSimplex_foldTiltStage_zero hn (markTwistAction k n) _ _
      (nonempty_foldStar_birthFirstMap hπ _ hB _ hn) (hasFoldSlopes_birthFirstMap hπ hB _ hn)
      (tiltedFamily_birthFirstMap_mem hπ hB _ hn) (squeezeFold_birthFirstMap_mem hπ _ hB _ hn) D)
    (fun _ w D ↦ birthTiltStage_keep hπ hB _ hn w D) fun _ D ↦ birthTiltStage_one hπ hB _ hn D

/-- **The old leg of the step of births.** -/
theorem isWeakEquivalence_birthPart_inf_markedPart_of_isPairClass {m : ℕ} {p : Fin (m + 2)}
    {A : Type*} [Finite A] {g : A → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
    {B : Sub (markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1)))}
    (hB : memberwiseSub (HasBirthFormNear p (IsPairClass g p)) (fun g _ h ↦ h.restrict g) ≤ B)
    (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (show birthPart (baseMap 0 k (m + 2)) p (IsPairClass g p) B IsStarMember d ⊓
          (markedPart k (m + 1) ((p : ℕ) + 1)).set d ≤
        birthPart (baseMap 0 k (m + 2)) p (IsPairClass g p) B IsStarMember d from inf_le_left)) :=
  isWeakEquivalence_birthPart_inf_filtration (fun _ ↦ toSubmodule_baseGrass) hB
    (Nat.le_add_left 1 m) d

end TangleGeneral.Higher
