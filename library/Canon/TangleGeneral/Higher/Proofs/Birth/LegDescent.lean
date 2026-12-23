import Canon.TangleGeneral.Higher.Proofs.Birth.LegWidth
import Canon.TangleGeneral.Higher.Proofs.Birth.NewMiddleKeep

/-!
# The descent of the new middle of formed stars

A member of a formed star which is new in the middle descends somewhere on its fold.  Outside the
straight part the fold of a star rises, so it descends in the straight part.  So the families
reached by a map into the new middle of the part at the births descend between their inner points,
which is what the choice of the width of the new leg asks, and the first map is such a map on the
new middle of the part.

## Main results

* `TangleGeneral.Higher.FoldStar.exists_straight_descends`: the descent is in the straight part.
* `TangleGeneral.Higher.descends_of_mem_newPart`: **maps into the new middle.**
* `TangleGeneral.Higher.birthFirstMap_mem_newPart`: **the first map stays in the new middle.**
* `TangleGeneral.Higher.descends_birthNewMap`: **its families descend.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 1)}

/-- **A star descends only in the straight part.** -/
theorem FoldStar.exists_straight_descends {l : ℕ} {K : Fin (k + (n + 1)) → ℕ}
    {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} (C : FoldStar σ) (hn : 1 ≤ n)
    (hc : HasMemberCharts σ p) {s : ExtSimplex l}
    (h : ∃ Y ∈ foldSet σ s, deriv (fun W ↦ foldValue σ (W, s)) Y < 0) :
    ∃ Y ∈ Icc (C.toProfile.straightStart s) (C.toProfile.straightEnd s),
      deriv (fun W ↦ foldValue σ (W, s)) Y < 0 := by
  obtain ⟨Y, hY, hd⟩ := h
  have hd' := (C.foldValue_eventuallyEq hn hc hY).deriv_eq ▸ hd
  have hY' := C.mem_foldSet_iff_profile.1 hY
  exact ⟨Y, ⟨le_of_not_ge fun e ↦ (profile_le_of_le_straightStart hY' e).2.not_gt hd',
    le_of_not_ge fun e ↦ (le_profile_of_straightEnd_le hY' e).2.not_gt hd'⟩, hd⟩

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hn : 1 ≤ n) (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)

section Descent

variable (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
include hn hBP hall

/-- **Families reached by a map into the new middle descend** between their inner points. -/
theorem descends_of_mem_newPart
    {Z : ((markedTangles π (Mark k n)).obj d).Subcomplex}
    (r : (Z : SSet) ⟶ (markedTangles π (Mark k n)).obj d)
    (hfold : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
      Nonempty (FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))))
    (hcharts : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
      HasMemberCharts (LabelledSimplex.toPBordSimplex (r.app L z)) p)
    (hr : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
      r.app L z ∈ (birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d).obj L)
    ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len) :
    ∃ Y ∈ Icc ((innerStart r hfold).value z s) ((innerEnd r hfold).value z s),
      deriv (fun W ↦ foldValue (reachedFamily r z).toPBordSimplex (W, s)) Y < 0 :=
  (hfold z).some.exists_straight_descends hn (hcharts z)
    ((new_middle_iff (reachedFamily r z) hn (hcharts z) (hall _ (hr z).1.1.2)
      ((hfold z).some.isStarAt hn (hcharts z))).1
      ((mem_newPart_iff_new_middle h hBP (hr z).1).1 (hr z).2) s)

end Descent

variable (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (hQ : IsOpenCondition Q)
  (hB : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B)
  (S : SimplexData (birthPart π p Q B IsStarMember d : SSet))
include hBP

/-- **The first map stays in the new middle** of the part at the births. -/
theorem birthFirstMap_mem_newPart {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p Q B IsStarMember d : SSet).obj L)
    (hz : z.1 ∈ (newPart h.mem_of_simplicial d).obj L) :
    (birthFirstMap hπ hQ hB S hn).app L z ∈
      (birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d).obj L := by
  obtain ⟨D, rfl⟩ : ∃ D, S.toSimplex D = z := ⟨_, S.toSimplex_choose z⟩
  rw [← toSimplex_birthInnerStage_one hπ hQ hB S hn D]
  exact ⟨(S.toSimplex _).2, mem_newPart_oneNewSub (isGoodOffHorizontal_classCondition _ _) h
    (hBP _ (S.toSimplex _).2.1.2)
    (fun _ y s ↦ isPoint_birthInnerStage_iff hπ hQ hB S hn _ D y s) hz⟩

omit hBP

/-- The first map on the new middle of the part. -/
abbrev birthNewMap :
    (birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet ⟶
      (markedTangles π (Mark k n)).obj d :=
  SSet.Subcomplex.homOfLE inf_le_left ≫ birthFirstMap hπ hQ hB S hn

/-- Its families are about smooth star profiles. -/
theorem nonempty_foldStar_birthNewMap {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d :
      SSet.Subcomplex _).toSSet.obj L) :
    Nonempty (FoldStar (LabelledSimplex.toPBordSimplex
      ((birthNewMap h hn hπ hQ hB S).app L z))) :=
  nonempty_foldStar_birthFirstMap hπ hQ hB S hn _

/-- They have charts of their members. -/
theorem hasMemberCharts_birthNewMap {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d :
      SSet.Subcomplex _).toSSet.obj L) :
    HasMemberCharts (LabelledSimplex.toPBordSimplex ((birthNewMap h hn hπ hQ hB S).app L z)) p :=
  hasMemberCharts_of_hasBirthForm _ (hasBirthForm_birthFirstMap hπ hQ hB S hn _)

variable (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
include hBP hall

/-- **They descend between their inner points**, as the choice of the width of the new leg asks. -/
theorem descends_birthNewMap ⦃L : SimplexCategoryᵒᵖ⦄
    (z : (birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d :
      SSet.Subcomplex _).toSSet.obj L) (s : ExtSimplex L.unop.len) :
    ∃ Y ∈ Icc ((innerStart _ (nonempty_foldStar_birthNewMap h hn hπ hQ hB S)).value z s)
        ((innerEnd _ (nonempty_foldStar_birthNewMap h hn hπ hQ hB S)).value z s),
      deriv (fun W ↦ foldValue
        (reachedFamily (birthNewMap h hn hπ hQ hB S) z).toPBordSimplex (W, s)) Y < 0 :=
  descends_of_mem_newPart h hn hBP hall (birthNewMap h hn hπ hQ hB S)
    (nonempty_foldStar_birthNewMap h hn hπ hQ hB S) (hasMemberCharts_birthNewMap h hn hπ hQ hB S)
    (fun z ↦ birthFirstMap_mem_newPart h hn hBP hπ hQ hB S _ z.2.2) z s

end TangleGeneral.Higher
