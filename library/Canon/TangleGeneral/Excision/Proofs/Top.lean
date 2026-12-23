import Canon.TangleGeneral.Excision.Proofs.TowerInParameter
import Canon.TangleGeneral.Excision.Proofs.TrimPieces
import Canon.TangleGeneral.Local.Proofs.Trimming.Trimmable

/-!
# The top of the tower of cuts

Let `Y` be a subdiagram hereditary in all directions, for instance the families all whose members
lie in one set of an open cover, and consider the last member of the tower over its base: near
each parameter the families have chains of cuts in all directions, one after another, with all
boxes small.  With margins `Y` includes locally in the families of which some trimming is so at
each parameter.  So `Y` is local in all families as soon as these are, in particular when every
member has such a trimming.

## Main definitions

* `TangleGeneral.Excision.CutModel.lastStage Y`: the last member of the tower over the base.

## Main results

* `TangleGeneral.Excision.CutModel.isLocal_le_robustUnion_lastStage`.
* `TangleGeneral.Excision.CutModel.isLocal_ι_of_robustUnion`: excision when the robust families
  are local.
* `TangleGeneral.Excision.CutModel.isLocal_ι_of_isTrimmable`: excision when every member has a
  trimming with small boxes.
* `TangleGeneral.Excision.CutModel.isLocal_ι_of_motions`: the same when families move to such
  members, as by thinning.
-/

open CategoryTheory Simplicial Opposite
open TangleGeneral.Local (Sub IsLocal)
open CobordismLow.Tower (Scale)
open scoped unitInterval

noncomputable section

namespace TangleGeneral.Excision.CutModel

variable {n N : ℕ} {M : CutModel n N} {Y : Sub M.diagram}

variable (Y) in
/-- The last member of the tower of stages over the base of `Y`. -/
abbrev lastStage : Sub M.diagram :=
  stageTower (smallBase Y) N

variable (hY : IsHereditary Y 0)

include hY in
/-- The last member contains the pullbacks of its families. -/
theorem mem_pull_lastStage {K : (Fin N → SimplexCategory)ᵒᵖ} {a b : ℕ}
    (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex b))
    {x : (M.diagram.obj K) _⦋b⦌} (h : (lastStage Y).Mem x) :
    (lastStage Y).Mem ((M.trimming.pullbacks K).pull u x) :=
  (isHereditary_stageTower (isHereditary_smallBase hY) N le_rfl).mem_pull u h

variable (hmargin : M.trimming.HasMargin (lastStage Y))

include hY in
/-- `Y` lies in the robust families of the last member. -/
theorem le_robustUnion_lastStage : Y ≤ M.trimming.robustUnion (lastStage Y) :=
  Local.Trimming.le_robustUnion (le_stageTower_smallBase hY N le_rfl)
    (isTrimClosed_of_isHereditary hY) fun u _ h ↦ hY.mem_pull u h

include hmargin in
/-- With margins `Y` includes locally in the robust families of the last member. -/
theorem isLocal_le_robustUnion_lastStage :
    IsLocal (Sub.homOfLE (le_robustUnion_lastStage hY)) :=
  Local.Trimming.isLocal_le_robustUnion (le_stageTower_smallBase hY N le_rfl)
    (isTrimClosed_of_isHereditary hY) (fun u _ h ↦ hY.mem_pull u h) (mem_pull_lastStage hY)
    (fun r _ hr h ↦ Local.Trimming.mem_trim_of_hasMargin (mem_pull_lastStage hY)
      (isLocalInParameter_stageTower isLocalInParameter_smallBase N) hmargin r hr h)
    (isLocal_le_stageTower_smallBase hY N le_rfl)

include hY hmargin in
/-- **Excision.** With margins `Y` includes locally in all families when the robust families of
the last member do. -/
theorem isLocal_ι_of_robustUnion
    (hA : IsLocal (M.trimming.robustUnion (lastStage Y)).ι) : IsLocal Y.ι := by
  have h := (isLocal_le_robustUnion_lastStage hY hmargin).comp hA
  rwa [Sub.homOfLE_ι] at h

include hY hmargin in
/-- **Excision for small boxes.** With margins `Y` includes locally in all families when each
member has a trimming which near it has chains of cuts in all directions with all boxes in `Y`. -/
theorem isLocal_ι_of_isTrimmable
    (h : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} (y : (M.diagram.obj K) _⦋0⦌),
      M.trimming.IsTrimmable (lastStage Y) y) : IsLocal Y.ι := by
  refine isLocal_ι_of_robustUnion hY hmargin ?_
  have e : M.trimming.robustUnion (lastStage Y) = Sub.full M.diagram :=
    Sub.ext fun {d L} z ↦ ⟨fun _ ↦ trivial, fun _ ↦
      (Local.Trimming.mem_robustUnion_iff (l := L.unop.len)
        (isLocalInParameter_stageTower isLocalInParameter_smallBase N) hmargin).2 fun s ↦ h _⟩
  rw [e]
  have := Sub.isIso_ι_full M.diagram
  exact Local.isLocal_of_isIso _

variable (hKan : ∀ K, SSet.KanComplex (M.diagram.obj K))
  (hmove : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : ℕ} (x : (M.diagram.obj K) _⦋l⦌),
    (∀ {a : ℕ} (α : ⦋a⦌ ⟶ ⦋l⦌), ¬ Function.Surjective α.toOrderHom →
      (M.trimming.robustUnion (lastStage Y)).Mem ((M.diagram.obj K).map α.op x)) →
    ∃ Φ : ∀ {a : ℕ}, C(Canon.TopologicalSimplex a, I × Canon.TopologicalSimplex l) →
        (M.diagram.obj K) _⦋a⦌,
      (∀ {a b : ℕ} (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex b))
        (w : C(Canon.TopologicalSimplex b, I × Canon.TopologicalSimplex l)),
        (M.trimming.pullbacks K).pull u (Φ w) = Φ (w.comp u)) ∧
      (∀ {a : ℕ} (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex l)),
        Φ ((ContinuousMap.const _ (0 : I)).prodMk u) = (M.trimming.pullbacks K).pull u x) ∧
      (∀ s : Canon.TopologicalSimplex l, M.trimming.IsTrimmable (lastStage Y)
        (Φ (ContinuousMap.const (Canon.TopologicalSimplex 0) ((1 : I), s)))) ∧
      ∀ (t : I) (s : Canon.TopologicalSimplex l), (∃ i, s.1 i = 0) →
        Φ (ContinuousMap.const (Canon.TopologicalSimplex 0) (t, s)) =
          (M.trimming.pullbacks K).pull (ContinuousMap.const (Canon.TopologicalSimplex 0) s) x)

include hmargin hKan hmove in
/-- When each family with robust boundary moves, fixed over the boundary, to trimmable members,
the robust families of the last member include locally in all families. -/
theorem isLocal_robustUnion_lastStage_ι :
    IsLocal (M.trimming.robustUnion (lastStage Y)).ι := by
  have hloc : M.trimming.IsLocalInParameter (lastStage Y) :=
    isLocalInParameter_stageTower isLocalInParameter_smallBase N
  refine Local.Trimming.isLocal_robustUnion_ι hKan hloc hmargin fun x hx ↦ ?_
  obtain ⟨Φ, hnat, hzero, hend, hfix⟩ := hmove x hx
  exact Local.Trimming.deforms_robustUnion_of_motion hloc hmargin x hx Φ hnat hzero hend hfix

include hY hmargin hKan hmove in
/-- **Excision for small boxes, by motions.** With margins and such motions `Y` includes locally
in all families. -/
theorem isLocal_ι_of_motions : IsLocal Y.ι :=
  isLocal_ι_of_robustUnion hY hmargin (isLocal_robustUnion_lastStage_ι hmargin hKan hmove)

end TangleGeneral.Excision.CutModel
