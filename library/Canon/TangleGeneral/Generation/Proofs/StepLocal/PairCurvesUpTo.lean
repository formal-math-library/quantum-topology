import Canon.TangleGeneral.Generation.Proofs.StepLocal.BirthsNear
import Canon.TangleGeneral.Generation.Proofs.StepLocal.MemberPoints
import Canon.TangleGeneral.Generation.Proofs.StepLocal.ModelDiagram
import Canon.TangleGeneral.Generation.Proofs.StepLocal.PairUpTo
import Canon.TangleGeneral.Generation.Proofs.StepLocal.SmoothTrim
import Canon.TangleGeneral.Local.Proofs.Closure
import Canon.TangleGeneral.Smoothing.Proofs.FramedModels

/-!
# The curves with extrema or the form of a pair, up to trimming

Consider the marked curves with framed heights whose members all have only extrema or are all
pair members up to trimming.  Trimming by rates between one half and one keeps these curves and
the curves with only extrema or the form of a pair, and halving sends the former into the latter:
hence the latter include locally in the former.

## Main results

* `TangleGeneral.Generation.isPairValued_simplexMembers_iff`: pair members of a marked family.
* `TangleGeneral.Generation.isLocal_pairCurves_le_upTo`: the inclusion is local.
-/

open CategoryTheory Opposite Simplicial Set HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Excision (regridMember trimLo trimHi timesInside)
open TangleGeneral.Labels (baseMap regridLabels)
open TangleGeneral.Local (Sub IsLocal)

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ} (σ : MarkedSimplex kk l) (s : ExtSimplex l)

/-- The points of a member in the model of labelled members. -/
theorem memberSlice_simplexMembers :
    memberSlice (simplexMembers (n := 1) σ.toLabelled s).base = memberSet σ s :=
  Set.ext fun _ ↦ (mem_part_member_iff σ s).trans ⟨And.right, fun h ↦ ⟨rfl, h⟩⟩

/-- The values at the points of a member are its marks. -/
theorem markValue_simplexMembers {y : Fin (k + 1) → ℝ} (hy : y ∈ memberSet σ s) :
    markValue (simplexMembers (n := 1) σ.toLabelled s) (0, y) = some (memberMark σ s y) := by
  have hu : ((0 : ℕ → ℝ), y) ∈ (simplexMembers (n := 1) σ.toLabelled s).base.union :=
    (union_eq_part_zero (simplexMembers (n := 1) σ.toLabelled s).base).symm ▸
      mk_mem_part_member σ s hy
  refine (congrArg (Option.map fun z ↦ z.1.1.2)
    (label_simplexMembers_of_mem σ.toLabelled hu)).trans (congrArg some ?_)
  refine Eq.trans ?_ ((memberMark_of_mem hy).trans (markAt_eq_label σ hy)).symm
  exact congrArg (fun z ↦ z.1.1.2) (σ.toLabelled.label_congr
    (Prod.ext (congrArg (euclid 0 (k + 1)) (Prod.ext (Subsingleton.elim _ _) rfl)) rfl))

/-- **Pair members of a marked family are the members which are pair members with their
values.** -/
theorem isPairValued_simplexMembers_iff :
    IsPairValued (simplexMembers (n := 1) σ.toLabelled s).base
        (markValue (simplexMembers (n := 1) σ.toLabelled s)) ↔
      IsPairMember (fun i j ↦ (σ.I i).a j s) (fun i j ↦ (σ.I i).b j s) (memberSet σ s)
        (memberMark σ s) := by
  have he : EqOn (fun y ↦ (markValue (simplexMembers (n := 1) σ.toLabelled s) (0, y)).getD 0)
      (memberMark σ s) (memberSet σ s) := fun y hy ↦ by
    simp [markValue_simplexMembers σ s hy]
  change IsPairMember (fun i j ↦ (σ.I i).a j s) (fun i j ↦ (σ.I i).b j s)
    (memberSlice (simplexMembers (n := 1) σ.toLabelled s).base) _ ↔ _
  rw [memberSlice_simplexMembers]
  exact ⟨fun h ↦ h.congr he, fun h ↦ h.congr he.symm⟩

section Local

variable {k : ℕ} {A : Sub (Marked k)}
  (hA : ∀ {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (σ : MarkedSimplex (fun i ↦ (K.unop i).len) L.unop.len),
    A.Mem (K := K) (l := L) σ ↔ σ.HasPoints framedPoint ∧
      ((∀ s, IsMarkedAt (extremaCondition k) (simplexMembers (n := 1) σ.toLabelled s)) ∨
        ∀ s, IsPairUpTo (simplexMembers (n := 1) σ.toLabelled s).base
          (markValue (simplexMembers (n := 1) σ.toLabelled s))))

include hA

/-- The curves with only extrema or the form of a pair are among these curves. -/
theorem pairCurves_le_upTo : pairCurves k ≤ A := by
  intro K L σ h
  refine (hA σ).2 ⟨pairCurves_le_framedCurves k σ h, ((mem_pairCurves_iff σ).1 h).imp
    (fun hp ↦ (isMarkedFamily_iff.1 ((isReadBy_extremaCondition k σ).2 hp)).2) fun hp s ↦ ?_⟩
  exact ((isPairValued_simplexMembers_iff σ s).2 (hp s)).isPairUpTo
    (fun i j ↦ (σ.I i).lt j s) (fun i j j' h ↦ (σ.I i).a_mono j j' h s)
    fun i j j' h ↦ (σ.I i).b_mono j j' h s

/-- **The curves with only extrema or the form of a pair are local in those with only extrema or
pair members up to trimming.** -/
theorem isLocal_pairCurves_le_upTo : IsLocal (Sub.homOfLE (pairCurves_le_upTo hA)) := by
  refine Local.isLocal_of_levelwise fun K ↦ (HigherCat.Bridge.isWeakEquivalence_iff _).2
    (isWeakEquivalence_homOfLE_of_trim (fun L z hz ↦ pairCurves_le_upTo hA z hz) ?_ ?_ ?_)
  -- trimming keeps the members with framed height and those with only extrema
  all_goals intro L x r hr hr' hrs hx
  all_goals
    have ext : (∀ s, IsMarkedAt (extremaCondition k) (simplexMembers (n := 1) x.toLabelled s)) →
        ∀ s, IsMarkedAt (extremaCondition k)
          (simplexMembers (n := 1) (trimSimplex x r hr hr').toLabelled s) := fun h s ↦ by
      rw [simplexMembers_trimSimplex x r hr hr' (extremaCondition k)]
      exact (h s).regrid _ _
    have pt : ∀ hp : x.HasPoints extremumPoint,
        (trimSimplex x r hr hr').HasPoints extremumPoint := fun hp ↦
      (isReadBy_extremaCondition k _).1 (isMarkedFamily_iff.2 ⟨isTangFamily_simplexMembers _,
        ext (isMarkedFamily_iff.1 ((isReadBy_extremaCondition k x).2 hp)).2⟩)
    have int : ∀ s, (∀ i j, (simplexMembers (n := 1) x.toLabelled s).base.lo i j <
        (simplexMembers (n := 1) x.toLabelled s).base.hi i j) ∧
        (∀ i, Monotone ((simplexMembers (n := 1) x.toLabelled s).base.lo i)) ∧
        ∀ i, Monotone ((simplexMembers (n := 1) x.toLabelled s).base.hi i) := fun s ↦
      intervals_of_isMemberFamily (n := 1)
        (v := fun q ↦ (simplexMembers (n := 1) x.toLabelled q).base) ⟨_, rfl⟩ s
  · -- pair members stay pair members
    refine (mem_pairCurves_iff _).2 (((mem_pairCurves_iff x).1 hx).imp pt fun h s ↦ ?_)
    refine (isPairValued_simplexMembers_iff _ s).1 ?_
    rw [simplexMembers_trimSimplex x r hr hr' (framedCondition k)]
    exact (((isPairValued_simplexMembers_iff x s).2 (h s)).trim (int s).1 (int s).2.1 (int s).2.2
      (hr' s)).congr fun y hy ↦ markValue_trim hy
  · -- pair members up to trimming stay so
    obtain ⟨hf, h⟩ := (hA x).1 hx
    refine (hA _).2 ⟨(isReadBy_framedCondition k _).1 (isMarkedFamily_iff.2
      ⟨isTangFamily_simplexMembers _, fun s ↦ ?_⟩), h.imp ext fun h s ↦ ?_⟩
    · rw [simplexMembers_trimSimplex x r hr hr' (framedCondition k)]
      exact ((isMarkedFamily_iff.1 ((isReadBy_framedCondition k x).2 hf)).2 s).regrid _ _
    · rw [simplexMembers_trimSimplex x r hr hr' (framedCondition k)]
      exact ((h s).trim (int s).1 (int s).2.1 (int s).2.2 (hr' s)).congr
        fun y hy ↦ markValue_trim hy
  · -- halving makes them pair members
    refine (mem_pairCurves_iff _).2 (((hA x).1 hx).2.imp (fun he ↦ ?_) fun h s ↦ ?_)
    · exact (isReadBy_extremaCondition k _).1
        (isMarkedFamily_iff.2 ⟨isTangFamily_simplexMembers _, ext he⟩)
    · refine (isPairValued_simplexMembers_iff _ s).1 ?_
      rw [simplexMembers_trimSimplex x r hr hr' (framedCondition k)]
      exact ((h s).isPairValued_trim (int s).1 (int s).2.1 (int s).2.2
        ⟨(hr' s).1, (hrs s).le⟩).congr fun y hy ↦ markValue_trim hy

end Local

end TangleGeneral.Generation
