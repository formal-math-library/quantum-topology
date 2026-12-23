import Canon.TangleGeneral.Generation.Proofs.StepLocal.Clopen
import Canon.TangleGeneral.Higher.Proofs.Cap.StableMinima
import Canon.TangleGeneral.Higher.Proofs.Models.OpenTransfer
import Canon.TangleGeneral.Higher.Proofs.StepLocal.MarkedOneMinimum

/-!
# One lowest new point is local in the first step

Among the marked tangles of the first step of the filtration by the index, those each member of
which has no horizontal point or one, lowest on the whole member, form a class.  The height has
stable extrema in this step, so having one extremum is open and closed along continuous families,
and the locality of the continuous families with one minimum makes this class local in the step.

## Main definitions

* `TangleGeneral.Higher.oneMinimumSub π`: the class.

## Main results

* `TangleGeneral.Higher.isLocal_oneMinimumSub_le`: it includes locally in the first step.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Continuous TangleGeneral.Excision.CutModel
open TangleGeneral.Generation (HasOneExtremum)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub IsLocal)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}

variable (π) in
/-- **One lowest new point:** marked tangles of the first step in each member of which an
extremum of sign `1` is the only horizontal point and least. -/
def oneMinimumSub : Sub (markedTangles π (Mark k n)) :=
  Sub.ofMem
    (fun {_ _} σ ↦ (markedSub (filtrationCondition k n 1) π).Mem σ ∧
      ∀ s, HasOneExtremum (k := k + n) 1
        (simplexMembers (σ : LabelledSimplex _ _ _) s).base)
    (fun {d _ _} f σ h ↦ ⟨Sub.mem_map _ f h.1, fun s ↦ by
      let σ' : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
        (fun i ↦ (d.unop i).len) _ := σ
      show HasOneExtremum (k := k + n) 1 (simplexMembers (σ'.spatial f.unop.toOrderHom) s).base
      rw [congrFun (simplexMembers_spatial f.unop.toOrderHom σ') s]
      exact h.2 _⟩)
    fun {d _} a {_} σ h ↦ ⟨Sub.mem_app _ a h.1, fun s ↦ by
      let σ' : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
        (fun i ↦ (d.unop i).len) _ := σ
      show HasOneExtremum (k := k + n) 1
        (simplexMembers (σ'.reindex fun i ↦ (a.unop i).toOrderHom) s).base
      rw [congrFun (simplexMembers_reindex (fun i ↦ (a.unop i).toOrderHom) σ') s]
      exact (h.2 s).regrid _ _⟩

/-- It lies in the first step. -/
theorem oneMinimumSub_le : oneMinimumSub π ≤ markedSub (filtrationCondition k n 1) π :=
  fun _ _ _ h ↦ h.1

/-- **One lowest new point is local in the first step.** -/
theorem isLocal_oneMinimumSub_le (π : C(X, Plane k (n + 1))) :
    IsLocal (Sub.homOfLE (oneMinimumSub_le (π := π))) := by
  have hM : (markedCutModel (filtrationCondition k n 1) π :
      Excision.CutModel (n + 1) (k + n + 1)).HasStableExtrema := hasStableExtrema_step_one π
  have hG : (filtrationCondition k n 1).IsOpenCondition :=
    isOpenCondition_filtrationCondition k n 1
  exact isLocal_homOfLE_markedSub_of_restrict hG
    (fun _ μ ↦ HasOneExtremum (k := k + n) 1 μ.base) oneMinimumSub_le
    (fun _ hσ ↦ and_iff_right hσ) (fun _ ↦ Iff.rfl)
    (fun _ ↦ isWeakEquivalence_restrictPointwise
      (fun hv ↦ hM.isClopen_hasOneExtremum hv (Or.inl rfl)) fun _ _ h ↦ h)
    (isLocal_oneExtremumSub_markedCutModel hG hM (Or.inl rfl))

end TangleGeneral.Higher
