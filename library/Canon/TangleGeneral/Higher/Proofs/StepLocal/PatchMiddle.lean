import Canon.TangleGeneral.Higher.Proofs.Classes.Middle
import Canon.TangleGeneral.Higher.Proofs.StepLocal.PatchExistence
import Canon.TangleGeneral.Higher.Proofs.StepLocal.PatchMember

/-!
# Old or patched members are local in the middle of a step

In an open class inside the middle of a step of index `j` in which, below the top index, the data
are those of before the step or positive where the rows are stationary, a member has an aligned
Morse patch near each of its new points.  So the families all whose members are old or patched
include locally in all marked families of the class, and so do their robust families.

## Main results

* `TangleGeneral.Higher.exists_patch_of_middle`: patches near the new points.
* `TangleGeneral.Higher.isLocal_robustUnion_oldOrPatchedSub_middle`: the locality.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord CobordismGeneral
open CobordismGeneral.Generation (rowDir)
open TangleGeneral.Continuous
open TangleGeneral.Local (IsLocal)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n j : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {G : MarkCondition k (n + 1) (Mark k n)}
  (hmid : ∀ {U e w}, G.Good U e w → (middleCondition k n j).Good U e w)
  (hrows : j ≤ n → ∀ {U e w}, G.Good U e w →
    HasFrameData (fun J : CriticalData (n + 1) ↦ J.IsInFiltration j ∨
      ∀ u, u ≠ 0 → (∀ i : Fin j, J.slope u (rowDir i) = 0) → 0 < J.hessian u u) U e w)
include hmid hrows

/-- **Patches near the new points** of the middle of a step. -/
theorem exists_patch_of_middle {K : Fin (k + (n + 1)) → ℕ} {l : ℕ}
    (v : ((markedCutModel G π).level K) _⦋l⦌) (s) (y : Fin (k + (n + 1)) → ℝ)
    (hy : ((0 : ℕ → ℝ), y) ∈ (v.1 s).base.part 0)
    (hnew : IsNewPointIn (filtrationCondition k n j) (v.1 s) (0, y)) :
    ∃ O, IsOpen O ∧ y ∈ O ∧ HasMorsePatchOn j (timesOfMember (v.1 s).base ∩ O) univ := by
  obtain ⟨z, hz, hbad⟩ := hnew
  have hgood : G.Good (v.1 s).base.union (0, y) z.1.1.2 := v.2.2 s _ z hz
  have hv : IsTangFamily v.1 := v.2.1
  have hpart : (v.1 s).base.union = (v.1 s).base.part 0 := by
    refine Subset.antisymm (fun e he ↦ ?_) (subset_iUnion (v.1 s).base.part 0)
    obtain ⟨β, hβ⟩ := mem_iUnion.1 he
    rwa [Subsingleton.elim 0 β]
  rw [hpart] at hgood hbad
  obtain ⟨O, hO, hyO, hp⟩ := exists_hasMorsePatchOn hv.isMemberFamily
    (fun q e he ↦ hv.fst_eq_zero q e (mem_iUnion.2 ⟨0, he⟩)) hy (hmid hgood) hbad
    fun hj ↦ hrows hj hgood
  exact ⟨O, hO, hyO, hp univ⟩

/-- **Old or patched members are local**, also patched only near the centres of their outer
intervals. -/
theorem isLocal_robustUnion_oldOrPatchedSub_middle (hG : G.IsOpenCondition) :
    IsLocal ((markedCutModel G π).trimming.robustUnion
      (oldOrPatchedSub π G (filtrationCondition k n j) j)).ι :=
  isLocal_robustUnion_oldOrPatchedSub hG (isOpenCondition_filtrationCondition k n j)
    (exists_patch_of_middle hmid hrows)

end TangleGeneral.Higher
