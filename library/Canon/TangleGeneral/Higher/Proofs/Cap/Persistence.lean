import Canon.TangleGeneral.Higher.Proofs.Cap.Centre
import Canon.TangleGeneral.Higher.Proofs.Charts.Data
import Canon.TangleGeneral.Higher.Proofs.Charts.Marked
import Canon.TangleGeneral.Higher.Proofs.Models

/-!
# The horizontal points of the first step persist

In marked tangles of the first step of the filtration by the index every horizontal point carries
the data of a Morse point of index zero, read in a frame of the tangent space which is orthonormal
for its mark.  Such points have a nondegenerate Hessian, so they move continuously with the
parameter and are isolated in their members.  So the classes of the first step with at most one
horizontal point in each member are centred steps over the families without horizontal points.

## Main results

* `TangleGeneral.Higher.exists_persistent_of_mem_markedSub`: persistence.
* `TangleGeneral.Higher.isCentredStep_of_le_markedSub`: the centred step.
-/

open CategoryTheory Simplicial Opposite Set Filter Metric Canon.Bordism CobordismGeneral HigherBord
  HigherTangle
open TangleGeneral.Continuous (Plane markedTangles markedSub markProj simplexMembers stableTuple
  mem_union_stableTuple label_simplexMembers_of_mem)
open TangleGeneral.Labels (LabelledSimplex Labelled pathStart)
open TangleGeneral.Local (Sub)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {m : SimplexCategoryᵒᵖ}

/-- **The horizontal points of marked tangles of the first step persist.** -/
theorem exists_persistent_of_mem_markedSub (z : ((markedTangles π (Mark k n)).obj J).obj m)
    (h : (markedSub (filtrationCondition k n 1) π).Mem z) {y : Fin (k + (n + 1)) → ℝ}
    {s : ExtSimplex m.unop.len}
    (hp : (horizontalMarking (pathStart (markProj π (Mark k n)))).IsPoint z y s) :
    ∃ p : ExtSimplex m.unop.len → Fin (k + (n + 1)) → ℝ, ContinuousAt p s ∧ p s = y ∧
      ∀ᶠ t in 𝓝 s, (horizontalMarking (pathStart (markProj π (Mark k n)))).IsPoint z (p t) t := by
  let z' : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) (fun i ↦ (J.unop i).len)
    m.unop.len := z
  let σ : PBordSimplex 0 (n + 1) (k + (n + 1)) (fun i ↦ (J.unop i).len) m.unop.len :=
    z'.toPBordSimplex
  let x : Total 0 (k + (n + 1)) m.unop.len := (0, y, s)
  have hx : x ∈ σ.M := hp.1
  have hV := σ.finrank_verticalSpace hx
  obtain ⟨π', hπ'⟩ := LinearMap.exists_leftInverse_of_injective (verticalSpace σ.M x).subtype
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hq : Function.Bijective
      ((LinearMap.toContinuousLinearMap π').toLinearMap.domRestrict (verticalSpace σ.M x)) := by
    rw [show (LinearMap.toContinuousLinearMap π').toLinearMap.domRestrict (verticalSpace σ.M x) =
      LinearMap.id from LinearMap.ext fun v ↦ LinearMap.congr_fun hπ' v]
    exact Function.bijective_id
  obtain ⟨δ, ε, g, hc⟩ := exists_isSheetChart σ hx _ hq
  set q := LinearMap.toContinuousLinearMap π'
  set U := (simplexMembers z' s).base.union
  have hU : ∀ y', ((0 : Fin 0 → ℝ), y', x.2.2) ∈ σ.M → ((0 : ℕ → ℝ), y') ∈ U :=
    fun y' hy' ↦ mem_union_stableTuple.2 ⟨rfl, hy'⟩
  obtain ⟨w, hw⟩ : ∃ w, (simplexMembers z' s).label ((0 : ℕ → ℝ), y) = some w :=
    ⟨_, label_simplexMembers_of_mem z' (hU y hx)⟩
  have hgood := h s _ w hw
  have hi : Fin.natAdd k (Fin.last n) = Fin.last (k + n) := Fin.ext rfl
  have hh : ∀ v ∈ verticalSpace σ.M x, v.2 (Fin.natAdd k (Fin.last n)) = 0 := hi.symm ▸ hp.2
  obtain ⟨f, -, hfi, hfV, hQ⟩ := hc.exists_data_of_hasFrameData hV hh hx hU hgood
  rcases (CriticalData.isInFiltration_succ _).1 hQ with ⟨i, hi0, hM⟩ | ⟨i, hi0, -⟩
  swap
  · exact absurd hi0 (Nat.not_lt_zero i)
  obtain ⟨-, η, p, -, hη, hsm, hpx, hsec, -⟩ := hc.exists_horizontalSection_of_data hV hfi hfV
    (hc.chartSlope_centre hV hh) fun _ hu ↦ hM.exists_hessian_ne_zero
      (Generation.isRegular_criticalData (hc.isFrameChart hV hU hfi hfV).contDiffAt_snd _) hu
  refine ⟨fun t ↦ (p t.1).2, ?_, congrArg Prod.snd hpx, ?_⟩
  · exact continuousAt_snd.comp ((hsm.continuousOn.continuousAt (ball_mem_nhds _ hη)).comp
      continuous_subtype_val.continuousAt)
  · filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (ball_mem_nhds s.1 hη)] with t ht
    obtain ⟨hM, hh⟩ := hsec t ht
    rw [show (p t.1).1 = 0 from Subsingleton.elim _ _] at hM hh
    exact ⟨hM, hi ▸ hh⟩

/-- **A class of the first step with at most one horizontal point in each member is a centred
step** over the families without horizontal points. -/
theorem isCentredStep_of_le_markedSub {W : Sub (markedTangles π (Mark k n))}
    (hW : W ≤ markedSub (filtrationCondition k n 1) π)
    (hle : (horizontalMarking (pathStart (markProj π (Mark k n)))).unmarked ≤ W)
    (hone : ∀ {J m} (z : ((markedTangles π (Mark k n)).obj J).obj m), W.Mem z → ∀ y y' s,
      (horizontalMarking (pathStart (markProj π (Mark k n)))).IsPoint z y s →
      (horizontalMarking (pathStart (markProj π (Mark k n)))).IsPoint z y' s → y = y') :
    IsCentredStep (horizontalMarking (pathStart (markProj π (Mark k n)))) W :=
  isCentredStep_of_atMostOne hle hone fun z hz _ _ hp ↦
    exists_persistent_of_mem_markedSub z (hW z hz) hp

end TangleGeneral.Higher
