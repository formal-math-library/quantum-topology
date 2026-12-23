import Canon.TangleGeneral.Higher.Proofs.Cap.Step
import Canon.TangleGeneral.Higher.Proofs.Cap.Unmarked
import Canon.TangleGeneral.Higher.Proofs.Cap.Window
import Canon.TangleGeneral.Higher.Proofs.Charts.Centre

/-!
# The new families of the step of the caps are families of bowls

In a new family of the centred step of one lowest horizontal point the centres move smoothly, the
last coordinate is least at them, no other point is horizontal and, as the marks lie in the first
step, the Hessians at them are positive.

## Main results

* `TangleGeneral.Higher.isSmooth_of_hasPositiveHessians`: such centres move smoothly.
* `TangleGeneral.Higher.hasPositiveHessians_centre`: the Hessians at the centres are positive.
* `TangleGeneral.Higher.isBowlFamily_centre`: the new families are families of bowls.
-/

open CategoryTheory Simplicial Opposite Set Filter Metric Canon.Bordism CobordismGeneral HigherBord
  HigherTangle
open TangleGeneral.Continuous (Plane markedTangles markProj simplexMembers mem_union_stableTuple
  label_simplexMembers_of_mem isFamily_markedCutModel_iff isMarkedFamily_iff
  isTangFamily_simplexMembers markedCutModel)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Generation (IsHorizontalIn IsExtremumIn newPart)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

/-- **Horizontal centres with positive Hessians move smoothly** when no other point is
horizontal. -/
theorem isSmooth_of_hasPositiveHessians {n d l : ℕ} {K : Fin (d + 1) → ℕ}
    {σ : PBordSimplex 0 n (d + 1) K l} {c : ExtSimplex l → Fin (d + 1) → ℝ}
    (hH : HasPositiveHessians σ c)
    (hh : ∀ s, ∀ v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), c s, s), v.2 (Fin.last d) = 0)
    (hone : ∀ x ∈ σ.M, (∀ v ∈ verticalSpace σ.M x, v.2 (Fin.last d) = 0) → x.2.1 = c x.2.2)
    (i : Fin (d + 1)) : ExtSimplex.IsSmooth fun s ↦ c s i := by
  suffices h : ExtSimplex.IsSmooth fun s ↦ ((0 : Fin 0 → ℝ), c s) by
    obtain ⟨G, hG, hGc⟩ := h
    exact ⟨fun w ↦ (G w).2 i,
      (contDiff_apply ℝ ℝ i).comp (contDiff_snd.comp hG),
      fun s ↦ by simp [hGc s]⟩
  refine isSmooth_centre (M := σ.M) (i := Fin.last d) _
    (fun x hx hv ↦ Prod.ext (Subsingleton.elim _ _) (hone x hx hv)) fun s ↦ ?_
  obtain ⟨q, δ, ε, g, hg, hpos⟩ := hH s
  have h₀ : chartSlope g (Fin.last d) (q (0, c s), s.1) = 0 := by
    refine (hg.horizontal_iff finrank_euclideanSpace_fin (mem_ball_self hg.pos) _).1 ?_
    rw [hg.apply_centre]
    exact hh s
  obtain ⟨-, η, p, -, hη, hp, -, hsec, -⟩ := hg.exists_horizontalSection
    finrank_euclideanSpace_fin h₀ fun w w' e ↦ by
      by_contra hne
      have hz := hpos (w - w') (sub_ne_zero.2 hne)
      have he := DFunLike.congr_fun e (w - w')
      rw [show ((w - w', 0) : EuclideanSpace ℝ (Fin n) × (Fin (l + 1) → ℝ)) = (w, 0) - (w', 0) by
        simp, map_sub (fderiv ℝ _ _), sub_apply] at hz
      exact lt_irrefl _ (hz.trans_eq (sub_eq_zero.2 he))
  exact ⟨η, p, hη, hp, hsec⟩

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {m : SimplexCategoryᵒᵖ}
  (z : (newPart (isCentredStep_oneMinimumSub π).mem_of_simplicial J : SSet.{0}).obj m)

/-- A new family of the step as labelled tangles. -/
def capFamily : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
    (fun i ↦ (J.unop i).len) m.unop.len :=
  z.1

/-- The centres of a new family of the step. -/
def capCentre : ExtSimplex m.unop.len → Fin (k + (n + 1)) → ℝ :=
  (isCentredStep_oneMinimumSub π).centre z

/-- **The Hessians at the centres are positive.** -/
theorem hasPositiveHessians_centre :
    HasPositiveHessians (d := k + n) (capFamily z).toPBordSimplex (capCentre (J := J) z) := by
  intro s
  let σ : PBordSimplex 0 (n + 1) (k + (n + 1)) (fun i ↦ (J.unop i).len) m.unop.len :=
    (capFamily z).toPBordSimplex
  have hp := (isCentredStep_oneMinimumSub π).isPoint_centre z s
  let x : Total 0 (k + (n + 1)) m.unop.len := ((0 : Fin 0 → ℝ), capCentre z s, s)
  have hx : x ∈ σ.M := hp.1
  obtain ⟨q, δ, ε, g, hc⟩ := exists_euclideanChart σ hx
  let U := (simplexMembers (capFamily z) s).base.union
  have hU : ∀ y', ((0 : Fin 0 → ℝ), y', x.2.2) ∈ σ.M → ((0 : ℕ → ℝ), y') ∈ U :=
    fun y' hy' ↦ mem_union_stableTuple.2 ⟨rfl, hy'⟩
  obtain ⟨w, hw⟩ : ∃ w, (simplexMembers (capFamily z) s).label
      ((0 : ℕ → ℝ), capCentre z s) = some w :=
    ⟨_, label_simplexMembers_of_mem (capFamily z) (hU _ hx)⟩
  have hgood := z.2.1.1 s _ w hw
  have hi : Fin.natAdd k (Fin.last n) = Fin.last (k + n) := Fin.ext rfl
  have hh : ∀ v ∈ verticalSpace σ.M x, v.2 (Fin.natAdd k (Fin.last n)) = 0 := hi.symm ▸ hp.2
  have hV : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 :=
    finrank_euclideanSpace_fin
  obtain ⟨f, -, hfi, hfV, hQ⟩ := hc.exists_data_of_hasFrameData hV hh hx hU hgood
  rcases (CriticalData.isInFiltration_succ _).1 hQ with ⟨i, hi0, hM⟩ | ⟨i, hi0, -⟩
  swap
  · exact absurd hi0 (Nat.not_lt_zero i)
  obtain rfl : i = 0 := Nat.le_zero.1 hi0
  refine ⟨q, δ, ε, g, hc, fun v hv ↦ ?_⟩
  have hinj := hc.injective_frameCoord hV hfi hfV
  obtain ⟨u, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
    (f := (frameCoord q f).toLinearMap)).1 hinj v
  have hpos := (isMorse_zero_iff _ (fun w ↦ (hessian_criticalData_zero _ _ w).1)
    fun w ↦ (hessian_criticalData_zero _ _ w).2).1 hM u fun e ↦ hv (by simp [e])
  rw [hc.hessian_frameChartAt, hi] at hpos
  exact hpos

/-- **The new families of the step are families of bowls.** -/
theorem isBowlFamily_centre :
    IsBowlFamily (d := k + n) (capFamily z).toPBordSimplex (capCentre (J := J) z) := by
  have h := isCentredStep_oneMinimumSub π
  have hone : ∀ x ∈ (capFamily z).M,
      (∀ v ∈ verticalSpace (capFamily z).M x, v.2 (Fin.last (k + n)) = 0) →
        x.2.1 = capCentre z x.2.2 := fun x hx hv ↦ by
    have hx0 : x = ((0 : Fin 0 → ℝ), x.2.1, x.2.2) := Prod.ext (Subsingleton.elim _ _) rfl
    exact (h.isPoint_iff_centre z _ _).1 ⟨hx0 ▸ hx, hx0 ▸ hv⟩
  refine ⟨isSmooth_of_hasPositiveHessians (d := k + n) (hasPositiveHessians_centre z)
    (fun s ↦ (h.isPoint_centre z s).2) hone, fun s ↦ (h.isPoint_centre z s).1,
    fun x hx ↦ ?_, hone⟩
  have hfam : (markedCutModel (filtrationCondition k n 1) π).IsFamily
      (simplexMembers (capFamily z)) :=
    isFamily_markedCutModel_iff.2
      (isMarkedFamily_iff.2 ⟨isTangFamily_simplexMembers (capFamily z), z.2.1.1⟩)
  have hext := isExtremumIn_one_of_step_one hfam
    ((isHorizontalIn_simplexMembers_iff z.1).2 (h.isPoint_centre z x.2.2))
  have hmem : ((0 : ℕ → ℝ), x.2.1) ∈
      ((simplexMembers (capFamily z) x.2.2).base : FamilyMember (k + n + 1) 1 _).part 0 :=
    (mem_part_stableTuple_iff (capFamily z).toPBordSimplex x.2.2).2 ⟨rfl, by
      rwa [show ((0 : Fin 0 → ℝ), x.2.1, x.2.2) = x from Prod.ext (Subsingleton.elim _ _) rfl]⟩
  simpa [Generation.timeHeight, capCentre] using (z.2.1.2 x.2.2 _ hext _ hmem).2

end TangleGeneral.Higher
