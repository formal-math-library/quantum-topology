import Canon.TangleGeneral.Higher.Proofs.Cap.Horizontal
import Canon.TangleGeneral.Higher.Proofs.Charts.Marked
import Canon.TangleGeneral.Higher.Proofs.Models.Forget
import Canon.TangleGeneral.Slices.Proofs.Setting

/-!
# The bottom of the filtration is the tangles without critical points

A family is without critical points of the last time exactly when no vertical space is horizontal
for it, and a point is horizontal exactly when some orthonormal frame has a critical chart.  So
the marked tangles of step zero are those over the tangles without critical points.

## Main results

* `TangleGeneral.Higher.isRegular_iff_forall_not_horizontal`: regular families.
* `TangleGeneral.Higher.hasFrameData_of_not_horizontal`: every class holds off horizontal points.
* `TangleGeneral.Higher.markedSub_filtrationCondition_zero`,
  `markedSub_filtrationCondition_zero_baseMap`: the bottom of the filtration.
-/

open CategoryTheory Set Filter Canon.Bordism HigherBord HigherTangle CobordismGeneral
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {r k n l : ℕ} {K : Fin (k + (n + 1)) → ℕ}

/-- A family has no critical point of the last time exactly when no vertical space is horizontal
for it. -/
theorem isRegular_iff_forall_not_horizontal
    (σ : PBordSimplex r (n + 1) (k + (n + 1)) K l) :
    Slices.IsRegular σ ↔
      ∀ x ∈ σ.M, ¬ ∀ v ∈ verticalSpace σ.M x, v.2 (Fin.last (k + n)) = 0 := by
  refine forall₂_congr fun x hx ↦ ?_
  have hx' : x.toAmbient ∈ Total.toAmbient '' σ.M := ⟨x, hx, rfl⟩
  obtain ⟨hF, hsub⟩ := (isSubmersiveOnAt_iff_map_tangentSpace hx').1 (σ.submersion x hx)
  rw [isSubmersiveOnAt_iff_map_tangentSpace hx']
  constructor
  · rintro ⟨-, hmap⟩ hh
    obtain ⟨e, he, hew⟩ := hmap.ge (show ((fun _ ↦ 1, 0) : _ × (Fin (l + 1) → ℝ)) ∈
      Submodule.prod ⊤ (simplexDirection l) from ⟨trivial, zero_mem _⟩)
    have h2 : e.2.2 = 0 := congrArg Prod.snd hew
    have h1 : e.2.1 (Fin.last (k + n)) = 1 :=
      congrFun (congrArg Prod.fst hew) ⟨Fin.last (k + n), le_rfl⟩
    have hv : (e.1, e.2.1) ∈ verticalSpace σ.M x := by
      change ((e.1, e.2.1, 0) : HigherBord.Ambient r (k + (n + 1)) l) ∈ tangentSpace _ _
      rw [← h2]
      exact he
    exact one_ne_zero (h1.symm.trans (hh _ hv))
  · intro hh
    push Not at hh
    obtain ⟨u, hu, hu0⟩ := hh
    refine ⟨hF, le_antisymm ?_ fun w hw ↦ ?_⟩
    · rintro _ ⟨e, he, rfl⟩
      exact ⟨trivial, hsub.le ⟨e, he, rfl⟩⟩
    · obtain ⟨e, he, hew⟩ := hsub.ge hw.2
      refine ⟨e + ((w.1 ⟨Fin.last (k + n), le_rfl⟩ - e.2.1 (Fin.last (k + n))) /
        u.2 (Fin.last (k + n))) • ((u.1, u.2, 0) : HigherBord.Ambient r (k + (n + 1)) l),
        Submodule.add_mem _ he (Submodule.smul_mem _ _ hu),
        Prod.ext (funext fun ⟨j, hj⟩ ↦ ?_) ?_⟩
      · obtain rfl : j = Fin.last (k + n) := le_antisymm (Fin.le_last j) hj
        change e.2.1 _ + _ / _ * u.2 _ = _
        rw [div_mul_cancel₀ _ hu0]
        ring
      · change e.2.2 + _ • 0 = w.2
        rw [smul_zero, add_zero]
        exact hew

variable {X : Type} [TopologicalSpace X] {π : C(X, Continuous.Plane k (n + 1))}

/-- **At a point which is not horizontal every class of data holds**, for any value. -/
theorem hasFrameData_of_not_horizontal
    (σ : Labels.LabelledSimplex (r := 0) (e := k) (n := n + 1)
      (Labels.pathStart (Continuous.markProj π (Mark k n))) K l) {s : ExtSimplex l}
    {e : Canon.Bordism.Ambient (k + (n + 1))}
    (he : e ∈ (Continuous.simplexMembers σ s).base.union)
    (hh : ¬ ∀ v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), e.2, s), v.2 (Fin.last (k + n)) = 0)
    (Q : CriticalData (n + 1) → Prop) (w : Mark k n) :
    HasFrameData Q (Continuous.simplexMembers σ s).base.union e w := by
  intro f hf c hc hcrit
  have hU : ∀ e ∈ (Continuous.simplexMembers σ s).base.union,
      e.1 = 0 ∧ ((0 : Fin 0 → ℝ), e.2, s) ∈ σ.M := fun e he ↦ by
    obtain ⟨h₁, h₂⟩ := Continuous.mem_union_stableTuple.1 he
    refine ⟨h₁, (iff_of_eq ?_).1 h₂⟩
    exact congrArg (fun a : Fin 0 → ℝ ↦ ((a, e.2, s) : Total 0 (k + (n + 1)) l) ∈ σ.M)
      (Subsingleton.elim _ 0)
  obtain ⟨he0, hx⟩ := hU e he
  let x : Total 0 (k + (n + 1)) l := ((0 : Fin 0 → ℝ), e.2, s)
  refine absurd (fun v hv ↦ ?_) hh
  rw [show e = (0, e.2) from Prod.ext he0 rfl] at hc
  have hvert := coordVector_mem_verticalSpace (x := x) hU hc
  have hindep : LinearIndependent ℝ fun i ↦ ((0 : Fin 0 → ℝ), coordVector (k := k) (f i)) := by
    refine LinearIndependent.of_comp (framePoint k n).toLinearMap ?_
    convert hf.linearIndependent using 1
    exact funext fun i ↦ framePoint_coordVector (hf.eq_zero i)
  have hspan : verticalSpace σ.M x =
      Submodule.span ℝ (range fun i ↦ ((0 : Fin 0 → ℝ), coordVector (k := k) (f i))) :=
    (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 hvert)) (by
      rw [finrank_span_eq_card hindep, Fintype.card_fin,
        σ.toPBordSimplex.finrank_verticalSpace hx])).symm
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hspan ▸ hv)
  have hlast : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 a = 0 := by simp [hcrit]
  rw [fderiv_apply (hc.contDiffAt_snd.differentiableAt (by simp)) (Fin.last n)] at hlast
  simpa [hc.fderiv_snd, Prod.snd_sum, Finset.sum_apply, coordVector_eq_append,
    ← Fin.natAdd_last, Fin.append_right] using hlast

/-- **The bottom of the filtration:** all values of a marked tangle are good for the step zero
exactly when no vertical space is horizontal. -/
theorem isMarkedAt_filtrationCondition_zero_iff
    (σ : Labels.LabelledSimplex (r := 0) (e := k) (n := n + 1)
      (Labels.pathStart (Continuous.markProj π (Mark k n))) K l) :
    (∀ s, Continuous.IsMarkedAt (filtrationCondition k n 0) (Continuous.simplexMembers σ s)) ↔
      ∀ x ∈ σ.M, ¬ ∀ v ∈ verticalSpace σ.M x, v.2 (Fin.last (k + n)) = 0 := by
  have hU : ∀ (e : Canon.Bordism.Ambient (k + (n + 1))) s,
      e ∈ (Continuous.simplexMembers σ s).base.union ↔
        e.1 = 0 ∧ ((0 : Fin 0 → ℝ), e.2, s) ∈ σ.M := fun e s ↦ by
    refine Continuous.mem_union_stableTuple.trans (and_congr_right fun _ ↦ iff_of_eq ?_)
    exact congrArg (fun a : Fin 0 → ℝ ↦ ((a, e.2, s) : Total 0 (k + (n + 1)) l) ∈ σ.M)
      (Subsingleton.elim _ 0)
  constructor
  · intro h x hx hh
    obtain ⟨x₀, y, s⟩ := x
    obtain rfl : x₀ = 0 := Subsingleton.elim _ _
    let x : Total 0 (k + (n + 1)) l := ((0 : Fin 0 → ℝ), y, s)
    obtain ⟨z, hz⟩ : ∃ z, (Continuous.simplexMembers σ s).label (0, y) = some z :=
      ⟨_, Continuous.label_simplexMembers_of_mem σ ((hU (0, y) s).2 ⟨rfl, hx⟩)⟩
    obtain ⟨f, hf, hfi, hfW⟩ :=
      exists_isOrthoFrame z.1.1.2.2.1 (finrank_verticalCoords σ.toPBordSimplex hx)
    have hvert : ∀ i, ((0 : Fin 0 → ℝ), coordVector (f i)) ∈ verticalSpace σ.M x := fun i ↦ by
      obtain ⟨p, hp, hpi⟩ := hfW i
      rwa [← show p = ((0 : Fin 0 → ℝ), coordVector (f i)) from
        Prod.ext (Subsingleton.elim _ _) hpi]
    let V := verticalSpace σ.M x
    obtain ⟨q₀, hq₀⟩ := LinearMap.exists_leftInverse_of_injective V.subtype V.ker_subtype
    have hid : q₀.toContinuousLinearMap.toLinearMap.domRestrict V = LinearMap.id :=
      LinearMap.ext fun v ↦ DFunLike.congr_fun hq₀ v
    obtain ⟨δ, ε, g, hg⟩ := exists_isSheetChart σ.toPBordSimplex hx q₀.toContinuousLinearMap
      (hid ▸ Function.bijective_id)
    have hG := σ.toPBordSimplex.finrank_verticalSpace hx
    exact CriticalData.not_isInFiltration_zero _ <| h s _ z hz f hf _
      (hg.isFrameChart hG (fun y' hy' ↦ (hU (0, y') s).2 ⟨rfl, hy'⟩) hfi hvert)
      (hg.fderiv_frameChartAt_zero (hg.chartSlope_centre hG (by simpa using hh)))
  · exact fun h s e z hz ↦ by
      have he : e ∈ (Continuous.simplexMembers σ s).base.union :=
        by_contra fun he ↦ by simp [Continuous.label_simplexMembers_of_notMem σ he] at hz
      exact hasFrameData_of_not_horizontal σ he (h _ ((hU e s).1 he).2) _ _

/-- **The tangles of step zero** are those without horizontal points. -/
theorem markedSub_filtrationCondition_zero (π : C(X, Continuous.Plane k (n + 1))) :
    Continuous.markedSub (filtrationCondition k n 0) π =
      (horizontalMarking (Labels.pathStart (Continuous.markProj π (Mark k n)))).unmarked :=
  Local.Sub.ext fun σ ↦ (isMarkedAt_filtrationCondition_zero_iff σ).trans
    (mem_unmarked_horizontalMarking_iff σ).symm

/-- **Over the base plane** they are those over the tangles without critical points. -/
theorem markedSub_filtrationCondition_zero_baseMap :
    Continuous.markedSub (filtrationCondition k n 0) (Labels.baseMap 0 k (n + 1)) =
      Local.Sub.preimage (Continuous.forgetMarks k (n + 1) (Mark k n)) (Slices.regularSub 0 k n) :=
  Local.Sub.ext fun σ ↦ (isMarkedAt_filtrationCondition_zero_iff σ).trans
    (isRegular_iff_forall_not_horizontal (Labels.LabelledSimplex.toPBordSimplex σ)).symm

end TangleGeneral.Higher
