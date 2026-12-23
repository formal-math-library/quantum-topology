import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.ChangedJet
import Canon.TangleGeneral.Higher.Proofs.Charts.Coordinates
import Canon.TangleGeneral.Higher.Proofs.Charts.Marked
import Canon.TangleGeneral.Higher.Proofs.Charts.Data
import Canon.TangleGeneral.Higher.Proofs.Classes.AttachedPoint
import Canon.TangleGeneral.Higher.Proofs.Members.CriticalPoints
import Canon.TangleGeneral.Higher.Proofs.Members.Horizontal

/-!
# The horizontal points of members with a constant mark

In a frame chart a critical point of the height is a point of the member over a critical point
along the plane, and the Hessian is the second differential there read by the chart.  So the
tangle of a member with a constant mark lies in a class of data when the data in these charts do,
and a critical origin in the box is a new point for a class which misses them.

## Main results

* `TangleGeneral.Higher.Member.exists_criticalData_member`: the data in a chart.
* `TangleGeneral.Higher.Member.tangle_constMark_mem_of_data`: membership in a class.
* `TangleGeneral.Higher.Member.tangle_constMark_not_good_of_data`,
  `tangle_constMark_notMem_of_data`: the origin as a new point.
-/

open CategoryTheory Opposite Set Filter Canon.Bordism HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Continuous
open TangleGeneral.Labels (baseMap)
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ}

variable {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}

/-- The coordinates of a combination of an orthonormal frame vanish only for zero. -/
theorem eq_zero_of_coordVector {w : Mark k n} (hf : IsOrthoFrame w.2.1 f) {u : Fin (n + 1) → ℝ}
    (h : ∑ i, u i • coordVector (k := k) (f i) = 0) : u = 0 := by
  refine funext (Fintype.linearIndependent_iff.1 hf.linearIndependent u ?_)
  have h' : ∑ i, u i • ((framePoint k n).comp (ContinuousLinearMap.inr ℝ (Fin 0 → ℝ)
      (Fin (k + (n + 1)) → ℝ))) (coordVector (k := k) (f i)) = 0 := by
    simp only [← map_smul, ← map_sum, h, map_zero]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at h'
  simpa only [framePoint_coordVector (hf.eq_zero _)] using h'

namespace Member

/-- **The data of a member at a critical point in a chart**: the point lies over a critical point
along the plane, the frame is horizontal there and the Hessian is the second differential. -/
theorem exists_criticalData_member (M : Member k n l) (s : ExtSimplex l)
    {S : Set (Canon.Bordism.Ambient (n + 1))} {x : Canon.Bordism.Ambient (n + 1)}
    {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
    {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)}
    (hS : ∀ y ∈ S, ∃ τ, coordVector (k := k) y = M.point (τ, s.1))
    {w : Mark k n} (hf : IsOrthoFrame w.2.1 f) (hc : IsFrameChart S x f c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0) (a : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∃ (τ₀ : Fin (n + 1) → ℝ) (L : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)),
      coordVector (k := k) x = M.point (τ₀, s.1) ∧ M.slope (τ₀, s.1) = 0 ∧
      (∀ u, ∑ i, u i • coordVector (k := k) (f i) = horizontalIncl k n (M.dir s.1 (L u))) ∧
      ∀ u v, (criticalData c a).hessian u v =
        fderiv ℝ (fderiv ℝ fun τ ↦ M.height (τ, s.1)) τ₀ (L u) (L v) := by
  set D := ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i).smulRight
    (coordVector (k := k) (f i)) with hD
  let y : (Fin (n + 1) → ℝ) → Fin (k + (n + 1)) → ℝ := fun ξ ↦ coordVector (k := k) (c ξ)
  let A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    (M.along s.1).comp (horizontal k n)
  let g : (Fin (n + 1) → ℝ) → ℝ := fun τ ↦ M.height (τ, s.1)
  let T : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun ξ ↦ A (y ξ)
  have hy : HasFDerivAt y D 0 := hasFDerivAt_coordVector hc
  have hT : HasFDerivAt T (A.comp D) 0 := A.hasFDerivAt.comp 0 hy
  have hT2 : ContDiffAt ℝ 2 T 0 :=
    (A.contDiff.contDiffAt.comp 0 (contDiffAt_coordVector hc)).of_le (WithTop.coe_le_coe.2 le_top)
  have hg : ContDiff ℝ ∞ g := M.smooth_height.comp (contDiff_id.prodMk contDiff_const)
  have hg2 : ContDiff ℝ 2 g := hg.of_le (WithTop.coe_le_coe.2 le_top)
  have hgs : ∀ τ, fderiv ℝ g τ = M.slope (τ, s.1) := fun τ ↦
    ((M.smooth_height.differentiable (by simp) _).hasFDerivAt.comp τ
      ((hasFDerivAt_id τ).prodMk (hasFDerivAt_const s.1 τ))).fderiv
  have hyM : ∀ᶠ ξ in 𝓝 0, y ξ = M.point (T ξ, s.1) := hc.eventually_mem.mono fun ξ hξ ↦ by
    obtain ⟨τ, hτ⟩ := hS _ hξ
    show y ξ = M.point (M.along s.1 (horizontal k n (y ξ)), s.1)
    rw [show y ξ = _ from hτ, M.along_point]
  have hDu : ∀ u, D u = horizontalIncl k n (M.dir s.1 (A (D u))) +
      M.slope (T 0, s.1) (A (D u)) • lastUnit k n := fun u ↦ by
    have hp : HasFDerivAt (fun ξ ↦ M.point (T ξ, s.1))
        ((fderiv ℝ M.point (T 0, s.1)).comp ((A.comp D).prod 0)) 0 :=
      HasFDerivAt.comp (g := M.point) 0
        ((M.smooth_point.differentiable (by simp) _).hasFDerivAt :
          HasFDerivAt M.point (fderiv ℝ M.point (T 0, s.1)) (T 0, s.1))
        (hT.prodMk (hasFDerivAt_const s.1 0))
    refine (DFunLike.congr_fun ((hy.congr_of_eventuallyEq
      (hyM.mono fun _ h ↦ h.symm)).unique hp) u).trans ?_
    simpa using DFunLike.congr_fun (M.fderiv_point_inl (T 0, s.1)) (A (D u))
  have hinj : Function.Injective (A.comp D).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun u hu ↦ eq_zero_of_coordVector hf ?_
    have h := hDu u
    rw [show A (D u) = 0 from hu] at h
    simpa [hD] using h
  let L := LinearEquiv.ofBijective _ ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  have hL : ∀ u, L u = A (D u) := fun _ ↦ rfl
  have hheight : (fun ξ ↦ (c ξ).2 (Fin.last n)) =ᶠ[𝓝 0] g ∘ T := hyM.mono fun ξ hξ ↦ by
    show (c ξ).2 (Fin.last n) = _
    rw [← coordVector_natAdd (k := k) (c ξ) (Fin.last n)]
    show y ξ (Fin.natAdd k (Fin.last n)) = _
    rw [show Fin.natAdd k (Fin.last n) = Fin.last (k + n) from Fin.ext rfl, hξ,
      show M.point (T ξ, s.1) (Fin.last (k + n)) = M.height (T ξ, s.1) from M.sheet_path_last _]
    rfl
  have hg₁ : fderiv ℝ g (T 0) = 0 := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    obtain ⟨u, rfl⟩ := L.surjective v
    have h := DFunLike.congr_fun hcrit u
    rw [hheight.fderiv_eq, fderiv_comp 0 (hg.differentiable (by simp) _) hT.differentiableAt,
      hT.fderiv] at h
    exact h
  have hslope : M.slope (T 0, s.1) = 0 := (hgs _).symm.trans hg₁
  refine ⟨T 0, L, ?_, hslope, fun u ↦ ?_, fun u v ↦ ?_⟩
  · rw [← hc.apply_zero]
    exact hyM.self_of_nhds
  · have h := hDu u
    rw [hslope, zero_apply, zero_smul, add_zero] at h
    rw [hL, ← h]
    simp [hD]
  · show fderiv ℝ (fun ξ ↦ fderiv ℝ (fun η ↦ (c η).2 (Fin.last n)) ξ v) 0 u = _
    have hev : (fun ξ ↦ fderiv ℝ (fun η ↦ (c η).2 (Fin.last n)) ξ v) =ᶠ[𝓝 0]
        fun ξ ↦ fderiv ℝ (g ∘ T) ξ v :=
      hheight.fderiv.mono fun ξ h ↦ congrArg (fun F : (Fin (n + 1) → ℝ) →L[ℝ] ℝ ↦ F v) h
    rw [hev.fderiv_eq, fderiv_clm_apply ((((hg2.contDiffAt.comp 0 hT2).fderiv_right (m := 1)
        (by norm_num))).differentiableAt (by simp)) (differentiableAt_const v)]
    simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
    rw [FramedFunctions.fderiv_fderiv_comp hg2.contDiffAt hT2, hT.fderiv, hg₁]
    simp [hL, g]

variable {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  {M : Member k n L.unop.len} {I : ∀ i, IntSimplex (d.unop i).len L.unop.len}
  (hI : M.sheet.IsPlaced I) (v : Mark k n) {Q : CriticalData (n + 1) → Prop}
  (hQ : IsScaleInvariant Q)

/-- **A member with a constant mark is in a class** when so are its data at all critical points
in the boxes. -/
theorem tangle_constMark_mem_of_data
    (h : ∀ (s : ExtSimplex L.unop.len) (S : Set (Canon.Bordism.Ambient (n + 1)))
      (x : Canon.Bordism.Ambient (n + 1)) (f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1))
      (c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)),
      (∀ y ∈ S, ∃ τ, coordVector (k := k) y = M.point (τ, s.1)) →
      (coordVector (k := k) x, s) ∈ boxFamily I → IsOrthoFrame v.2.1 f → IsFrameChart S x f c →
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 → Q (criticalData c (readLabels v f))) :
    (markedSub (classCondition k Q hQ) (baseMap 0 k (n + 1))).Mem
      (((constMark k (n + 1) v).app d).app L (M.sheet.tangle hI)) := by
  intro s e z hz f hf c hc hcrit
  have he := (isTangFamily_simplexMembers _).mem_union hz
  rw [label_simplexMembers_of_mem _ he] at hz
  have hval : z.1.1.2 = v := by
    rw [← Option.some_injective _ hz]
    rfl
  rw [hval] at hf ⊢
  refine h s _ _ f c ?_ ?_ hf hc hcrit
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨-, τ, hτ⟩ := (Sheet.mem_carrier_iff _).1 (mem_union_stableTuple.1 hq).2
    exact ⟨τ, (congrArg Prod.snd ((prependTimesEquiv k (n + 1)).symm_apply_apply q)).trans hτ⟩
  · rw [coordVector, ContinuousLinearEquiv.symm_apply_apply]
    exact ((Sheet.mem_carrier_iff _).1 (mem_union_stableTuple.1 he).2).1

/-- **A critical origin in the box has a value which is not good** in a class which misses its
data there. -/
theorem tangle_constMark_not_good_of_data (s : ExtSimplex L.unop.len)
    (h00 : M.slope (0, s.1) = 0) (hpt : M.point (0, s.1) = 0)
    (hbox : ((0 : Fin (k + (n + 1)) → ℝ), s) ∈ boxFamily I)
    (h : ∀ (S : Set (Canon.Bordism.Ambient (n + 1)))
      (x : Canon.Bordism.Ambient (n + 1)) (f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1))
      (c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)),
      (∀ y ∈ S, ∃ τ, coordVector (k := k) y = M.point (τ, s.1)) →
      IsOrthoFrame v.2.1 f → IsFrameChart S x f c →
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 → ¬ Q (criticalData c (readLabels v f))) :
    let ρ : Labels.LabelledSimplex (r := 0) (Labels.pathStart (markProj (baseMap 0 k (n + 1))
      (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len :=
      ((constMark k (n + 1) v).app d).app L (M.sheet.tangle hI)
    ∃ w, (simplexMembers ρ s).label ((0 : ℕ → ℝ), 0) = some w ∧
      ¬ (classCondition k Q hQ).Good (simplexMembers ρ s).base.union (0, 0) w.1.1.2 := by
  intro ρ
  have hx : (((0 : Fin 0 → ℝ), 0, s) : Total 0 (k + (n + 1)) L.unop.len) ∈
      (M.sheet.tangle hI).M := M.sheet.mem_carrier_iff.2 ⟨hbox, 0, hpt.symm⟩
  have hU : ∀ y', ((0 : Fin 0 → ℝ), y', s) ∈ (M.sheet.tangle hI).M →
      ((0 : ℕ → ℝ), y') ∈ (simplexMembers ρ s).base.union := fun y' hy ↦
    mem_union_stableTuple.2 ⟨rfl, hy⟩
  have he := hU 0 hx
  obtain ⟨w, hl⟩ : ∃ w, (simplexMembers ρ s).label ((0 : ℕ → ℝ), 0) = some w :=
    ⟨_, label_simplexMembers_of_mem ρ he⟩
  refine ⟨w, hl, fun hg ↦ ?_⟩
  have hval : w.1.1.2 = v := by
    rw [label_simplexMembers_of_mem ρ he] at hl
    rw [← Option.some_injective _ hl]
    rfl
  have hpath : M.sheet.path (0, s.1) = 0 := hpt
  have hh := (M.verticalSpace_horizontal_iff hI (τ := 0) (s := s) (by rwa [hpath])).2 h00
  rw [hpath] at hh
  obtain ⟨f, c, hf, hc, hcrit⟩ :=
    exists_critical_chart (M.sheet.tangle hI).toPBordSimplex hx hh v.2.1 hU
  rw [hval] at hg
  refine h _ _ f c ?_ hf hc hcrit (hg f hf c hc hcrit)
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨-, τ, hτ⟩ := (Sheet.mem_carrier_iff _).1 (mem_union_stableTuple.1 hq).2
  exact ⟨τ, (congrArg Prod.snd ((prependTimesEquiv k (n + 1)).symm_apply_apply q)).trans hτ⟩

/-- **A critical origin in the box is a new point**: with a constant mark the member is outside
every class which misses its data there. -/
theorem tangle_constMark_notMem_of_data (s : ExtSimplex L.unop.len)
    (h00 : M.slope (0, s.1) = 0) (hpt : M.point (0, s.1) = 0)
    (hbox : ((0 : Fin (k + (n + 1)) → ℝ), s) ∈ boxFamily I)
    (h : ∀ (S : Set (Canon.Bordism.Ambient (n + 1)))
      (x : Canon.Bordism.Ambient (n + 1)) (f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1))
      (c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)),
      (∀ y ∈ S, ∃ τ, coordVector (k := k) y = M.point (τ, s.1)) →
      IsOrthoFrame v.2.1 f → IsFrameChart S x f c →
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 → ¬ Q (criticalData c (readLabels v f))) :
    ¬ (markedSub (classCondition k Q hQ) (baseMap 0 k (n + 1))).Mem
      (((constMark k (n + 1) v).app d).app L (M.sheet.tangle hI)) := fun hmem ↦ by
  obtain ⟨w, hl, hg⟩ := tangle_constMark_not_good_of_data hI v hQ s h00 hpt hbox h
  exact hg (hmem s _ w hl)

end Member

end TangleGeneral.Higher
