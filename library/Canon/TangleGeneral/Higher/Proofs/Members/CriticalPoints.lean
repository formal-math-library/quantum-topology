import Canon.Lemmas.Tangle.Higher.VerticalFibre
import Canon.TangleGeneral.Higher.Proofs.Classes.AttachedPoint
import Canon.TangleGeneral.Higher.Proofs.Members.Horizontal
import Canon.TangleGeneral.Higher.Proofs.Members.MovingMarks
import Canon.TangleGeneral.Higher.Proofs.Models.Regular

/-!
# The marked tangles of members and the zeros of their slopes

A point of the tangle of a member is horizontal exactly when the slope vanishes there.  So with
any marks, also marks moving with the parameter, the tangle has no critical point exactly when the
slope has no zero in the box, and then it meets every class of data; at a zero in the box an
orthonormal frame has a chart in which the height is critical.

## Main results

* `TangleGeneral.Higher.exists_critical_chart`: the chart at a horizontal point.
* `TangleGeneral.Higher.Member.movingValue_mem_zero_iff`: **the members without critical points.**
* `TangleGeneral.Higher.Member.exists_data_of_good`: the data at a zero of the slope.
-/

open CategoryTheory Opposite Set Filter Canon.Bordism HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Continuous (constMark markedSub markedTangles simplexMembers
  mem_union_stableTuple movingValue)
open TangleGeneral.Labels (baseMap ofTang)
open scoped Topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ}

/-- **At a horizontal point an orthonormal frame has a chart in which the height is critical.** -/
theorem exists_critical_chart {K : Fin (k + (n + 1)) → ℕ}
    (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l) {y : Fin (k + (n + 1)) → ℝ} {s : ExtSimplex l}
    (hx : ((0 : Fin 0 → ℝ), y, s) ∈ σ.M)
    (hh : ∀ v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), y, s), v.2 (Fin.last (k + n)) = 0)
    (g : InnerProduct (k + (n + 1))) {U : Set (Canon.Bordism.Ambient (k + (n + 1)))}
    (hU : ∀ y', ((0 : Fin 0 → ℝ), y', s) ∈ σ.M → ((0 : ℕ → ℝ), y') ∈ U) :
    ∃ f c, IsOrthoFrame g f ∧ IsFrameChart (prependTimesEquiv k (n + 1) '' U)
      (prependTimesEquiv k (n + 1) (0, y)) f c ∧
        fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 := by
  let x : Total 0 (k + (n + 1)) l := ((0 : Fin 0 → ℝ), y, s)
  obtain ⟨f, hf, hfi, hfW⟩ := exists_isOrthoFrame g (finrank_verticalCoords σ (x := x) hx)
  have hvert : ∀ i, ((0 : Fin 0 → ℝ), coordVector (f i)) ∈ verticalSpace σ.M x := fun i ↦ by
    obtain ⟨p, hp, hpi⟩ := hfW i
    rwa [← show p = ((0 : Fin 0 → ℝ), coordVector (f i)) from
      Prod.ext (Subsingleton.elim _ _) hpi]
  let V := verticalSpace σ.M x
  obtain ⟨q₀, hq₀⟩ := LinearMap.exists_leftInverse_of_injective V.subtype V.ker_subtype
  have hid : q₀.toContinuousLinearMap.toLinearMap.domRestrict V = LinearMap.id :=
    LinearMap.ext fun v ↦ DFunLike.congr_fun hq₀ v
  obtain ⟨δ, ε, h, hg⟩ := exists_isSheetChart σ (x := x) hx q₀.toContinuousLinearMap
    (hid ▸ Function.bijective_id)
  have hG := σ.finrank_verticalSpace (x := x) hx
  exact ⟨f, _, hf, hg.isFrameChart hG hU hfi hvert,
    hg.fderiv_frameChartAt_zero (hg.chartSlope_centre hG (by simpa [x] using hh))⟩

namespace Member

section Point

variable (M : Member k n l) {kk : Fin (k + (n + 1)) → ℕ} {I : ∀ i, IntSimplex (kk i) l}
  (hI : M.sheet.IsPlaced I)

/-- The coordinates of a point of the sheets are those of the parameter. -/
theorem coord_path (τ : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    M.sheet.coord (M.sheet.path (τ, s.1), s.1) = τ :=
  M.sheet.coord_path τ s

/-- **A point of a member is horizontal exactly when the slope vanishes there.** -/
theorem verticalSpace_horizontal_iff {τ : Fin (n + 1) → ℝ} {s : ExtSimplex l}
    (hbox : (M.sheet.path (τ, s.1), s) ∈ boxFamily I) :
    (∀ v ∈ verticalSpace (M.sheet.tangle hI).M ((0 : Fin 0 → ℝ), M.sheet.path (τ, s.1), s),
      v.2 (Fin.last (k + n)) = 0) ↔ M.slope (τ, s.1) = 0 := by
  set x : Total 0 (k + (n + 1)) l := ((0 : Fin 0 → ℝ), M.sheet.path (τ, s.1), s)
  have hx : x ∈ (M.sheet.tangle hI).M := M.sheet.mem_carrier_iff.2 ⟨hbox, τ, rfl⟩
  have hc : M.sheet.coord (fun i ↦ euclid 0 (k + (n + 1)) ((0 : Fin 0 → ℝ),
      M.sheet.path (τ, s.1)) (Sum.inr i), s.1) = τ :=
    (congrArg (fun y ↦ M.sheet.coord (y, s.1)) (funext fun i ↦ rfl)).trans (M.coord_path τ s)
  have h := M.horizontal_iff hI ⟨(euclid 0 _ (x.1, x.2.1), s), euclid_mem_fibre hx⟩
  simp only [x, hc] at h
  rw [← h, (M.sheet.tangle hI).tangentSpace_fibre_eq hx]
  refine ⟨?_, fun hh v hv ↦ ?_⟩
  · rintro hh _ ⟨u, hu, rfl⟩
    exact hh u hu
  · exact hh _ ⟨v, hv, rfl⟩

end Point

variable {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  {M : Member k n L.unop.len} {I : ∀ i, IntSimplex (d.unop i).len L.unop.len}
  (hI : M.sheet.IsPlaced I) (g : C(ExtSimplex L.unop.len, Mark k n))

/-- **With any marks a member has no critical point exactly when the slope has no zero in the
box.** -/
theorem movingValue_mem_zero_iff :
    (markedSub (filtrationCondition k n 0) (baseMap 0 k (n + 1))).Mem (K := d) (l := L)
      (movingValue g (((ofTang 0 k (n + 1)).app d).app L (M.sheet.tangle hI))) ↔
      ∀ (τ : Fin (n + 1) → ℝ) (s : ExtSimplex L.unop.len),
        (M.sheet.path (τ, s.1), s) ∈ boxFamily I → M.slope (τ, s.1) ≠ 0 := by
  rw [markedSub_filtrationCondition_zero]
  refine (mem_unmarked_horizontalMarking_iff _).trans ?_
  refine ⟨fun h τ s hbox h0 ↦ h _ (M.sheet.mem_carrier_iff.2 ⟨hbox, τ, rfl⟩)
    ((M.verticalSpace_horizontal_iff hI hbox).2 h0), fun h x hx hh ↦ ?_⟩
  obtain ⟨x₀, y, s⟩ := x
  obtain rfl : x₀ = 0 := Subsingleton.elim _ _
  obtain ⟨hbox, τ, hτ⟩ := M.sheet.mem_carrier_iff.1 hx
  obtain rfl : y = M.sheet.path (τ, s.1) := hτ
  exact h τ s hbox ((M.verticalSpace_horizontal_iff hI hbox).1 hh)

omit g in
/-- With a constant mark this is the criterion for the tangles with that mark. -/
theorem constMark_mem_zero_iff (v : Mark k n) :
    (markedSub (filtrationCondition k n 0) (baseMap 0 k (n + 1))).Mem
      (((constMark k (n + 1) v).app d).app L (M.sheet.tangle hI)) ↔
      ∀ (τ : Fin (n + 1) → ℝ) (s : ExtSimplex L.unop.len),
        (M.sheet.path (τ, s.1), s) ∈ boxFamily I → M.slope (τ, s.1) ≠ 0 :=
  movingValue_mem_zero_iff hI (ContinuousMap.const _ v)

/-- Without critical points a member meets every class of data. -/
theorem movingValue_mem_of_slope_ne_zero (Q : CriticalData (n + 1) → Prop) (hQ : IsScaleInvariant Q)
    (h : ∀ (τ : Fin (n + 1) → ℝ) (s : ExtSimplex L.unop.len),
      (M.sheet.path (τ, s.1), s) ∈ boxFamily I → M.slope (τ, s.1) ≠ 0) :
    (markedSub (classCondition k Q hQ) (baseMap 0 k (n + 1))).Mem (K := d) (l := L)
      (movingValue g (((ofTang 0 k (n + 1)).app d).app L (M.sheet.tangle hI))) :=
  fun s e z hz f hf c hc hcrit ↦ absurd
    ((movingValue_mem_zero_iff hI g).2 h s e z hz f hf c hc hcrit)
    (CriticalData.not_isInFiltration_zero _)

/-- **The data at a zero of the slope**: where the values have data in a class, some chart at
the point has data of the class. -/
theorem exists_data_of_good (Q : CriticalData (n + 1) → Prop) {τ : Fin (n + 1) → ℝ}
    {s : ExtSimplex L.unop.len} (hbox : (M.sheet.path (τ, s.1), s) ∈ boxFamily I)
    (h0 : M.slope (τ, s.1) = 0)
    (h : ∀ z, (simplexMembers (movingValue g (((ofTang 0 k (n + 1)).app d).app L
          (M.sheet.tangle hI))) s).label ((0 : ℕ → ℝ), M.sheet.path (τ, s.1)) = some z →
      HasFrameData Q (simplexMembers (movingValue g (((ofTang 0 k (n + 1)).app d).app L
          (M.sheet.tangle hI))) s).base.union ((0 : ℕ → ℝ), M.sheet.path (τ, s.1)) z.1.1.2) :
    ∃ (w : Mark k n) (S : Set (Canon.Bordism.Ambient (n + 1))) (x : Canon.Bordism.Ambient (n + 1))
      (f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1))
      (c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)),
      w = g s ∧ (∀ y ∈ S, ∃ τ', coordVector (k := k) y = M.point (τ', s.1)) ∧
      coordVector (k := k) x = M.point (τ, s.1) ∧ IsOrthoFrame w.2.1 f ∧ IsFrameChart S x f c ∧
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 ∧ Q (criticalData c (readLabels w f)) := by
  let σ : Labels.LabelledSimplex (r := 0) (Labels.pathStart (Continuous.markProj
      (baseMap 0 k (n + 1)) (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len :=
    movingValue g (((ofTang 0 k (n + 1)).app d).app L (M.sheet.tangle hI))
  have hx : ((0 : Fin 0 → ℝ), M.sheet.path (τ, s.1), s) ∈ (M.sheet.tangle hI).M :=
    M.sheet.mem_carrier_iff.2 ⟨hbox, τ, rfl⟩
  have hU : ∀ y', ((0 : Fin 0 → ℝ), y', s) ∈ (M.sheet.tangle hI).M →
      ((0 : ℕ → ℝ), y') ∈ (simplexMembers σ s).base.union := fun y' hy ↦
    mem_union_stableTuple.2 ⟨rfl, hy⟩
  obtain ⟨z, hz⟩ : ∃ z, (simplexMembers σ s).label ((0 : ℕ → ℝ), M.sheet.path (τ, s.1)) = some z :=
    ⟨_, Continuous.label_simplexMembers_of_mem σ (hU _ hx)⟩
  obtain ⟨f, c, hf, hc, hcrit⟩ := exists_critical_chart (M.sheet.tangle hI).toPBordSimplex hx
    ((M.verticalSpace_horizontal_iff hI hbox).2 h0) z.1.1.2.2.1 hU
  refine ⟨z.1.1.2, _, _, f, c, ?_, ?_, ?_, hf, hc, hcrit, h z hz f hf c hc hcrit⟩
  · rw [← Option.some.inj ((Continuous.label_simplexMembers_of_mem σ (hU _ hx)).symm.trans hz)]
    rfl
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨-, τ', hτ'⟩ := M.sheet.mem_carrier_iff.1 (mem_union_stableTuple.1 hp).2
    exact ⟨τ', (congrArg Prod.snd ((prependTimesEquiv k (n + 1)).symm_apply_apply p)).trans hτ'⟩
  · rw [coordVector, ContinuousLinearEquiv.symm_apply_apply]
    rfl

end Member

end TangleGeneral.Higher
