import Canon.CobordismGeneral.Generation.Proofs.Forms.BirthCoordinates
import Canon.CobordismGeneral.Generation.Proofs.Forms.PatchCharts
import Canon.CobordismGeneral.Generation.Proofs.Steps.BirthStep
import Canon.TangleGeneral.Higher.Proofs.Birth.AxisData
import Canon.TangleGeneral.Higher.Proofs.Birth.Class
import Canon.TangleGeneral.Higher.Proofs.Birth.FormMargin
import Canon.TangleGeneral.Higher.Proofs.Birth.SlopeRows
import Canon.TangleGeneral.Higher.Proofs.Classes.Middle
import Canon.TangleGeneral.Labels.Proofs.LabelMargin

/-!
# The form of a birth near births of marked members

Whether the data at a point are in the middle of a step does not depend on the orthonormal frame.
So at a point of a marked member with data allowed in the step of the births, with their slope, and
not in its middle, the family of bordisms of the member has a patch with a fold along an axis, and
the data along the axis stay in the condition for all orthonormal frames: in every box around the
point the member has the form of a birth.

## Main results

* `TangleGeneral.Higher.hasDataAt_isBeforeBirths_orthogonal`: one frame decides the middle.
* `TangleGeneral.Higher.isBirth_and_isFoldSlope_of_not_isBeforeBirths`: new points are births.
* `TangleGeneral.Higher.exists_nhds_hasBirthForm_regrid`: the form near a new point of the step.
* `TangleGeneral.Higher.isBeforeBirths_or_isPairClass`: finitely many slopes give this condition.
-/

open CategoryTheory Simplicial Set Canon Canon.Bordism HigherBord CobordismGeneral
open CobordismLow.Opens (value)
open HigherTangle (basePlane)
open TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace regridLabels union_eq_part)
open scoped ContDiff Topology Matrix

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {K : Fin (k + (n + 1)) → ℕ} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {G : MarkCondition k (n + 1) (Mark k n)}

/-- One orthonormal frame decides the middle of a step: middle data in a frame are middle data in
a frame changed by an orthogonal matrix. -/
theorem hasDataAt_isBeforeBirths_orthogonal {j : ℕ}
    {S : Set (Canon.Bordism.Ambient (n + 1))} {x : Canon.Bordism.Ambient (n + 1)}
    {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)} {l : Fin (n + 1) → Fin (n + 1) → ℝ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M * Mᵀ = 1)
    (h : FramedFunctions.HasDataAt (fun J ↦ J.IsBeforeBirths (j + 1)) S x (f, l)) :
    FramedFunctions.HasDataAt (fun J ↦ J.IsBeforeBirths (j + 1)) S x
      (fun a ↦ ∑ b, M a b • f b, fun a ↦ M *ᵥ l a) := by
  have hM' : Mᵀ * M = 1 := mul_eq_one_comm.1 hM
  refine h.changeFrame hM fun z J' hl hl' hH hC hz ↦ ?_
  have hfilt : ∀ i, (ofJet z.1).IsInFiltration i → J'.IsInFiltration i := fun i ↦
    FramedFunctions.isInFiltration_of_orthogonal hM hl hl' hH hC
  rcases isBeforeBirths_iff.1 hz with hz | hz
  · exact isBeforeBirths_iff.2 (Or.inl (hfilt _ hz))
  have ha : J'.IsAllowed (j + 1) := J'.isInFiltration_succ.1 (hfilt _
    ((CriticalData.isInFiltration_succ _).2 (Or.inl ⟨j + 1, le_rfl, hz⟩)))
  rcases ha with hm | ⟨i, -, hb⟩
  · exact Or.inl hm
  obtain ⟨-, -, v, -, -, -, hv, hker, -⟩ := hb
  have hvM : v ᵥ* M ≠ 0 := fun h0 ↦ hv <| by
    rw [← Matrix.vecMul_one v, ← hM, ← Matrix.vecMul_vecMul, h0, Matrix.zero_vecMul]
  obtain ⟨w, hw⟩ := hz.exists_hessian_ne_zero (Generation.isRegular_ofJet z) hvM
  refine absurd ?_ hw
  have := hker (w ᵥ* Mᵀ)
  rwa [hH, Matrix.vecMul_vecMul w, hM', Matrix.vecMul_one] at this

/-- At a critical point the slope of the data read with the normalised rows is the slope
multiplied by the normalising factors. -/
theorem slopeData_one_criticalData_slopeLabels {S : Set (Canon.Bordism.Ambient (n + 1))}
    {x : Canon.Bordism.Ambient (n + 1)} {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
    {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)} (hc : IsFrameChart S x f c)
    (hflat : ∀ i, (f i).2 (Fin.last n) = 0) (w : Mark k n) :
    slopeData 1 (criticalData c (slopeLabels w f)) =
      { criticalData c (readLabels w f) with
        slope := fun u a ↦ Real.exp (w.2.2 (Fin.natAdd k a) / 2) *
          (criticalData c (readLabels w f)).slope u a } := by
  simp only [slopeData, criticalData, slopeLabels, CriticalData.mk.injEq, true_and]
  refine ⟨?_, trivial⟩
  funext u a
  rw [hc.fderiv_snd u]
  simp only [frameMap_apply, Finset.sum_apply, Pi.smul_apply, rowVectors, Matrix.one_mulVec,
    Finset.mul_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  induction a using Fin.lastCases with
  | last => rw [Fin.snoc_last]; simp [hflat i]
  | cast a =>
    simp only [Fin.snoc_castSucc, normalFrame, horizontal, ContinuousLinearMap.coe_pi',
      ContinuousLinearMap.proj_apply]
    rw [show (Fin.natAdd k a).castSucc = Fin.natAdd k a.castSucc from Fin.ext rfl,
      coordVector_eq_append, Fin.append_right]
    ring

/-- **A new point of the step is a birth with its slope**, the slope read with the normalised
rows: the data at a critical point in the middle or the condition, and not in the middle. -/
theorem isBirth_and_isFoldSlope_of_not_isBeforeBirths
    {S : Set (Canon.Bordism.Ambient (n + 1))} {x : Canon.Bordism.Ambient (n + 1)}
    {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
    {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)} (hc : IsFrameChart S x f c)
    (hflat : ∀ i, (f i).2 (Fin.last n) = 0) {w : Mark k n} {p : ℕ}
    {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
    (hslope : ∀ J, Q J → (slopeData 1 J).IsAllowed (p + 1) ∧
      ((slopeData 1 J).IsBirth p → (slopeData 1 J).IsFoldSlope p))
    (h : (slopeData 1 (criticalData c (slopeLabels w f))).IsBeforeBirths (p + 1) ∨
      Q (criticalData c (slopeLabels w f)))
    (hn : ¬ (criticalData c (readLabels w f)).IsBeforeBirths (p + 1)) :
    (criticalData c (readLabels w f)).IsBirth p ∧
      CriticalData.IsFoldSlope { criticalData c (readLabels w f) with
        slope := fun u a ↦
          Real.exp (w.2.2 (Fin.natAdd k a) / 2) * (criticalData c (readLabels w f)).slope u a }
        p := by
  set J := slopeData 1 (criticalData c (slopeLabels w f)) with hJ
  have hn' : ¬ J.IsBeforeBirths (p + 1) := fun h ↦ hn
    (CriticalData.IsBeforeBirths.congr (J := J) rfl rfl (fun _ _ ↦ rfl) h)
  obtain ⟨ha, hs⟩ := hslope _ (h.resolve_left hn')
  have hb := Generation.isBirth_of_not_isBeforeBirths ha hn'
  refine ⟨CriticalData.IsBirth.congr (J := J) rfl rfl (fun _ _ ↦ rfl) hb, ?_⟩
  have := hs hb
  rwa [slopeData_one_criticalData_slopeLabels hc hflat w] at this

/-- **The form of a birth near a new point of the step.** At a point of a marked framed member let
the mark allow, in every orthonormal frame, data of the middle of the step or of an open condition
within the step of the births and their slope, and let it not be in the middle of the step. Then in
every box whose points are near the point the member has the form of a birth with this
condition. -/
theorem exists_nhds_hasBirthForm_regrid
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    {v : TopologicalSimplex (⦋0⦌ : SimplexCategory).len → TangMember (markProj π (Mark k n)) K}
    (hv : IsMarkedFamily G v)
    {s : TopologicalSimplex (⦋0⦌ : SimplexCategory).len}
    {e : Canon.Bordism.Ambient (k + (n + 1))}
    {z : PathSpace (markProj π (Mark k n))} (hz : (v s).label e = some z)
    {p : Fin (n + 1)} {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
    (hQ : IsOpenCondition Q)
    (hgood : ∀ f, IsOrthoFrame z.1.1.2.2.1 f → FramedFunctions.HasDataAt
      (fun J ↦ (slopeData 1 J).IsBeforeBirths (p + 1) ∨ Q J)
      (prependTimesEquiv k (n + 1) '' (v s).base.union) (prependTimesEquiv k (n + 1) e)
      (f, slopeLabels z.1.1.2 f))
    (hslope : ∀ J, Q J → (slopeData 1 J).IsAllowed (p + 1) ∧
      ((slopeData 1 J).IsBirth p → (slopeData 1 J).IsFoldSlope p))
    (hmiddle : ¬ (middleCondition k n (p + 1)).Good (v s).base.union e z.1.1.2) :
    ∃ O ∈ 𝓝 e, ∀ {K' : Fin (k + (n + 1)) → ℕ} (lo hi : ∀ i, Fin (K' i + 1) → ℝ),
      (regridLabels lo hi (v s)).base.part 0 ⊆ O →
        HasBirthForm p Q (regridLabels lo hi (v s)) := by
  have : Subsingleton (TopologicalSimplex (⦋0⦌ : SimplexCategory).len) :=
    inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  obtain ⟨σ, w, hfib', hw, hortho, hlabel, hread⟩ := exists_markedRealisation hπ hv.isTangFamily
  let T := prependTimesEquiv k (n + 1)
  have hfib : ∀ s, fibre σ.family.total s = T '' (v s).base.union := fun s ↦ by
    rw [union_eq_part]
    exact hfib' s
  have hmem : (T e, s) ∈ σ.family.total :=
    (hfib s).ge (mem_image_of_mem _ (hv.isTangFamily.mem_union hz))
  let q : σ.family.total := ⟨_, hmem⟩
  have hwq : w q = z.1.1.2 := hlabel q e rfl z hz
  have ho : IsOrthoFrame z.1.1.2.2.1 (value σ q).1 := hwq ▸ hortho q
  have hl : (value σ q).2 = readLabels z.1.1.2 (value σ q).1 := hwq ▸ hread q
  obtain ⟨c₀, hc₀, hcr₀, hn₀⟩ : ∃ c, IsFrameChart (fibre σ.family.total s) (T e) (value σ q).1 c ∧
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 ∧
      ¬ (criticalData c (value σ q).2).IsBeforeBirths (p + 1) := by
    by_contra! hall
    refine hmiddle fun f hf c hc hcr ↦ ?_
    obtain ⟨M, hM, rfl⟩ := ho.exists_orthogonal hf fun a ↦ by
      rw [span_frame_eq σ q, ← SetLike.mem_coe]
      refine Submodule.subset_span ?_
      show _ ∈ tangentConeAt ℝ (fibre σ.family.total s) _
      rw [hfib]
      exact mem_tangentConeAt_of_isFrameChart hc a
    have hbase : FramedFunctions.HasDataAt (fun J ↦ J.IsBeforeBirths (p + 1))
        (T '' (v s).base.union) (T e)
        ((value σ q).1, readLabels z.1.1.2 (value σ q).1) := fun c' hc' hcr' ↦ by
      rw [← hfib] at hc'
      rw [← hl]
      exact hall c' hc' hcr'
    have := hasDataAt_isBeforeBirths_orthogonal hM hbase
    rw [← readLabels_combination] at this
    exact this c hc hcr
  -- the chart
  have hdata : ∀ c, IsFrameChart (fibre σ.family.total q.1.2) q.1.1 (value σ q).1 c →
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 ∧
        (criticalData c (value σ q).2).IsBirth p ∧
          CriticalData.IsFoldSlope { criticalData c (value σ q).2 with
            slope := fun u a ↦ Real.exp (z.1.1.2.2.2 (Fin.natAdd k a) / 2) *
              (criticalData c (value σ q).2).slope u a } p := by
    intro c hc
    have hflat := (fderiv_time_eq_zero_iff hc₀ (Fin.last n)).1 hcr₀
    have hcr := (fderiv_time_eq_zero_iff hc (Fin.last n)).2 hflat
    have hn : ¬ (criticalData c (value σ q).2).IsBeforeBirths (p + 1) := fun h ↦ hn₀
      ((Generation.criticalData_congr
        (Generation.isOpenCondition_isBeforeBirths (p + 1)).isKernelDetermined
        q hc hc₀ hcr hcr₀).1 h)
    rw [hl] at hn ⊢
    exact ⟨hcr, isBirth_and_isFoldSlope_of_not_isBeforeBirths hc hflat hslope
      (hgood _ ho c (hfib s ▸ hc) hcr) hn⟩
  obtain ⟨N, W, X₀, r, φ, F, sh, hW, heW, hr, hφ, hcen, hF, hfold, hflat₀, hsh, hshp, hlast,
    hrow⟩ := Generation.exists_foldPatch_of_rows (p := p) σ q fun c hc ↦ by
    obtain ⟨hcr, hb, hs⟩ := hdata c hc
    rw [CobordismGeneral.criticalData_eq_ofJet hc.contDiffAt_snd] at hb hs
    exact ⟨hcr, exists_rowCoordinates_of_isFoldSlope
      (Generation.isRegular_ofJet ⟨_, CobordismGeneral.chartJet_symm hc.contDiffAt_snd _⟩) hb
      (fun _ ↦ Real.exp_pos _) hs (fderiv ℝ (fun ξ ↦ (c ξ).2) 0).toLinearMap fun _ ↦ rfl⟩
  set dom := Metric.ball (Pi.single p X₀ : Generation.Coord (n + 1)) r ×ˢ
    (univ : Set (TopologicalSimplex 0))
  let Φ : Generation.Coord (n + 1) × TopologicalSimplex 0 → ℝ := fun x ↦ F x.1
  have hΦ : IsSmoothAlongFibres Φ univ := IsSmoothAlongFibres.of_contDiff hF
  let q₀ : Generation.Coord (n + 1) × TopologicalSimplex 0 := (Pi.single p X₀, s)
  have hq₀ : q₀ ∈ dom := ⟨Metric.mem_ball_self hr, trivial⟩
  have hd : fderiv ℝ (fun y ↦ Φ (y, q₀.2)) q₀.1 = 0 := by
    refine (hφ.not_surjects_last_iff hq₀ (fun y hy ↦ hlast (y, q₀.2) hy)
      ((hF.differentiable (by simp)) q₀.1).hasFDerivAt).1 ?_
    rw [show inclPoint N (φ q₀, q₀.2) = q.1 from hcen]
    exact fun hs ↦ (forall_frameChart_iff_surjects σ q).2 hs c₀ hc₀ hcr₀
  -- the data at the point
  have hpoint : HasFramedAxisData p Q v {q₀} φ Φ := by
    rintro _ rfl hax e' he' hee' z' hz' M hM c hc
    obtain rfl : e' = e := T.injective (hee'.symm.trans (congrArg Prod.fst hcen))
    obtain rfl : z' = z := Option.some_injective _ (hz'.symm.trans hz)
    have hflat₀' : deriv (deriv (axisRestriction (fun y ↦ Φ (y, q₀.2)) p)) (q₀.1 p) = 0 := by
      simpa [q₀, Φ] using hflat₀
    rw [hflat₀', uIcc_self, mem_singleton_iff] at hc
    subst hc
    have hplane : IsFrameChart (fibre σ.family.total q₀.2) (inclLinear (n + 1) N (φ q₀))
        (fun i ↦ inclLinear (n + 1) N (fibreDeriv φ q₀ (M i))) (planeChart φ q₀ M) :=
      CobordismGeneral.isFrameChart_planeChart hφ.smooth hφ.isOpen hq₀ (fun u hu ↦ by
        have := (hφ.mem_inter hu).2
        rwa [inclPoint_eq] at this) fun _ ↦ rfl
    have hli : LinearIndependent ℝ M :=
      LinearIndependent.of_comp ((inclLinear (n + 1) N).comp (fibreDeriv φ q₀)).toLinearMap
        hM.linearIndependent
    have hQp := hgood _ hM (planeChart φ q₀ M) (by
      have he : inclLinear (n + 1) N (φ q₀) = T e' := by
        rw [← show (inclPoint N (φ q₀, q₀.2)).1 = T e' from hee']
        simp [inclPoint_eq]
      rw [← hfib s, ← he]
      exact hplane) (Generation.planeChart_last_at_critical (F := Φ) hφ hq₀
        (fun u hu ↦ hlast u hu) (hF.of_le (WithTop.coe_le_coe.2 le_top)) hd M).2.1
    have hlastAt := Generation.planeChart_last_at_critical (F := Φ) hφ hq₀
      (fun u hu ↦ hlast u hu) (hF.of_le (WithTop.coe_le_coe.2 le_top)) hd M
    have hreg : (criticalData (planeChart φ q₀ M) (readLabels z'.1.1.2
        fun i ↦ inclLinear (n + 1) N (fibreDeriv φ q₀ (M i)))).IsRegular :=
      Generation.isRegular_criticalData hplane.contDiffAt_snd _
    have := (Generation.axisJet_iff_planeChart hφ hΦ (fun _ ↦ hfold) (fun u hu ↦ hlast u hu) hq₀
      hd hli hplane _ hQ.isKernelDetermined).1 (hQp.resolve_left fun hb ↦
        not_isBeforeBirths_of_axis hreg (hF.of_le (WithTop.coe_le_coe.2 le_top)) hfold hli
          (fun u u' ↦ by
            rw [CobordismGeneral.criticalData_eq_ofJet hplane.contDiffAt_snd]
            exact hlastAt.2.2 u u')
          (by simpa [q₀, Φ] using hflat₀)
          (CriticalData.IsBeforeBirths.congr (J := slopeData 1 (criticalData (planeChart φ q₀ M)
            (slopeLabels z'.1.1.2 fun i ↦ inclLinear (n + 1) N (fibreDeriv φ q₀ (M i)))))
            rfl rfl (fun _ _ ↦ rfl) hb))
    rwa [hflat₀'] at this
  -- the data nearby
  obtain ⟨w', -, hw'⟩ := hv.isTangFamily.exists_label
  obtain ⟨O, hO, hqO, hOdata⟩ := exists_isOpen_framedAxisData hφ hΦ hQ hfib' hw hortho hlabel
    (fun s e he ↦ ⟨_, (hw' ⟨(e, s), (union_eq_part (v s).base).ge he⟩).1⟩) isCompact_singleton
    (singleton_subset_iff.2 hq₀) hpoint
  obtain ⟨W', hW', hpatch⟩ :=
    hφ.exists_isPatchOf_subset (D := dom ∩ O) inter_subset_left (hφ.isOpen.inter hO)
  have heW' : (T e, s) ∈ W' := by
    have := (hpatch.mem_inter ⟨hq₀, hqO rfl⟩).1
    rwa [show inclPoint N (φ q₀, q₀.2) = q.1 from hcen] at this
  refine ⟨(fun y ↦ ((T y, s) : Point (n + 1) 0)) ⁻¹' W',
    (T.continuous.prodMk continuous_const).continuousAt.preimage_mem_nhds (hW'.mem_nhds heW'),
    fun lo hi hsub ↦ hasBirthForm_regrid_of_isBirthChart (sh := fun y ↦ sh y.1) (F := Φ) hW'
      ⟨hpatch, hΦ, IsSmoothAlongFibres.of_contDiff hsh, fun _ ↦ hfold, fun y ↦ hshp y.1,
        fun x hx ↦ hlast x hx.1, fun x hx ↦ hrow x hx.1,
        fun _ _ _ _ _ _ _ _ _ ↦ trivial⟩ (fun x hx hax e' he' hxe' z' hz' ↦ ?_)
      (fun y hy ↦ ?_) lo hi fun y hy hbox s' ↦ ?_⟩
  · refine hOdata x hx hax e' ?_ hxe' z' ?_ <;> rw [Subsingleton.elim x.2 s]
    exacts [he', hz']
  · have := hy.2
    rw [show y = (y.1, s) from Prod.ext rfl (Subsingleton.elim _ _)] at this
    exact (hfib' s).le this
  · rw [Subsingleton.elim s' s]
    exact ⟨hsub ⟨hy, hbox⟩, (hfib' s).ge (mem_image_of_mem _ hy)⟩

/-- The slope classes of finitely many matrices, the identity among them, give the middle or the
class of the pairs. -/
theorem isBeforeBirths_or_isPairClass {ι : Type*} {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    {a₁ : ι} (ha₁ : g a₁ = 1) {p : ℕ} {J : CriticalData (n + 1) (FramedLabel (k + n) n)}
    (h : ∀ a, IsSlopeStep (g a) (p + 1) J) :
    (slopeData 1 J).IsBeforeBirths (p + 1) ∨ IsPairClass g p J := by
  refine or_iff_not_imp_left.2 fun hn ↦ ?_
  have hstep : ∀ a, (slopeData (g a) J).IsAllowed (p + 1) ∧ HasSlope (p + 1) (slopeData (g a) J) :=
    fun a ↦ (h a).resolve_left fun hf ↦ hn <| CriticalData.IsBeforeBirths.congr
      (J := slopeData (g a) J) rfl rfl (fun _ _ ↦ rfl) (isBeforeBirths_iff.2 (Or.inl hf))
  exact ⟨ha₁ ▸ (hstep a₁).1, fun a ↦ (hstep a).2⟩

end TangleGeneral.Higher
