import Canon.TangleGeneral.Continuous.Proofs.Marked.Open
import Canon.TangleGeneral.Generation.Proofs.StepLocal.MemberFamily
import Canon.TangleGeneral.Higher.Proofs.Birth.StepClass
import Canon.TangleGeneral.Higher.Proofs.Birth.FormMargin
import Canon.TangleGeneral.Higher.Proofs.Cap.MemberPoints
import Canon.TangleGeneral.Higher.Proofs.Morse.Centred
import Canon.TangleGeneral.Labels.Proofs.LabelMargin

/-!
# Formed tangles lie in the class of the step

Where a member has the form of a birth, a critical chart of a frame orthonormal for the mark is
read on the axis of the form, so the data of every such frame lie in the condition of the form.
Horizontal points avoid the intervals, so they lie in every trimmed box.  A marked tangle all
whose members have the form near the centred box is therefore in each class which asks nothing
off the horizontal points and at them only data of the condition.

## Main results

* `TangleGeneral.Higher.HasBirthForm.hasDataAt`: the data at a point of a form.
* `TangleGeneral.Higher.isMarkedAt_of_hasBirthFormNear`: a formed member is good.
* `TangleGeneral.Higher.memberwiseSub_hasBirthFormNear_le`: formed tangles are in the class.
-/

open CategoryTheory Simplicial Set Filter Canon Canon.Bordism HigherBord CobordismLow
  CobordismGeneral
open CobordismGeneral.Generation (Coord axisJet)
open CobordismLow.Opens (value)
open TangleGeneral.FramedFunctions (HasDataAt prependTimesEquiv_inclLinear)
open HigherTangle (basePlane)
open TangleGeneral.Continuous
open TangleGeneral.Excision (timesInside trimLo trimHi isOpen_timesInside)
open TangleGeneral.Labels (LabelledSimplex PathSpace pathStart labelModel regridLabels
  union_eq_part label_regridLabels_of_mem)
open TangleGeneral.Local (Sub)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {K : Fin (k + (n + 1)) → ℕ} {p : Fin (n + 1)}
  {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {μ : TangMember (markProj π (Mark k n)) K}

/-- **The data at a point of a form**: in every frame orthonormal for the mark they lie in the
condition of the form. -/
theorem HasBirthForm.hasDataAt (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    (hμ : IsTangFamily fun _ : Canon.TopologicalSimplex 0 ↦ μ) (h : HasBirthForm p Q μ)
    (hQ : IsKernelDetermined Q) {e : Canon.Bordism.Ambient (k + (n + 1))}
    {z : PathSpace (markProj π (Mark k n))} (hz : μ.label e = some z)
    {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)} (hf : IsOrthoFrame z.1.1.2.2.1 f) :
    HasDataAt Q (prependTimesEquiv k (n + 1) '' μ.base.union) (prependTimesEquiv k (n + 1) e)
      (f, slopeLabels z.1.1.2 f) := by
  intro c hc hcrit
  let T := prependTimesEquiv k (n + 1)
  let t : Canon.TopologicalSimplex 0 := stdSimplex.vertex 0
  have he : e ∈ μ.base.part 0 := by
    rw [← union_eq_part]
    exact hμ.mem_union (s := t) hz
  obtain ⟨k', σ, W, N, dom, φ, F, sh, -, heq, hch, hdata⟩ := h
  obtain ⟨q, hq, hqe⟩ : (T e, t) ∈ (fun q ↦ inclPoint N (φ q, q.2)) '' dom := by
    rw [hch.isPatch.image_eq, heq]
    exact ⟨e, he, rfl⟩
  have hqt : q.2 = t := @Subsingleton.elim (stdSimplex ℝ (Fin 1)) _ _ _
  have hqe' : inclLinear (n + 1) N (φ q) = T e := by
    have := congrArg Prod.fst hqe
    simpa [inclPoint_eq] using this
  -- the plane charts of the patch
  have hmem : ∀ y, (y, q.2) ∈ dom → inclLinear (n + 1) N (φ (y, q.2)) ∈ T '' μ.base.union := by
    intro y hy
    obtain ⟨e', he', hee⟩ := heq.le (hch.isPatch.mem_inter hy)
    refine ⟨e', mem_iUnion.2 ⟨0, he'⟩, hee.trans ?_⟩
    simp [inclPoint_eq]
  -- the frame is tangent to the patch
  obtain ⟨σ₁, w₁, hfib, -, -, -, -⟩ :=
    exists_markedRealisation (b := SimplexCategory.mk 0) hπ hμ
  have hfib' : fibre σ₁.family.total t = T '' μ.base.union := by
    rw [union_eq_part]
    exact hfib t
  let x₁ : σ₁.family.total := ⟨(T e, t), hfib'.ge ⟨e, mem_iUnion.2 ⟨0, he⟩, rfl⟩⟩
  have htan : ∀ {u : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)} {c'},
      IsFrameChart (T '' μ.base.union) (T e) u c' →
        ∀ a, u a ∈ Submodule.span ℝ (range (value σ₁ x₁).1) := fun {u c'} hc' a ↦ by
    rw [span_frame_eq σ₁, ← SetLike.mem_coe]
    refine Submodule.subset_span ?_
    show _ ∈ tangentConeAt ℝ (fibre σ₁.family.total t) (T e)
    rw [hfib']
    exact mem_tangentConeAt_of_isFrameChart hc' a
  let D : Coord (n + 1) →L[ℝ] Canon.Bordism.Ambient (n + 1) :=
    (inclLinear (n + 1) N).comp (fibreDeriv φ q)
  have hDinj : Function.Injective D :=
    (Function.LeftInverse.injective projLinear_inclLinear).comp
      (hch.isPatch.injective_fibreDeriv q hq)
  let f₀ : Fin (n + 1) → Canon.Bordism.Ambient (n + 1) := fun i ↦ D (Pi.single i 1)
  have hli₀ : LinearIndependent ℝ f₀ :=
    (Pi.linearIndependent_single_one (Fin (n + 1)) ℝ).map' D.toLinearMap
      (LinearMap.ker_eq_bot.2 hDinj)
  have hplane : ∀ M : Fin (n + 1) → Coord (n + 1),
      IsFrameChart (T '' μ.base.union) (T e) (fun i ↦ D (M i)) (planeChart φ q M) := fun M ↦
    hqe' ▸ CobordismGeneral.isFrameChart_planeChart hch.isPatch.smooth hch.isPatch.isOpen hq
      hmem fun _ ↦ rfl
  have hfin : FiniteDimensional ℝ (Submodule.span ℝ (range (value σ₁ x₁).1)) :=
    FiniteDimensional.span_of_finite ℝ (finite_range _)
  have hspan : Submodule.span ℝ (range f₀) = Submodule.span ℝ (range (value σ₁ x₁).1) := by
    refine Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.2 (range_subset_iff.2 fun a ↦ htan (hplane fun i ↦ Pi.single i 1) a)) ?_
    rw [finrank_span_eq_card hli₀]
    exact finrank_range_le_card _
  have hpre : ∀ a, ∃ u, D u = f a := fun a ↦ by
    obtain ⟨m, hm⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hspan.ge (htan hc a))
    exact ⟨∑ i, m i • (Pi.single i 1 : Coord (n + 1)), by simpa [f₀, map_sum] using hm⟩
  choose M hM using hpre
  have hMf : (fun i ↦ D (M i)) = f := funext hM
  have hc₁ : IsFrameChart (T '' μ.base.union) (T e) f (planeChart φ q M) := hMf ▸ hplane M
  have hMli : LinearIndependent ℝ M :=
    LinearIndependent.of_comp D.toLinearMap
      (show LinearIndependent ℝ (fun i ↦ D (M i)) by rw [hMf]; exact hf.linearIndependent)
  have hflat := (fderiv_time_eq_zero_iff hc (Fin.last n)).1 hcrit
  have hcrit₁ := (fderiv_time_eq_zero_iff hc₁ (Fin.last n)).2 hflat
  -- the point is critical on the axis
  have hFs : ContDiff ℝ ∞ fun y ↦ F (y, q.2) :=
    contDiff_iff_contDiffAt.2 fun y ↦ hch.smooth.1 (y, q.2) trivial
  have hd : fderiv ℝ (fun y ↦ F (y, q.2)) q.1 = 0 := by
    let L : (Fin N → ℝ) × Coord (n + 1) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).comp
        (ContinuousLinearMap.snd ℝ _ _)
    have h₂ : HasFDerivAt (fun y ↦ (φ (y, q.2)).2 (Fin.last n))
        (fderiv ℝ (fun y ↦ F (y, q.2)) q.1) q.1 :=
      ((hFs.differentiable (by simp)) q.1).hasFDerivAt.congr_of_eventuallyEq
        (eventually_of_mem ((hch.isPatch.isOpen.preimage
          (Continuous.prodMk_left q.2)).mem_nhds hq) fun y hy ↦ hch.last (y, q.2) hy)
    rw [← (L.hasFDerivAt.comp q.1 (hch.isPatch.smooth.hasFDerivAt (q := q) hq)).unique h₂]
    have hMv : ∀ i, L (fibreDeriv φ q (M i)) = 0 := fun i ↦ by
      have h' : (D (M i)).2 (Fin.last n) = 0 := by rw [hM]; exact hflat i
      exact h'
    obtain ⟨-, hsurj⟩ := bijective_frameMap hMli
    refine ContinuousLinearMap.ext fun u ↦ ?_
    obtain ⟨a, rfl⟩ := hsurj u
    simp [frameMap_apply, hMv]
  obtain ⟨hax, -⟩ := ((hch.isAxisFunction q.2).fderiv_eq_zero_iff
    (hFs.of_le (WithTop.coe_le_coe.2 le_top))).1 hd
  -- the data of the plane chart and so of every chart
  have hee : (inclPoint N (φ q, q.2)).1 = T e := by simp [inclPoint_eq, hqe']
  have hQ₁ : Q (criticalData (planeChart φ q M) (slopeLabels z.1.1.2 f)) := by
    refine (Generation.axisJet_iff_planeChart hch.isPatch hch.smooth hch.isAxisFunction hch.last
      hq hd hMli hc₁ _ hQ).2 ?_
    have := hdata q hq hax e he hee z hz M (hMf.symm ▸ hf) _ right_mem_uIcc
    rwa [show (fun i ↦ inclLinear (n + 1) N (fibreDeriv φ q (M i))) = f from hMf] at this
  obtain ⟨S, hS, hSv⟩ := exists_fibrewiseSubmanifold hμ
  let E := prependCoordsEquiv k (n + 1) 0
  obtain ⟨x, hx, hxe⟩ := (hSv t).ge (mem_iUnion.2 ⟨0, he⟩)
  have hS' : inclLinear (n + 1) (k + 0) '' {y | (y, t) ∈ Prod.map E.symm id ⁻¹' S} =
      T '' μ.base.union := by
    rw [← hSv t, image_image]
    simp only [T, prependTimesEquiv_inclLinear]
    refine Set.ext fun y ↦ ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨E.symm y, hy, congrArg _ (E.apply_symm_apply y)⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨E y, show (E.symm (E y), t) ∈ S by rw [E.symm_apply_apply]; exact hy, rfl⟩
  have hpt : inclLinear (n + 1) (k + 0) (E x) = T e := by
    rw [← hxe, ← prependTimesEquiv_inclLinear]
  have key := FramedFunctions.hasDataAt_of_isFrameChart hQ
    (hS.preimage_continuousLinearEquiv E.symm)
    ⟨(E x, t), show (E.symm (E x), t) ∈ S by rw [E.symm_apply_apply]; exact hx⟩
    hf.linearIndependent (c := planeChart φ q M) (by rw [hS', hpt]; exact hc₁) hcrit₁ hQ₁
  rw [hS', hpt] at key
  exact key c hc hcrit

variable {l : ℕ} {σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) K l}
  {G : MarkCondition k (n + 1) (Mark k n)}

/-- **A formed member is good** for a condition which asks nothing off the horizontal points and
at them only data of the condition of the form. -/
theorem isMarkedAt_of_hasBirthFormNear (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    (hQ : IsKernelDetermined Q) (hoff : IsGoodOffHorizontal π G)
    (hdata : ∀ U e w, (∀ f, IsOrthoFrame w.2.1 f → HasDataAt Q (prependTimesEquiv k (n + 1) '' U)
      (prependTimesEquiv k (n + 1) e) (f, slopeLabels w f)) → G.Good U e w)
    {s : ExtSimplex l} (h : HasBirthFormNear p Q (simplexMembers σ s)) :
    IsMarkedAt G (simplexMembers σ s) := by
  intro e z hz
  obtain ⟨⟨hlt, -, -⟩, c, hc, hf⟩ := h
  set μ := simplexMembers σ s
  let lo := trimLo c μ.base.lo μ.base.hi
  let hi := trimHi c μ.base.lo μ.base.hi
  by_cases hbox : e ∈ timesInside lo hi
  · have hv : IsTangFamily fun _ : Canon.TopologicalSimplex 0 ↦ μ :=
      (isTangFamily_simplexMembers σ).comp (ContinuousMap.const _ s)
    have hμ : IsTangFamily fun _ : Canon.TopologicalSimplex 0 ↦
        (labelModel (markProj π (Mark k n))).trimMember c μ :=
      Excision.CutModel.isFamily_trimMember (M := labelModel (markProj π (Mark k n))) hv
        (ContinuousMap.const _ c) fun _ ↦ hc
    have hz' : ((labelModel (markProj π (Mark k n))).trimMember c μ).label e = some z :=
      (label_regridLabels_of_mem μ hbox).trans hz
    have hgood := hdata _ e z.1.1.2 fun f hfr ↦ hf.hasDataAt hπ hμ hQ hz' hfr
    refine G.good_congr ?_ hgood
    filter_upwards [(isOpen_timesInside lo hi).mem_nhds hbox] with y hy
    show y ∈ (Excision.regridMember lo hi μ.base).union ↔ _
    rw [Labels.union_regridMember]
    exact and_iff_left hy
  · obtain ⟨he₀, hM⟩ := mem_union_stableTuple.1 ((isTangFamily_simplexMembers σ).mem_union hz)
    obtain ⟨e₁, y⟩ := e
    obtain rfl : e₁ = 0 := he₀
    refine hoff (K := Opposite.op fun i ↦ SimplexCategory.mk (K i))
      (L := Opposite.op (SimplexCategory.mk l)) σ y s (fun hp ↦ hbox fun i ↦ ?_) z hz
    have hhor : Generation.IsHorizontalIn (k := k + n) μ.base ((0 : ℕ → ℝ), y) :=
      (isHorizontalIn_stableTuple_iff (k := k + n) σ.toPBordSimplex s).2 ⟨rfl, hp.1, hp.2⟩
    have hin := Generation.IsHorizontalIn.mem_Ioo (k := k + n)
      (isTangFamily_simplexMembers σ).isMemberFamily hhor i
    have h₀ := hlt i 0
    have h₁ := hlt i (Fin.last _)
    obtain ⟨h₂, h₃⟩ : μ.base.hi i 0 < y i ∧ y i < μ.base.lo i (Fin.last _) := hin
    show (1 + c) / 2 * μ.base.lo i 0 + (1 - c) / 2 * μ.base.hi i 0 < y i ∧
      y i < (1 - c) / 2 * μ.base.lo i (Fin.last _) + (1 + c) / 2 * μ.base.hi i (Fin.last _)
    constructor <;> nlinarith [hc.1, hc.2]

/-- **Formed tangles are in the class.** -/
theorem memberwiseSub_hasBirthFormNear_le (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    (hQ : IsKernelDetermined Q) (hoff : IsGoodOffHorizontal π G)
    (hdata : ∀ U e w, (∀ f, IsOrthoFrame w.2.1 f → HasDataAt Q (prependTimesEquiv k (n + 1) '' U)
      (prependTimesEquiv k (n + 1) e) (f, slopeLabels w f)) → G.Good U e w) :
    memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ markedSub G π :=
  fun {_ _} _ h s ↦ isMarkedAt_of_hasBirthFormNear hπ hQ hoff hdata (h s)

end TangleGeneral.Higher
