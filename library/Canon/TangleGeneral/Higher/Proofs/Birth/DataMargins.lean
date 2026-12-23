import Canon.TangleGeneral.Higher.Proofs.Birth.Inflection
import Canon.TangleGeneral.Higher.Proofs.Birth.ScaleMargins
import Canon.TangleGeneral.Higher.Proofs.Birth.SmoothDataNear

/-!
# The second derivatives along the axis allowed by a condition on the data

For a marked family the second derivatives with which the data at a point of the axis of a member
lie in a condition do not depend on the chart, as the transversal forms and the profiles of two
charts correspond.  For an open condition the points, parameters and second derivatives so allowed
form an open set, natural in the family, which is what the multiples which are flat enough are
chosen for.

## Main definitions

* `TangleGeneral.Higher.axisValueSet p Q σ w`: the allowed second derivatives.

## Main results

* `TangleGeneral.Higher.IsBirthChart.hasAxisValueAt_transition`: they do not depend on the chart.
* `TangleGeneral.Higher.isOpen_axisValueSet`: they are open.
* `TangleGeneral.Higher.mem_axisValueSet_preimage_iff`: they pull back.
* `TangleGeneral.Higher.mem_axisValueSet_zero`: zero is allowed where the data are in the condition.
* `TangleGeneral.Higher.hasAxisValueAt_of_mem_axisValueSet`: they are allowed in every chart.
* `TangleGeneral.Higher.SteepSetting.dataMargins`: the multiples flat enough for them.
-/

open Set Filter Function Canon.Bordism HigherBord CobordismGeneral
open CobordismGeneral.Generation (Coord axisJet axisJet_hessian)
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}
  {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}

section Chart

variable {M : Set (Total 0 (k + (n + 1)) l)} {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (h : IsBirthChart p M dom φ F sh)
include h

/-- The velocity of a chart is the differential of its parametrisation of the member. -/
theorem IsBirthChart.sheetVelocity_eq_fderiv {x : Fin (n + 1) → ℝ} {w : Fin (l + 1) → ℝ}
    (hx : (x, w) ∈ dom) : sheetVelocity φ (x, w) = fderiv ℝ (fun y ↦ φ (y, w)) x :=
  (((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.comp
    x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x w)).fderiv.symm

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {M' : Set (Total 0 (k + (n + 1)) l)}
  {dom' : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ' : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F' : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh' : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ}

/-- **Two charts allow the same second derivatives** at a common point of the axis. -/
theorem IsBirthChart.hasAxisValueAt_transition (hn : 1 ≤ n)
    (h' : IsBirthChart p M' dom' φ' F' sh') (hM : M ⊆ σ.M) (hM' : M' ⊆ σ.M) {X c : ℝ}
    {s : ExtSimplex l} (hx : (Pi.single p X, s.1) ∈ dom)
    (hmem : ((0 : Fin 0 → ℝ), φ (Pi.single p X, s.1), s) ∈ M') {μ : Mark k n}
    (hd : HasAxisValueAt p Q μ (sheetVelocity φ' (Pi.single p X, s.1))
      (fun u ↦ F' (u, s.1)) X c) :
    HasAxisValueAt p Q μ (sheetVelocity φ (Pi.single p X, s.1)) (fun u ↦ F (u, s.1)) X c := by
  obtain ⟨ψ, -, hψp, hψv, hψH⟩ := h.hessian_eq_transition hn h' hM hM' hx hmem
  obtain ⟨hx', he, -⟩ := h.axisRestriction_eq hn h' hM hM' hx hmem
  have hprof : axisRestriction (fun u ↦ F (u, s.1)) p =ᶠ[𝓝 X]
      axisRestriction (fun u ↦ F' (u, s.1)) p := by
    obtain ⟨χ, -, -, hev⟩ := h.exists_transition hn h' hM hM' hx hx' he.symm
    filter_upwards [((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).tendsto X).eventually
      (hev.and (h.eventually_mem hx))] with Y hY
    refine (h.axisRestriction_eq hn h' hM hM' hY.2 ?_).2.2.symm
    rw [← hY.1.2.1]
    exact (h'.mem_iff _ s).2 ⟨_, hY.1.1, rfl⟩
  set D := fderiv ℝ ψ (Pi.single p X)
  intro N hN
  have hV : ∀ v, sheetVelocity φ' (Pi.single p X, s.1) (D v) =
      sheetVelocity φ (Pi.single p X, s.1) v := fun v ↦ by
    rw [h.sheetVelocity_eq_fderiv hx, h'.sheetVelocity_eq_fderiv hx']
    exact hψv v
  have hframe : velocityFrame (k := k) (sheetVelocity φ' (Pi.single p X, s.1)) (fun i ↦ D (N i)) =
      velocityFrame (sheetVelocity φ (Pi.single p X, s.1)) N := funext fun i ↦ by
    simp only [velocityFrame, hV]
  have hmap : frameMap (fun i ↦ D (N i)) = D.comp (frameMap N) :=
    ContinuousLinearMap.ext fun u ↦ by simp [frameMap_apply]
  have htimes : (velocityTimes (k := k) (sheetVelocity φ' (Pi.single p X, s.1))).comp
      (frameMap fun i ↦ D (N i)) =
        (velocityTimes (sheetVelocity φ (Pi.single p X, s.1))).comp (frameMap N) :=
    ContinuousLinearMap.ext fun u ↦ funext fun i ↦ by simp [hmap, velocityTimes, hV]
  have hg₂ := hprof.deriv.deriv_eq
  have hg₃ := hprof.iteratedDeriv_eq 3
  have hjet : axisJet (fun u ↦ F (u, s.1)) p X
        (velocityTimes (sheetVelocity φ (Pi.single p X, s.1))) N
        (slopeLabels μ (velocityFrame (sheetVelocity φ (Pi.single p X, s.1)) N)) c =
      axisJet (fun u ↦ F' (u, s.1)) p X
        (velocityTimes (sheetVelocity φ' (Pi.single p X, s.1))) (fun i ↦ D (N i))
        (slopeLabels μ
          (velocityFrame (sheetVelocity φ' (Pi.single p X, s.1)) fun i ↦ D (N i))) c := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext htimes.symm (by rw [hframe]; rfl)))
    · refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
      rw [axisJet_hessian, axisJet_hessian, hmap, hg₂, hψH]
      simp [D, hψp]
    · have hπ : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) p).comp
          (frameMap fun i ↦ D (N i)) =
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) p).comp
              (frameMap N) := ContinuousLinearMap.ext fun u ↦ by simp [hmap, D, hψp]
      simp only [axisJet, hg₃, hπ]
  rw [hjet]
  exact hd _ (hframe ▸ hN)

end Chart

/-- **The allowed second derivatives**: with some chart of an open part of the member at the point
of its axis, the data with the second derivative lie in the condition. -/
def axisValueSet (p : Fin (n + 1)) (Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop)
    (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l) (w : σ.M → Mark k n) :
    Set ((ExtSimplex l × ℝ) × ℝ) :=
  {q | ∃ W₀ dom φ F sh, IsOpen W₀ ∧
    IsBirthChart p (memberOverPoint σ.M q.1.1 ∩ {y | y.2.1 ∈ W₀}) dom φ F sh ∧
    (Pi.single p q.1.2, (ExtSimplex.vertex 0 : ExtSimplex 0).1) ∈ dom ∧
    ∀ z : σ.M, z.1 = ((0 : Fin 0 → ℝ),
        φ (Pi.single p q.1.2, (ExtSimplex.vertex 0 : ExtSimplex 0).1), q.1.1) →
      HasAxisValueAt p Q (w z)
        (sheetVelocity φ (Pi.single p q.1.2, (ExtSimplex.vertex 0 : ExtSimplex 0).1))
        (fun u ↦ F (u, (ExtSimplex.vertex 0 : ExtSimplex 0).1)) q.1.2 q.2}

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {w : σ.M → Mark k n}

/-- The chart at the parameters nearby around a point of the axis of a chart of the member. -/
theorem exists_chart_near_single {s : ExtSimplex l} {W₀ : Set (Fin (k + (n + 1)) → ℝ)}
    {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {F₀ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh₀ : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (hW₀ : IsOpen W₀)
    (h : IsBirthChart p (memberOverPoint σ.M s ∩ {y | y.2.1 ∈ W₀}) dom φ F₀ sh₀) {X : ℝ}
    (hx : (Pi.single p X, (ExtSimplex.vertex 0 : ExtSimplex 0).1) ∈ dom) :
    ∃ (V : Set ((Fin (k + (n + 1)) → ℝ) × (Fin (l + 1) → ℝ))) (dom' : Set _)
      (φ' : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
      (F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ)
      (sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ), IsOpen V ∧
      IsBirthChart p (σ.M ∩ {y | (y.2.1, y.2.2.1) ∈ V}) dom' φ' F sh ∧
      (Pi.single p X, s.1) ∈ dom' ∧
      φ' (Pi.single p X, s.1) = φ (Pi.single p X, (ExtSimplex.vertex 0 : ExtSimplex 0).1) ∧
      sheetVelocity φ' (Pi.single p X, s.1) =
        sheetVelocity φ (Pi.single p X, (ExtSimplex.vertex 0 : ExtSimplex 0).1) ∧
      (fun u ↦ F (u, s.1)) = fun u ↦ F₀ (u, (ExtSimplex.vertex 0 : ExtSimplex 0).1) := by
  set o : ExtSimplex 0 := ExtSimplex.vertex 0
  obtain ⟨hy, hyW⟩ : ((0 : Fin 0 → ℝ), φ (Pi.single p X, o.1), s) ∈ σ.M ∧
      φ (Pi.single p X, o.1) ∈ W₀ := (h.mem_iff _ o).2 ⟨_, hx, rfl⟩
  obtain ⟨V, dom', φ', F, sh, hV, hyV, -, hc, -, hFx, -, hψx⟩ :=
    exists_isBirthChart_near σ hW₀ h isCompact_singleton (singleton_subset_iff.2 hyW)
      fun y hy' ↦ mem_singleton_iff.1 hy' ▸ hy
  obtain ⟨x, hx', he⟩ := (hc.mem_iff _ s).1 ⟨hy, hyV _ rfl⟩
  obtain ⟨hx₀, he₀⟩ := hψx _ hx' rfl
  obtain rfl : x = Pi.single p X :=
    (Prod.mk.inj (h.injOn hx₀ hx (Prod.ext (he₀.symm.trans he) rfl))).1
  refine ⟨V, dom', φ', F, sh, hV, hc, hx', he, ?_, funext hFx⟩
  rw [hc.sheetVelocity_eq_fderiv hx', h.sheetVelocity_eq_fderiv hx]
  exact EventuallyEq.fderiv_eq ((hc.eventually_mem hx').mono fun u hu ↦
    (hψx (u, s.1) hu rfl).2)

/-- **The allowed second derivatives of an open condition are open.** -/
theorem isOpen_axisValueSet (hw : Continuous w) (hQ : IsOpenCondition Q) :
    IsOpen (axisValueSet p Q σ w) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro ⟨⟨s₀, X₀⟩, c₀⟩ ⟨W₀, dom, φ, F₀, sh₀, hW₀, h, hx₀, hd⟩
  obtain ⟨V, dom', φ', F, sh, hV, hc, hx, he, hv, hF⟩ := exists_chart_near_single hW₀ h hx₀
  set o : ExtSimplex 0 := ExtSimplex.vertex 0
  let ι : (ExtSimplex l × ℝ) × ℝ → (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) := fun q ↦
    (Pi.single p q.1.2, q.1.1.1)
  have hι : Continuous ι :=
    ((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).comp
      (continuous_snd.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
  have hU : IsOpen (ι ⁻¹' dom') := hc.isOpen.preimage hι
  let pt : ι ⁻¹' dom' → σ.M := fun q ↦
    ⟨((0 : Fin 0 → ℝ), φ' (ι q.1), q.1.1.1), ((hc.mem_iff _ _).2 ⟨_, q.2, rfl⟩).1⟩
  have hιq : Continuous fun q : ι ⁻¹' dom' ↦ ι q.1 := hι.comp continuous_subtype_val
  have hpt : Continuous pt :=
    (continuous_const.prodMk ((hc.contDiffOn.continuousOn.comp_continuous hιq fun q ↦ q.2).prodMk
      (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)))).subtype_mk _
  have hvel : Continuous fun q : ι ⁻¹' dom' ↦ sheetVelocity φ' (ι q.1) :=
    ((hc.contDiffOn.continuousOn_fderiv_of_isOpen hc.isOpen (by simp)).comp_continuous hιq
      fun q ↦ q.2).clm_comp continuous_const
  have hinj : Injective (sheetVelocity φ' (ι ((s₀, X₀), c₀))) := by
    show Injective (sheetVelocity φ' (Pi.single p X₀, s₀.1))
    rw [hc.sheetVelocity_eq_fderiv hx]
    exact hc.injective_fderiv _ hx
  have hev := eventually_hasAxisValueAt (p := p) hc.isOpen hc.contDiff_height.contDiffOn hQ hιq
    (fun q ↦ q.2) (fun q ↦ by simp [ι]) (hw.comp hpt) hvel (z₀ := ⟨((s₀, X₀), c₀), hx⟩) hinj
    (c := fun q ↦ q.1.2) (continuous_snd.comp continuous_subtype_val) ?_
  · refine mem_of_superset (hU.isOpenMap_subtype_val.image_mem_nhds hev) ?_
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨{y | (y, q.1.1.1.1) ∈ V}, _, _, _, _, hV.preimage (Continuous.prodMk_left _),
      hc.member q.1.1.1, q.2, fun z hz ↦ ?_⟩
    have hzq : z = pt q := Subtype.ext hz
    rw [(hc.member q.1.1.1).sheetVelocity_eq_fderiv (x := Pi.single p q.1.1.2)
      (w := (ExtSimplex.vertex 0 : ExtSimplex 0).1) q.2, hzq]
    rw [mem_ofPred_eq] at hq
    simpa [ι, hc.sheetVelocity_eq_fderiv q.2] using hq
  · have hX : (ι ((s₀, X₀), c₀)).1 p = X₀ := by simp [ι]
    rw [hX]
    show HasAxisValueAt p Q _ (sheetVelocity φ' (Pi.single p X₀, s₀.1)) (fun u ↦ F (u, s₀.1)) X₀ c₀
    rw [hv, hF]
    exact hd _ (Prod.ext rfl (Prod.ext he rfl))

/-- **The allowed second derivatives pull back.** -/
theorem mem_axisValueSet_preimage_iff {m : ℕ} {τ : PBordSimplex 0 (n + 1) (k + (n + 1)) K m}
    (f : Fin (m + 1) → Fin (l + 1)) (hτ : τ.M = Total.map f ⁻¹' σ.M) {w' : τ.M → Mark k n}
    (hw : ∀ (z : τ.M) (z' : σ.M), z'.1 = Total.map f z.1 → w' z = w z')
    {t : ExtSimplex m} {X c : ℝ} :
    ((t, X), c) ∈ axisValueSet p Q τ w' ↔
      ((ExtSimplex.map f t, X), c) ∈ axisValueSet p Q σ w := by
  have hmem : ∀ y : Total 0 (k + (n + 1)) m, y ∈ τ.M ↔ Total.map f y ∈ σ.M := fun y ↦ by
    rw [hτ]; rfl
  simp only [axisValueSet, mem_ofPred_eq,
    show memberOverPoint τ.M t = memberOverPoint σ.M (ExtSimplex.map f t) from
      Set.ext fun y ↦ hmem _]
  refine exists₅_congr fun W₀ dom φ F sh ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h z' hz' ↦ ?_, fun h z hz ↦ ?_⟩
  · have hz : ((0 : Fin 0 → ℝ), φ (Pi.single p X, (ExtSimplex.vertex 0 : ExtSimplex 0).1), t) ∈
        τ.M := (hmem _).2 (show Total.map f _ ∈ σ.M from hz'.subst (motive := (· ∈ σ.M)) z'.2)
    exact hw ⟨_, hz⟩ z' hz' ▸ h ⟨_, hz⟩ rfl
  · have hz' : Total.map f z.1 ∈ σ.M := (hmem _).1 z.2
    rw [hw z ⟨_, hz'⟩ rfl]
    exact h ⟨_, hz'⟩ (congrArg (Total.map f) hz)

/-- **Zero is allowed** at the points of the axis where the data are in the condition. -/
theorem mem_axisValueSet_zero {s : ExtSimplex l} {X : ℝ}
    {W₀ : Set (Fin (k + (n + 1)) → ℝ)} {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (hW₀ : IsOpen W₀) (h : IsBirthChart p (memberOverPoint σ.M s ∩ {y | y.2.1 ∈ W₀}) dom φ F sh)
    (hx : (Pi.single p X, (ExtSimplex.vertex 0 : ExtSimplex 0).1) ∈ dom)
    (hd : ∀ z : σ.M, z.1 = ((0 : Fin 0 → ℝ),
        φ (Pi.single p X, (ExtSimplex.vertex 0 : ExtSimplex 0).1), s) →
      HasAxisDataAt p Q (w z)
        (sheetVelocity φ (Pi.single p X, (ExtSimplex.vertex 0 : ExtSimplex 0).1))
        (fun u ↦ F (u, (ExtSimplex.vertex 0 : ExtSimplex 0).1)) X) :
    ((s, X), 0) ∈ axisValueSet p Q σ w :=
  ⟨W₀, dom, φ, F, sh, hW₀, h, hx, fun z hz ↦ hasAxisDataAt_iff.1 (hd z hz) 0 left_mem_uIcc⟩

/-- **The allowed second derivatives are allowed in every chart** of the family. -/
theorem hasAxisValueAt_of_mem_axisValueSet (hn : 1 ≤ n) (hch : HasMemberCharts σ p)
    {s : ExtSimplex l} {X c : ℝ} (hq : ((s, X), c) ∈ axisValueSet p Q σ w)
    {M : Set (Total 0 (k + (n + 1)) l)} {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
    {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
    {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
    {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (h : IsBirthChart p M dom φ F sh)
    (hM : M ⊆ σ.M) (hx : (Pi.single p X, s.1) ∈ dom) (z : σ.M)
    (hz : z.1 = ((0 : Fin 0 → ℝ), φ (Pi.single p X, s.1), s)) :
    HasAxisValueAt p Q (w z) (sheetVelocity φ (Pi.single p X, s.1)) (fun u ↦ F (u, s.1)) X c := by
  obtain ⟨W₀, dom₀, φ₀, F₀, sh₀, hW₀, h₀, hx₀, hd⟩ := hq
  obtain ⟨V, dom', φ', F', sh', hV, hc, hx', he, hv, hF⟩ := exists_chart_near_single hW₀ h₀ hx₀
  have hpt : φ' (Pi.single p X, s.1) = φ (Pi.single p X, s.1) := by
    have hf := fun {M' dom'' φ'' F'' sh''} (g : IsBirthChart p M' dom'' φ'' F'' sh'')
        (hg : M' ⊆ σ.M) (hgx : (Pi.single p X, s.1) ∈ dom'') ↦
      (show φ'' (Pi.single p X, s.1) ∈ foldPoints σ (X, s) from
        ⟨hg ((g.mem_iff _ s).2 ⟨_, hgx, rfl⟩), g.isFoldTangent_single hn hg hgx,
          (g.part_axisDir hn hgx).trans (by simp)⟩)
    exact hch.foldPoints_eq hn (hf hc inter_subset_left hx') (hf h hM hx)
  refine h.hasAxisValueAt_transition hn hc hM inter_subset_left hx ?_ ?_
  · rw [← hpt]
    exact (hc.mem_iff _ s).2 ⟨_, hx', rfl⟩
  · rw [hv, hF]
    exact hd z (hz.trans (by rw [← hpt, he]))

namespace SteepSetting

variable {X : SSet.{0}} (S : SteepSetting p X K) (hQ : IsOpenCondition Q)
  (w : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : X.obj L), (S.family x).M → Mark k n)
  (hw : ∀ ⦃L⦄ (x : X.obj L), Continuous (w x))
  (hwmap : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : X.obj L)
    (z : (S.family (X.map f x)).M) (z' : (S.family x).M),
      z'.1 = Total.map f.unop.toOrderHom z.1 → w (X.map f x) z = w x z')
  (h₀ : ∀ ⦃L⦄ (x : X.obj L) s, ∀ z ∈ uIcc (S.lo.value x s) (S.hi.value x s),
    ((s, z), 0) ∈ axisValueSet p Q (S.family x) (w x))
  (b : NaturalFunction X)

/-- **The multiples flat enough for the data along the part of the axis, as margins.** -/
def dataMargins : SmoothMargins X ℝ :=
  flatEnoughMargins (fun _ x ↦ axisValueSet p Q (S.family x) (w x)) S.lo S.hi b
    (fun _ x ↦ isOpen_axisValueSet (hw x) hQ)
    (fun _ _ f x _ _ _ ↦
      mem_axisValueSet_preimage_iff f.unop.toOrderHom (S.family_map f x) (hwmap f x))
    h₀

end SteepSetting

end TangleGeneral.Higher
