import Canon.TangleGeneral.Higher.Proofs.Birth.DataMargins
import Canon.TangleGeneral.Higher.Proofs.Birth.MarkBall

/-!
# The marks allowed by a condition on the data along the axis

The marks and second derivatives with which the data at a point of the axis of a member lie in an
open condition form an open set, natural in the family.  So along a straight segment of marks
whose data with vanishing second derivative lie in the condition, all second derivatives near zero
are allowed at once, and these form an open set around zero, natural in the family and in the
segment.

## Main definitions

* `TangleGeneral.Higher.markValueSet p Q σ`: the allowed marks and second derivatives.
* `TangleGeneral.Higher.segmentValueSet p Q σ ζ μ μ'`: **the second derivatives allowed along
  segments of marks.**

## Main results

* `TangleGeneral.Higher.isOpen_markValueSet`: the allowed marks are open.
* `TangleGeneral.Higher.mem_markValueSet_preimage_iff`: they pull back.
* `TangleGeneral.Higher.isOpen_segmentValueSet`, `mem_segmentValueSet_preimage_iff`,
  `mem_segmentValueSet_zero`: **the margin of a segment.**
* `TangleGeneral.Higher.hasAxisValueAt_of_mem_markValueSet`: they are allowed in every chart.
-/

open Set Filter Function Canon.Bordism HigherBord CobordismGeneral
open CobordismGeneral.Generation (Coord)
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l m : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}
  {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}

/-- **The allowed marks**: with some chart of an open part of the member at the point of its axis,
the data with the second derivative lie in the condition. -/
def markValueSet (p : Fin (n + 1)) (Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop)
    (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l) :
    Set (((ExtSimplex l × ℝ) × ℝ) × Mark k n) :=
  {q | ∃ W₀ dom φ F sh, IsOpen W₀ ∧
    IsBirthChart p (memberOverPoint σ.M q.1.1.1 ∩ {y | y.2.1 ∈ W₀}) dom φ F sh ∧
    (Pi.single p q.1.1.2, (ExtSimplex.vertex 0 : ExtSimplex 0).1) ∈ dom ∧
    HasAxisValueAt p Q q.2
      (sheetVelocity φ (Pi.single p q.1.1.2, (ExtSimplex.vertex 0 : ExtSimplex 0).1))
      (fun u ↦ F (u, (ExtSimplex.vertex 0 : ExtSimplex 0).1)) q.1.1.2 q.1.2}

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}

/-- **The allowed marks of an open condition are open.** -/
theorem isOpen_markValueSet (hQ : IsOpenCondition Q) : IsOpen (markValueSet p Q σ) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro ⟨⟨⟨s₀, X₀⟩, c₀⟩, μ₀⟩ ⟨W₀, dom, φ, F₀, sh₀, hW₀, h, hx₀, hd⟩
  obtain ⟨V, dom', φ', F, sh, hV, hc, hx, -, hv, hF⟩ := exists_chart_near_single hW₀ h hx₀
  let ι : ((ExtSimplex l × ℝ) × ℝ) × Mark k n → (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) := fun q ↦
    (Pi.single p q.1.1.2, q.1.1.1.1)
  have hι : Continuous ι :=
    ((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).comp continuous_fst.fst.snd).prodMk
      (continuous_subtype_val.comp continuous_fst.fst.fst)
  have hU : IsOpen (ι ⁻¹' dom') := hc.isOpen.preimage hι
  have hιq : Continuous fun q : ι ⁻¹' dom' ↦ ι q.1 := hι.comp continuous_subtype_val
  have hvel : Continuous fun q : ι ⁻¹' dom' ↦ sheetVelocity φ' (ι q.1) :=
    ((hc.contDiffOn.continuousOn_fderiv_of_isOpen hc.isOpen (by simp)).comp_continuous hιq
      fun q ↦ q.2).clm_comp continuous_const
  have hinj : Injective (sheetVelocity φ' (ι (((s₀, X₀), c₀), μ₀))) := by
    show Injective (sheetVelocity φ' (Pi.single p X₀, s₀.1))
    rw [hc.sheetVelocity_eq_fderiv hx]
    exact hc.injective_fderiv _ hx
  have hev := eventually_hasAxisValueAt (p := p) hc.isOpen hc.contDiff_height.contDiffOn hQ hιq
    (fun q ↦ q.2) (fun q ↦ by simp [ι]) (μ := fun q ↦ q.1.2)
    (continuous_snd.comp continuous_subtype_val) hvel (z₀ := ⟨(((s₀, X₀), c₀), μ₀), hx⟩) hinj
    (c := fun q ↦ q.1.1.2) (continuous_fst.snd.comp continuous_subtype_val) ?_
  · refine mem_of_superset (hU.isOpenMap_subtype_val.image_mem_nhds hev) ?_
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨{y | (y, q.1.1.1.1.1) ∈ V}, _, _, _, _, hV.preimage (Continuous.prodMk_left _),
      hc.member q.1.1.1.1, q.2, ?_⟩
    rw [(hc.member q.1.1.1.1).sheetVelocity_eq_fderiv (x := Pi.single p q.1.1.1.2)
      (w := (ExtSimplex.vertex 0 : ExtSimplex 0).1) q.2]
    rw [mem_ofPred_eq] at hq
    simpa [ι, hc.sheetVelocity_eq_fderiv q.2] using hq
  · have hX : (ι (((s₀, X₀), c₀), μ₀)).1 p = X₀ := by simp [ι]
    rw [hX]
    show HasAxisValueAt p Q μ₀ (sheetVelocity φ' (Pi.single p X₀, s₀.1)) (fun u ↦ F (u, s₀.1)) X₀ c₀
    rw [hv, hF]
    exact hd

/-- **The allowed marks pull back.** -/
theorem mem_markValueSet_preimage_iff {τ : PBordSimplex 0 (n + 1) (k + (n + 1)) K m}
    (f : Fin (m + 1) → Fin (l + 1)) (hτ : τ.M = Total.map f ⁻¹' σ.M) {t : ExtSimplex m}
    {X c : ℝ} {μ : Mark k n} :
    (((t, X), c), μ) ∈ markValueSet p Q τ ↔
      (((ExtSimplex.map f t, X), c), μ) ∈ markValueSet p Q σ := by
  simp only [markValueSet, mem_ofPred_eq,
    show memberOverPoint τ.M t = memberOverPoint σ.M (ExtSimplex.map f t) from
      Set.ext fun y ↦ by rw [hτ]; rfl]

/-- The mark of a point where the data are in the condition is allowed with vanishing second
derivative. -/
theorem mem_markValueSet_zero {s : ExtSimplex l} {X : ℝ} {μ : Mark k n}
    {W₀ : Set (Fin (k + (n + 1)) → ℝ)} {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (hW₀ : IsOpen W₀) (h : IsBirthChart p (memberOverPoint σ.M s ∩ {y | y.2.1 ∈ W₀}) dom φ F sh)
    (hx : (Pi.single p X, (ExtSimplex.vertex 0 : ExtSimplex 0).1) ∈ dom)
    (hd : HasAxisDataAt p Q μ
      (sheetVelocity φ (Pi.single p X, (ExtSimplex.vertex 0 : ExtSimplex 0).1))
      (fun u ↦ F (u, (ExtSimplex.vertex 0 : ExtSimplex 0).1)) X) :
    (((s, X), 0), μ) ∈ markValueSet p Q σ :=
  ⟨W₀, dom, φ, F, sh, hW₀, h, hx, hasAxisDataAt_iff.1 hd 0 left_mem_uIcc⟩

/-- **The allowed marks are allowed in every chart** of the family. -/
theorem hasAxisValueAt_of_mem_markValueSet (hn : 1 ≤ n) (hch : HasMemberCharts σ p)
    {s : ExtSimplex l} {X c : ℝ} {μ : Mark k n} (hq : (((s, X), c), μ) ∈ markValueSet p Q σ)
    {M : Set (Total 0 (k + (n + 1)) l)} {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
    {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
    {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
    {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (h : IsBirthChart p M dom φ F sh)
    (hM : M ⊆ σ.M) (hx : (Pi.single p X, s.1) ∈ dom) :
    HasAxisValueAt p Q μ (sheetVelocity φ (Pi.single p X, s.1)) (fun u ↦ F (u, s.1)) X c := by
  obtain ⟨W₀, dom₀, φ₀, F₀, sh₀, hW₀, h₀, hx₀, hd⟩ := hq
  obtain ⟨V, dom', φ', F', sh', hV, hc, hx', -, hv, hF⟩ := exists_chart_near_single hW₀ h₀ hx₀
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
    exact hd

/-- **The second derivatives allowed along segments of marks** at points of the axes, with all
those between them and zero. -/
def segmentValueSet (p : Fin (n + 1)) (Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop)
    (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l) (ζ : ExtSimplex l → ℝ)
    (μ μ' : ExtSimplex l → Mark k n) : Set (ExtSimplex l × ℝ) :=
  {q | ∀ r ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
    (((q.1, ζ q.1), r.2 * q.2), lineMark (μ q.1) (μ' q.1) r.1) ∈ markValueSet p Q σ}

variable {ζ : ExtSimplex l → ℝ} {μ μ' : ExtSimplex l → Mark k n}

/-- **They form an open set.** -/
theorem isOpen_segmentValueSet (hQ : IsOpenCondition Q) (hζ : Continuous ζ) (hμ : Continuous μ)
    (hμ' : Continuous μ') : IsOpen (segmentValueSet p Q σ ζ μ μ') := by
  refine isOpen_iff_mem_nhds.2 fun q hq ↦
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun r hr ↦ ?_
  have hs : Continuous fun z : (ExtSimplex l × ℝ) × (ℝ × ℝ) ↦ z.1.1 := continuous_fst.fst
  refine (Continuous.continuousAt ?_).eventually ((isOpen_markValueSet hQ).mem_nhds (hq r hr))
  exact ((hs.prodMk (hζ.comp hs)).prodMk (continuous_snd.snd.mul continuous_fst.snd)).prodMk
    (continuous_lineMark (hμ.comp hs) (hμ'.comp hs) continuous_snd.fst)

/-- **They pull back.** -/
theorem mem_segmentValueSet_preimage_iff {τ : PBordSimplex 0 (n + 1) (k + (n + 1)) K m}
    (f : Fin (m + 1) → Fin (l + 1)) (hτ : τ.M = Total.map f ⁻¹' σ.M) {ζ' : ExtSimplex m → ℝ}
    {ν ν' : ExtSimplex m → Mark k n} {t : ExtSimplex m} (hζ : ζ' t = ζ (ExtSimplex.map f t))
    (hν : ν t = μ (ExtSimplex.map f t)) (hν' : ν' t = μ' (ExtSimplex.map f t)) {c : ℝ} :
    (t, c) ∈ segmentValueSet p Q τ ζ' ν ν' ↔
      (ExtSimplex.map f t, c) ∈ segmentValueSet p Q σ ζ μ μ' := by
  simp only [segmentValueSet, mem_ofPred_eq, hζ, hν, hν',
    mem_markValueSet_preimage_iff f hτ]

/-- **Zero is allowed** where the segment has its marks allowed. -/
theorem mem_segmentValueSet_zero {s : ExtSimplex l}
    (h : ∀ t, (((s, ζ s), 0), lineMark (μ s) (μ' s) t) ∈ markValueSet p Q σ) :
    (s, 0) ∈ segmentValueSet p Q σ ζ μ μ' := fun r _ ↦ by
  show (((s, ζ s), r.2 * 0), _) ∈ _
  rw [mul_zero]
  exact h r.1

/-- **All marks of the segment have the data** at the second derivatives allowed along it. -/
theorem mem_markValueSet_of_mem_segmentValueSet {s : ExtSimplex l} {c : ℝ}
    (h : (s, c) ∈ segmentValueSet p Q σ ζ μ μ') {t : ℝ} {c' : ℝ} (hc' : c' ∈ uIcc 0 c) :
    (((s, ζ s), c'), lineMark (μ s) (μ' s) t) ∈ markValueSet p Q σ := by
  rw [← segment_eq_uIcc, segment_eq_image] at hc'
  obtain ⟨r, hr, rfl⟩ := hc'
  rcases le_or_gt t 0 with ht | ht
  · simpa [lineMark_of_nonpos _ _ ht, lineMark_of_nonpos _ _ (le_refl (0 : ℝ))] using
      h (0, r) ⟨⟨le_rfl, zero_le_one⟩, hr⟩
  rcases le_or_gt 1 t with ht' | ht'
  · simpa [lineMark_of_one_le _ _ ht', lineMark_of_one_le _ _ (le_refl (1 : ℝ))] using
      h (1, r) ⟨⟨zero_le_one, le_rfl⟩, hr⟩
  · simpa using h (t, r) ⟨⟨ht.le, ht'.le⟩, hr⟩

end TangleGeneral.Higher

end
