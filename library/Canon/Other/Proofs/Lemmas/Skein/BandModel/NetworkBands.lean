import Canon.Other.Proofs.Lemmas.Skein.BandModel.Network

/-!
# Bands along the pieces of a network

Given small squares at the crossings of a network, each piece of a segment between two
consecutive crossings carries a thin band that near its ends is a straight strip of the squares,
and these bands and squares form a band graph.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein.BandModel

/-- The component of a point along a side of the square is bounded by its coordinates. -/
theorem abs_le_of_mem_vertexSquare {k : Fin 4} {a b : ℝ}
    (h : a • sideVec k + b • sideVec (k + 1) ∈ vertexSquare) : |a| ≤ 1 := by
  have h0 := h 0
  have h1 := h 1
  fin_cases k <;> simp [sideVec, quarterTurn, axisVec] at h0 h1 <;> assumption

theorem outPort_eq (k : Fin 4) (w : ℝ) (p : Plane) :
    outPort k w p = (1 + p 0) • sideVec k + (w * p 1) • sideVec (k + 1) := by
  simp [outPort, quarterTurn_eq]

theorem inPort_eq (k : Fin 4) (w l : ℝ) (p : Plane) :
    inPort k w l p = (1 + (l - p 0)) • sideVec k + (-(w * p 1)) • sideVec (k + 1) := by
  simp [inPort, quarterTurn_eq]

theorem isOpen_openSquare (ρ : ℝ) : IsOpen (openSquare ρ) := by
  simp only [openSquare, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

theorem smul_sideVec_mem_vertexBox {k : Fin 4} {x : ℝ} (h : |x| < 3) :
    x • sideVec k ∈ vertexBox := fun i => by
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_left (abs_sideVec_le k i) (abs_nonneg x)).trans_lt (by simpa using h)

theorem isCompact_vertexSquare : IsCompact vertexSquare := by
  refine Metric.isCompact_of_isClosed_isBounded ?_
    ((Metric.isBounded_closedBall (x := (0 : Plane)) (r := 2)).subset fun p hp => ?_)
  · simp only [vertexSquare, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  · rw [mem_closedBall_zero_iff]
    refine (abs_le_of_sq_le_sq ?_ (by norm_num)).trans' (le_abs_self _)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    nlinarith [hp 0, hp 1, abs_nonneg (p 0), abs_nonneg (p 1)]

/-- The chain rule for the Jacobian determinant of maps of the plane. -/
theorem det_fderiv_comp {f g : Plane → Plane} {p : Plane} (hf : DifferentiableAt ℝ f (g p))
    (hg : DifferentiableAt ℝ g p) :
    LinearMap.det (fderiv ℝ (f ∘ g) p).toLinearMap =
      LinearMap.det (fderiv ℝ f (g p)).toLinearMap * LinearMap.det (fderiv ℝ g p).toLinearMap := by
  rw [fderiv_comp p hf hg]
  exact LinearMap.det_comp _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F}

/-- A positive patch composed with an affine map of positive determinant. -/
theorem IsPositivePatch.comp_affineFrame {f : Plane → F} {t : Set Plane}
    (hf : IsPositivePatch o t f) (ht : IsOpen t) (v a b : Plane) (hab : 0 < area a b) :
    IsPositivePatch o (affineFrame v a b ⁻¹' t) (f ∘ affineFrame v a b) :=
  hf.comp ht (ht.preimage (contDiff_affineFrame v a b).continuous)
    (contDiff_affineFrame v a b).contDiffOn (mapsTo_preimage _ _)
    (injective_affineFrame hab.ne').injOn fun p _ => by rwa [det_fderiv_affineFrame]

namespace Network

variable (N : Network o)

/-- Along one piece between crossings, with squares `D₀` and `D₁` at its ends in which the piece
runs along the axes, there is a strip that continues both squares. -/
theorem exists_pieceStrip (k : Fin N.size) {s₀ s₁ c : ℝ} (hc : 0 < c) (h5 : 5 * c ≤ s₁ - s₀)
    (hs₀ : (N.seg k).lo ≤ s₀) (hs₁ : s₁ ≤ (N.seg k).hi) {D₀ D₁ : Plane → F}
    (hD₀ : IsPositivePatch o vertexBox D₀) (hD₁ : IsPositivePatch o vertexBox D₁) {k₀ k₁ : Fin 4}
    (hax₀ : ∀ x : ℝ, |x| < 3 → D₀ (x • sideVec k₀) = (N.seg k).point (s₀ + c * x))
    (hax₁ : ∀ x : ℝ, |x| < 3 → D₁ (x • sideVec k₁) = (N.seg k).point (s₁ - c * x)) :
    ∃ (B : Plane → Plane) (V : Set Plane), IsOpen V ∧ ContDiffOn ℝ ∞ B V ∧ InjOn B V ∧
      (∀ p ∈ V, 0 < LinearMap.det (fderiv ℝ B p).toLinearMap) ∧
      (∀ t ∈ Icc (-(1 / 2) : ℝ) ((s₁ - s₀) / c - 2 + 1 / 2),
        axisPoint t ∈ V ∧ B (axisPoint t) = (N.seg k).line (s₀ + c * (1 + t))) ∧
      (∀ p ∈ V, p 0 < 1 / 2 → (N.seg k).chart (B p) =
        D₀ ((1 + p 0) • sideVec k₀ + p 1 • sideVec (k₀ + 1))) ∧
      ∀ p ∈ V, (s₁ - s₀) / c - 2 - 1 / 2 < p 0 → (N.seg k).chart (B p) =
        D₁ ((1 + ((s₁ - s₀) / c - 2 - p 0)) • sideVec k₁ + (-p 1) • sideVec (k₁ + 1)) := by
  set L := (s₁ - s₀) / c - 2 with hLdef
  have hL : 3 ≤ L := by
    have : 5 ≤ (s₁ - s₀) / c := (le_div_iff₀ hc).2 h5
    linarith
  have hlen : c * (L + 2) = s₁ - s₀ := by rw [hLdef]; field_simp; ring
  set S := N.seg k
  set P₀ := affineFrame (sideVec k₀) (sideVec k₀) (sideVec (k₀ + 1))
  set P₁ := affineFrame ((1 + L) • sideVec k₁) (-sideVec k₁) (-sideVec (k₁ + 1))
  have hP₀ : ∀ p : Plane, P₀ p = (1 + p 0) • sideVec k₀ + p 1 • sideVec (k₀ + 1) := fun p => by
    simp [P₀, affineFrame, add_smul]
  have hP₁ : ∀ p : Plane,
      P₁ p = (1 + (L - p 0)) • sideVec k₁ + (-p 1) • sideVec (k₁ + 1) := fun p => by
    simp only [P₁, affineFrame]; module
  have hf₀ : IsPositivePatch o (P₀ ⁻¹' vertexBox) (D₀ ∘ P₀) :=
    hD₀.comp_affineFrame isOpen_vertexBox _ _ _ (by rw [area_sideVec]; exact one_pos)
  have hf₁ : IsPositivePatch o (P₁ ⁻¹' vertexBox) (D₁ ∘ P₁) := by
    refine hD₁.comp_affineFrame isOpen_vertexBox _ _ _ ?_
    have : area (-sideVec k₁) (-sideVec (k₁ + 1)) = area (sideVec k₁) (sideVec (k₁ + 1)) := by
      simp [area]
    rw [this, area_sideVec]; exact one_pos
  have ho₀ : IsOpen (P₀ ⁻¹' vertexBox) := isOpen_vertexBox.preimage
      (contDiff_affineFrame _ _ _).continuous
  have ho₁ : IsOpen (P₁ ⁻¹' vertexBox) := isOpen_vertexBox.preimage
      (contDiff_affineFrame _ _ _).continuous
  set U₀ : Set Plane := (P₀ ⁻¹' vertexBox ∩ (D₀ ∘ P₀) ⁻¹' S.chart.target) ∩ {p | -1 < p 0 ∧ p 0 < 2}
  set U₁ : Set Plane :=
    (P₁ ⁻¹' vertexBox ∩ (D₁ ∘ P₁) ⁻¹' S.chart.target) ∩ {p | L - 2 < p 0 ∧ p 0 < L + 1}
  have hwin : ∀ a b : ℝ, IsOpen {p : Plane | a < p 0 ∧ p 0 < b} := fun a b =>
    (isOpen_lt (f := fun _ => a) (g := fun p : Plane => p 0) continuous_const (by fun_prop)).inter
      (isOpen_lt (f := fun p : Plane => p 0) (g := fun _ => b) (by fun_prop) continuous_const)
  have hU₀ : IsOpen U₀ :=
    (hf₀.smooth.continuousOn.isOpen_inter_preimage ho₀ S.chart.open_target).inter (hwin _ _)
  have hU₁ : IsOpen U₁ :=
    (hf₁.smooth.continuousOn.isOpen_inter_preimage ho₁ S.chart.open_target).inter (hwin _ _)
  -- the two squares run along the line
  have hpt₀ : ∀ t : ℝ, -1 < t → t < 2 → P₀ (axisPoint t) ∈ vertexBox ∧
      s₀ + c * (1 + t) ∈ Icc S.lo S.hi ∧
      D₀ (P₀ (axisPoint t)) = S.point (s₀ + c * (1 + t)) := fun t h1 h2 => by
    have hlt : |1 + t| < 3 := abs_lt.2 ⟨by linarith, by linarith⟩
    rw [hP₀, show ((axisPoint t) 0) = t by simp, show ((axisPoint t) 1) = 0 by simp, zero_smul,
      add_zero]
    exact ⟨smul_sideVec_mem_vertexBox hlt, ⟨by nlinarith, by nlinarith⟩, hax₀ _ hlt⟩
  have hpt₁ : ∀ t : ℝ, L - 2 < t → t < L + 1 → P₁ (axisPoint t) ∈ vertexBox ∧
      s₀ + c * (1 + t) ∈ Icc S.lo S.hi ∧
      D₁ (P₁ (axisPoint t)) = S.point (s₀ + c * (1 + t)) := fun t h1 h2 => by
    have hlt : |1 + (L - t)| < 3 := abs_lt.2 ⟨by linarith, by linarith⟩
    rw [hP₁, show ((axisPoint t) 0) = t by simp, show ((axisPoint t) 1) = 0 by simp, neg_zero,
      zero_smul, add_zero]
    refine ⟨smul_sideVec_mem_vertexBox hlt, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [hax₁ _ hlt]
    congr 1; linear_combination -hlen
  have hline : ∀ t : ℝ,
      (S.start + (s₀ + c) • S.dir) + t • (c • S.dir) = S.line (s₀ + c * (1 + t)) := fun t => by
    unfold Segment.line; module
  have hax : ∀ t : ℝ, (axisPoint t ∈ U₀ →
      (S.chart.symm ∘ (D₀ ∘ P₀)) (axisPoint t) = (S.start + (s₀ + c) • S.dir) + t • (c • S.dir)) ∧
      (axisPoint t ∈ U₁ →
      (S.chart.symm ∘ (D₁ ∘ P₁)) (axisPoint t) =
        (S.start + (s₀ + c) • S.dir) + t • (c • S.dir)) := fun t => by
    constructor
    · intro h
      obtain ⟨-, hI, heq⟩ := hpt₀ t (by simpa using h.2.1) (by simpa using h.2.2)
      rw [hline, comp_apply, comp_apply, heq]
      exact S.chart.left_inv (S.line_mem _ hI)
    · intro h
      obtain ⟨-, hI, heq⟩ := hpt₁ t (by simpa using h.2.1) (by simpa using h.2.2)
      rw [hline, comp_apply, comp_apply, heq]
      exact S.chart.left_inv (S.line_mem _ hI)
  obtain ⟨B, V, hV, hBax, hBsm, hBinj, hBdet, hB0, hB1⟩ := exists_strip
    (p₀ := S.start + (s₀ + c) • S.dir) (u := c • S.dir) (smul_ne_zero hc.ne' S.dir_ne) hL hU₀ hU₁
    (fun t ht => by
      obtain ⟨hm, hI, heq⟩ := hpt₀ t (by linarith [ht.1]) (by linarith [ht.2])
      refine ⟨⟨hm, ?_⟩, by simp; constructor <;> linarith [ht.1, ht.2]⟩
      show D₀ (P₀ (axisPoint t)) ∈ S.chart.target
      rw [heq]; exact S.chart.map_source (S.line_mem _ hI))
    (fun t ht => by
      obtain ⟨hm, hI, heq⟩ := hpt₁ t (by linarith [ht.1]) (by linarith [ht.2])
      refine ⟨⟨hm, ?_⟩, by simp; constructor <;> linarith [ht.1, ht.2]⟩
      show D₁ (P₁ (axisPoint t)) ∈ S.chart.target
      rw [heq]; exact S.chart.map_source (S.line_mem _ hI))
    ((S.isPlaneChart.contDiffOn_symm_comp hf₀).mono inter_subset_left)
    ((S.isPlaneChart.contDiffOn_symm_comp hf₁).mono inter_subset_left)
    (fun t => (hax t).1) (fun t => (hax t).2)
    (fun p hp => S.isPlaneChart.det_symm_comp_pos hf₀ ho₀ hp.1.1 hp.1.2)
    (fun p hp => S.isPlaneChart.det_symm_comp_pos hf₁ ho₁ hp.1.1 hp.1.2)
  refine ⟨B, V, hV, hBsm, hBinj, hBdet, fun t ht => ⟨(hBax t ht).1, (hBax t ht).2.trans (hline t)⟩,
    fun p hp h => ?_, fun p hp h => ?_⟩
  · obtain ⟨hmem, heq⟩ := hB0 p hp h
    rw [heq, comp_apply, S.chart.right_inv hmem.1.2, comp_apply, hP₀]
  · obtain ⟨hmem, heq⟩ := hB1 p hp h
    rw [heq, comp_apply, S.chart.right_inv hmem.1.2, comp_apply, hP₁]

end Network

end Canon.Skein.BandModel
