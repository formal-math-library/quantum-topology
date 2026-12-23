import Canon.TangleGeneral.Continuous.Proofs.Marked.Open
import Canon.TangleGeneral.Higher.Proofs.Classes.Frames
import Canon.TangleGeneral.Higher.Proofs.Classes.Slope.Frames
import Canon.TangleGeneral.Higher.Proofs.Members

/-!
# The slope classes of marked points

In an orthonormal frame at a point the horizontal coordinates of the vectors, each multiplied by
the exponential of half its weight, are recorded with the values of the covectors; the slope class
of a matrix asks the data of all these frames to lie in its class.  These are open conditions on
marked points, kept by increasing affine changes of the coordinates and lying between two steps of
the filtration, and those of countably many matrices of positive determinant cover the step.

## Main definitions

* `TangleGeneral.Higher.normalFrame t f`: the normalised horizontal coordinates of a frame.
* `TangleGeneral.Higher.slopeCondition k n g j`: the slope class of marked points.

## Main results

* `TangleGeneral.Higher.isOpenCondition_slopeCondition`: openness.
* `TangleGeneral.Higher.filtrationCondition_le_slopeCondition`,
  `slopeCondition_le_filtrationCondition`: the steps around it.
* `TangleGeneral.Higher.exists_countable_isCoveredBy_slopeCondition`: the cover of the step.
-/

open Set Filter Module Canon.Bordism CobordismGeneral
open TangleGeneral.FramedFunctions (HasDataAt)
open scoped Topology Matrix

noncomputable section

namespace TangleGeneral.Higher

variable {k n j : ℕ} {g : Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {U : Set (Canon.Bordism.Ambient (k + (n + 1)))} {e : Canon.Bordism.Ambient (k + (n + 1))}
  {w : Mark k n} {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}

/-- The horizontal coordinates of a frame normalised by weights. -/
def normalFrame (t : Fin (k + (n + 1)) → ℝ) (f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1))
    (i : Fin (n + 1)) : Fin (k + n) → ℝ :=
  horizontal k n fun a ↦ Real.exp (t a / 2) * coordVector (f i) a

/-- The values of the covectors on a frame and its normalised horizontal coordinates. -/
def slopeLabels (w : Mark k n) (f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) :
    FramedLabel (k + n) n :=
  (readLabels w f, normalFrame w.2.2 f)

/-- The data of all orthonormal frames at the point lie in the slope class. -/
def HasSlopeData (g : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (j : ℕ)
    (U : Set (Canon.Bordism.Ambient (k + (n + 1)))) (e : Canon.Bordism.Ambient (k + (n + 1)))
    (w : Mark k n) : Prop :=
  ∀ f, IsOrthoFrame w.2.1 f →
    HasDataAt (IsSlopeStep g j) (prependTimesEquiv k (n + 1) '' U) (prependTimesEquiv k (n + 1) e)
      (f, slopeLabels w f)

/-- The labels after a change of scales are those before it in the frame with the scales undone. -/
theorem slopeLabels_changePoint {a : Fin (k + (n + 1)) → ℝ} (ha : ∀ i, 0 < a i) (w : Mark k n)
    (f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) :
    slopeLabels w (fun i ↦ changePoint a⁻¹ 0 (f i)) = slopeLabels (w.scale a) f :=
  Prod.ext (readLabels_changePoint w f) <| funext fun i ↦ congrArg (horizontal k n) <|
    funext fun p ↦ by
      simp only [coordVector_changePoint, Mark.scale, Pi.inv_apply]
      rw [sub_div, Real.exp_sub, show 2 * Real.log (a p) / 2 = Real.log (a p) by ring,
        Real.exp_log (ha p)]
      ring

/-- **The slope class of a matrix** at the step of index `j`, as a condition on marked points. -/
def slopeCondition (k n : ℕ) (g : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (j : ℕ) :
    Continuous.MarkCondition k (n + 1) (Mark k n) where
  Good := HasSlopeData g j
  scale := Mark.scale
  good_congr h hd f hf := hasDataAt_congr_nhds h (hd f hf)
  scale_one := (filtrationCondition k n j).scale_one
  continuous_scale := (filtrationCondition k n j).continuous_scale
  good_affine _ _ ha hd f hf :=
    slopeLabels_changePoint ha _ f ▸ hasDataAt_changePoint
      (fun _ _ _ hc hH hC hl h ↦ h.of_smul hc hH hC hl) ha (hd _ (hf.changePoint ha))

/-- The labels vary continuously with mark and frame. -/
theorem continuous_slopeLabels :
    Continuous fun p : Mark k n × (Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) ↦
      slopeLabels p.1 p.2 := by
  have hc : ∀ i, Continuous fun p : Mark k n × (Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) ↦
      coordVector (k := k) (p.2 i) := fun i ↦ continuous_snd.comp
    ((prependTimesEquiv k (n + 1)).symm.continuous.comp
      ((continuous_apply i).comp continuous_snd))
  refine Continuous.prodMk (continuous_pi fun a ↦ continuous_pi fun i ↦
    ((continuous_apply a).comp continuous_fst.fst).dotProduct (hc i)) (continuous_pi fun i ↦
      (horizontal k n).continuous.comp (continuous_pi fun a ↦ ?_))
  exact (Real.continuous_exp.comp
    (((continuous_apply a).comp continuous_fst.snd.snd).div_const 2)).mul
      ((continuous_apply a).comp (hc i))

/-- **The slope classes are open** in every continuous family. -/
theorem isOpenCondition_slopeCondition (g : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (j : ℕ) :
    (slopeCondition k n g j).IsOpenCondition := fun _ _ _ hS _ hu ↦
  isOpen_setOf_forall_hasDataAt (isOpenCondition_isSlopeStep g j) hS hu
    (continuous_slopeLabels.comp ((hu.comp continuous_fst).prodMk continuous_snd))

/-- The step before lies in the slope class. -/
theorem filtrationCondition_le_slopeCondition (h : (filtrationCondition k n j).Good U e w) :
    (slopeCondition k n g j).Good U e w := fun f hf c hc hcrit ↦
  Or.inl (CriticalData.IsInFiltration.congr (J := criticalData c (readLabels w f)) rfl rfl
    (fun _ _ ↦ rfl) (h f hf c hc hcrit))

/-- The slope class lies in the step. -/
theorem slopeCondition_le_filtrationCondition (h : (slopeCondition k n g j).Good U e w) :
    (filtrationCondition k n (j + 1)).Good U e w := fun f hf c hc hcrit ↦
  CriticalData.IsInFiltration.congr (J := slopeData g (criticalData c (slopeLabels w f))) rfl rfl
    (fun _ _ ↦ rfl) (h f hf c hc hcrit).isInFiltration

/-- The normalised horizontal coordinates of an orthonormal horizontal frame are independent. -/
theorem linearIndependent_normalFrame {G : InnerProduct (k + (n + 1))} (hf : IsOrthoFrame G f)
    (hlast : ∀ i, coordVector (f i) (Fin.last (k + n)) = 0) (t : Fin (k + (n + 1)) → ℝ) :
    LinearIndependent ℝ (normalFrame (k := k) t f) := by
  refine Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_
  have h0 : ∑ b, c b • coordVector (k := k) (f b) = 0 := funext fun a ↦ by
    induction a using Fin.lastCases with
    | last => simp [Finset.sum_apply, hlast]
    | cast a =>
      have h := congrFun hc a
      simp only [normalFrame, horizontal, Finset.sum_apply, Pi.smul_apply,
        ContinuousLinearMap.coe_pi', ContinuousLinearMap.proj_apply, smul_eq_mul,
        Pi.zero_apply] at h
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      refine (mul_eq_zero.1 ((Finset.mul_sum _ _ _).trans ?_)).resolve_left
        (Real.exp_pos (t a.castSucc / 2)).ne'
      exact (Finset.sum_congr rfl fun b _ ↦ mul_left_comm _ _ _).trans h
  have h := weightedDot_sum_left (g := G) c (fun b ↦ coordVector (k := k) (f b))
    (coordVector (f i))
  rw [h0] at h
  simp only [hf.weightedDot_eq] at h
  simpa [weightedDot] using h.symm

/-- The labels in a combined frame are combined by the same matrix. -/
theorem slopeLabels_combination (w : Mark k n) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) :
    slopeLabels w (fun a ↦ ∑ b, M a b • f b) =
      (fun a ↦ M *ᵥ readLabels w f a, fun a ↦ ∑ b, M a b • normalFrame w.2.2 f b) :=
  Prod.ext (readLabels_combination w M f) <| funext fun i ↦ by
    show horizontal k n _ = ∑ b, M i b • horizontal k n _
    rw [← Finset.sum_congr rfl fun b _ ↦ (horizontal k n).map_smul (M i b) _, ← map_sum]
    refine congrArg _ (funext fun a ↦ ?_)
    simp only [coordVector_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ mul_left_comm _ _ _

/-- The last time of the vectors of a chart at a critical point vanishes. -/
private theorem coordVector_last_eq_zero {A : Set (Canon.Bordism.Ambient (n + 1))}
    {x : Canon.Bordism.Ambient (n + 1)} {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)}
    (hc : IsFrameChart A x f c) (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0)
    (i : Fin (n + 1)) : coordVector (k := k) (f i) (Fin.last (k + n)) = 0 := by
  have h := congrFun (hc.fderiv_snd (Pi.single i (1 : ℝ))) (Fin.last n)
  rw [fderiv_pi fun a ↦ differentiableAt_pi.1 (hc.contDiffAt_snd.differentiableAt (by simp)) a,
    ContinuousLinearMap.coe_pi'] at h
  simp only [hcrit, _root_.zero_apply] at h
  rw [coordVector_eq_append, ← Fin.natAdd_last, Fin.append_right]
  simpa [Finset.sum_apply, Pi.single_apply, ite_apply] using h.symm

/-- The vectors of a chart at a point of a fibrewise submanifold with independent vectors span its
tangent space there. -/
private theorem span_range_eq_span_tangentConeAt {P : Type*} [TopologicalSpace P] {N : ℕ}
    {S : Set (((Fin N → ℝ) × (Fin (n + 1) → ℝ)) × P)} (hS : IsFibrewiseSubmanifold (n + 1) S)
    (p : S) {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)}
    (hc : IsFrameChart (inclLinear (n + 1) N '' {y | (y, p.1.2) ∈ S})
      (inclLinear (n + 1) N p.1.1) f c) (hf : LinearIndependent ℝ f) :
    Submodule.span ℝ (range f) = Submodule.span ℝ (tangentConeAt ℝ
      (inclLinear (n + 1) N '' {y | (y, p.1.2) ∈ S}) (inclLinear (n + 1) N p.1.1)) := by
  have hT := tangentConeAt_image (inclLinear (n + 1) N) (projLinear (n + 1) N)
    (fun x ↦ projLinear_inclLinear x) {y | (y, p.1.2) ∈ S} p.1.1
  have hfin : finrank ℝ (Submodule.span ℝ (tangentConeAt ℝ
      (inclLinear (n + 1) N '' {y | (y, p.1.2) ∈ S}) (inclLinear (n + 1) N p.1.1))) ≤ n + 1 := by
    rw [hT, ← ContinuousLinearMap.coe_coe, Submodule.span_image]
    exact (Submodule.finrank_map_le _ _).trans (hS.finrank_span_tangentConeAt p.2).le
  have : FiniteDimensional ℝ (Submodule.span ℝ (tangentConeAt ℝ
      (inclLinear (n + 1) N '' {y | (y, p.1.2) ∈ S}) (inclLinear (n + 1) N p.1.1))) := by
    rw [hT, ← ContinuousLinearMap.coe_coe, Submodule.span_image]
    infer_instance
  exact Submodule.eq_of_le_of_finrank_le
    (Submodule.span_mono (range_subset_iff.2 (mem_tangentConeAt_of_isFrameChart hc)))
    (by rwa [finrank_span_eq_card hf, Fintype.card_fin])

/-- **Countably many slope classes cover a step**, at the points of submanifolds. -/
theorem exists_countable_isCoveredBy_slopeCondition (k n : ℕ) :
    ∃ D : Set (Matrix (Fin (k + n)) (Fin (k + n)) ℝ), D.Countable ∧ D.Nonempty ∧
      (∀ g ∈ D, 0 < g.det) ∧ ∀ j, (filtrationCondition k n (j + 1)).IsCoveredBy
        fun g : D ↦ slopeCondition k n g j := by
  obtain ⟨D, hD, hne, hdet, hex⟩ := exists_countable_isSlopeStep k n
  refine ⟨D, hD, hne, hdet, fun j P _ S hS p w hw ↦ ?_⟩
  let T := prependTimesEquiv k (n + 1)
  set U := inclLinear (k + (n + 1)) 0 '' {y | (y, p.1.2) ∈ S} with hU
  set e := inclLinear (k + (n + 1)) 0 p.1.1 with he
  by_cases hex' : ∃ f c, IsOrthoFrame w.2.1 f ∧ IsFrameChart (T '' U) (T e) f c ∧
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0
  swap
  · exact ⟨⟨_, hne.some_mem⟩, fun f hf c hc hcrit ↦ absurd ⟨f, c, hf, hc, hcrit⟩ hex'⟩
  obtain ⟨f, c, hf, hc, hcrit⟩ := hex'
  have hd := hw f hf c hc hcrit
  rw [criticalData_eq_ofJet hc.contDiffAt_snd] at hd
  obtain ⟨g, hg, hgd⟩ := hex j ⟨_, chartJet_symm hc.contDiffAt_snd (slopeLabels w f)⟩
    (CriticalData.IsInFiltration.congr (J := ofJet (chartJet c (readLabels w f))) rfl rfl
      (fun _ _ ↦ rfl) hd)
    (linearIndependent_normalFrame hf (coordVector_last_eq_zero hc hcrit) w.2.2)
  refine ⟨⟨g, hg⟩, fun f' hf' c' hc' hcrit' ↦ ?_⟩
  -- the same set in the coordinates of the frames
  let E := prependCoordsEquiv k (n + 1) 0
  let S' : Set (((Fin (k + 0) → ℝ) × (Fin (n + 1) → ℝ)) × P) := Prod.map E.symm id ⁻¹' S
  let p' : S' := ⟨(E p.1.1, p.1.2), by
    show (E.symm (E p.1.1), p.1.2) ∈ S
    rw [E.symm_apply_apply]
    exact p.2⟩
  have hpt : T e = inclLinear (n + 1) (k + 0) p'.1.1 :=
    FramedFunctions.prependTimesEquiv_inclLinear _
  have hset : T '' U = inclLinear (n + 1) (k + 0) '' {y | (y, p'.1.2) ∈ S'} := by
    rw [hU, image_image]
    simp only [T, FramedFunctions.prependTimesEquiv_inclLinear]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨E x, by show (E.symm (E x), p.1.2) ∈ S; rw [E.symm_apply_apply]; exact hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨E.symm x, hx, congrArg _ (E.apply_symm_apply x)⟩
  have hS' := hS.preimage_continuousLinearEquiv E.symm
  have hone : HasDataAt (IsSlopeStep g j) (T '' U) (T e) (f, slopeLabels w f) := by
    rw [← criticalData_eq_ofJet hc.contDiffAt_snd] at hgd
    rw [hset, hpt] at hc ⊢
    exact FramedFunctions.hasDataAt_of_isFrameChart
      (isOpenCondition_isSlopeStep g j).isKernelDetermined hS' p' hf.linearIndependent hc hcrit hgd
  -- the frames of one tangent space
  have hspan : Submodule.span ℝ (range f) = Submodule.span ℝ (tangentConeAt ℝ (T '' U) (T e)) := by
    rw [hset, hpt] at hc ⊢
    exact span_range_eq_span_tangentConeAt hS' p' hc hf.linearIndependent
  obtain ⟨M, hM, rfl⟩ := hf.exists_orthogonal hf' fun a ↦
    hspan.symm ▸ Submodule.subset_span (mem_tangentConeAt_of_isFrameChart hc' a)
  have h := hasDataAt_isSlopeStep_orthogonal hM hone c' hc' hcrit'
  rwa [← slopeLabels_combination] at h

end TangleGeneral.Higher
