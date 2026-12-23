import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossLabel
import Canon.TangleGeneral.Higher.Proofs.Birth.Param
import Canon.TangleGeneral.Higher.Proofs.Birth.ScaleMargins

/-!
# Members with no vertical vector near their axis

A member contains no vertical vector at the points of its axis.  A point whose rows and last time
are those of the point of the axis over it is this point, so by compactness no point of a core
whose rows and last time are near enough those of the axis has a vertical tangent vector.  How
near is a margin, natural, open and closed downwards.  A contraction across the axis brings rows
and last time nearer, so within the margin the sources of the contracted points miss the vertical.

## Main definitions

* `TangleGeneral.Higher.axisGap p y a`: the distance in the rows and the last time.
* `TangleGeneral.Higher.IsFreeNearAxis p σ Z s r`: no vertical vector as near as `r`.
* `TangleGeneral.Higher.SteepSetting.nearMargins`: the margins.

## Main results

* `TangleGeneral.Higher.IsFreeNearAxis.of_map`: it follows maps which keep the vertical.
* `TangleGeneral.Higher.acrossSource_eq_update`: sources are scaled points.
* `TangleGeneral.Higher.axisGap_acrossSource_le`: sources are nearer.
* `TangleGeneral.Higher.missesVertical_of_isFreeNearAxis`: the labels follow the contraction.
-/

open CategoryTheory Opposite Set Filter Function HigherBord
open CobordismGeneral.Generation
open TangleGeneral.Continuous (Plane markProj)
open HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart points)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l m : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}

/-- The distance of two points in the rows and the last time. -/
def axisGap (p : Fin (n + 1)) (y a : Fin (k + (n + 1)) → ℝ) : ℝ :=
  max ‖readRows p (horizontal k n (y - a))‖ |y (Fin.last (k + n)) - a (Fin.last (k + n))|

/-- It is continuous. -/
theorem continuous_axisGap (p : Fin (n + 1)) :
    Continuous fun z : (Fin (k + (n + 1)) → ℝ) × (Fin (k + (n + 1)) → ℝ) ↦
      axisGap p z.1 z.2 :=
  (continuous_norm.comp ((readRows p).continuous.comp
    ((horizontal k n).continuous.comp (continuous_fst.sub continuous_snd)))).max
    (((continuous_apply _).comp continuous_fst).sub
      ((continuous_apply _).comp continuous_snd)).abs

/-- **No vertical vector as near as `r`**: at a point of the core with rows and last time at most
`r` from a point of the fold in the core over it, the vertical vector is not tangent. -/
def IsFreeNearAxis (p : Fin (n + 1)) (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
    (Z : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)) (s : ExtSimplex l) (r : ℝ) : Prop :=
  ∀ y, ((0 : Fin 0 → ℝ), y, s) ∈ σ.M → (y, s) ∈ Z →
    ∀ a ∈ foldPoints σ (y (axisDir k n), s), (a, s) ∈ Z → axisGap p y a ≤ r →
      lastUnit k n ∉ verticalCoords σ.M ((0 : Fin 0 → ℝ), y, s)

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
  {Z : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)} {s : ExtSimplex l}

/-- It is kept by smaller distances. -/
theorem IsFreeNearAxis.anti {r r' : ℝ} (h : IsFreeNearAxis p σ Z s r) (hle : r' ≤ r) :
    IsFreeNearAxis p σ Z s r' :=
  fun y hy hyZ a ha haZ hg ↦ h y hy hyZ a ha haZ (hg.trans hle)

/-- It pulls back. -/
theorem isFreeNearAxis_preimage_iff {τ : PBordSimplex 0 (n + 1) (k + (n + 1)) K m}
    (f : Fin (m + 1) → Fin (l + 1)) (hτ : τ.M = Total.map f ⁻¹' σ.M) (t : ExtSimplex m) (r : ℝ) :
    IsFreeNearAxis p τ ((fun q ↦ (q.1, ExtSimplex.map f q.2)) ⁻¹' Z) t r ↔
      IsFreeNearAxis p σ Z (ExtSimplex.map f t) r := by
  refine forall_congr' fun y ↦ ?_
  simp only [foldPoints_map hτ, hτ, mem_preimage, Total.map]
  refine imp_congr_right fun hy ↦ ?_
  simp only [verticalCoords, σ.verticalSpace_spatial f ((0 : Fin 0 → ℝ), y, t) hy]
  rfl

/-- **It follows maps which keep the vertical**, as flattenings and shears do: if they take the
points of a member into those of another, stretching the vertical vector, and points as near as
`r'` to points as near as `r`, the first is free as near as `r'`. -/
theorem IsFreeNearAxis.of_map {K' : Fin (k + (n + 1)) → ℕ}
    {τ : PBordSimplex 0 (n + 1) (k + (n + 1)) K' l}
    {Z' : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)} {r r' : ℝ}
    {G : (Fin (k + (n + 1)) → ℝ) → Fin (k + (n + 1)) → ℝ} (h : IsFreeNearAxis p σ Z s r)
    (hmem : ∀ y, ((0 : Fin 0 → ℝ), y, s) ∈ τ.M → ((0 : Fin 0 → ℝ), G y, s) ∈ σ.M ∧
      ∃ c : ℝ, c ≠ 0 ∧ DifferentiableAt ℝ G y ∧ fderiv ℝ G y (lastUnit k n) = c • lastUnit k n)
    (hnear : ∀ y, ((0 : Fin 0 → ℝ), y, s) ∈ τ.M → (y, s) ∈ Z' →
      ∀ a ∈ foldPoints τ (y (axisDir k n), s), (a, s) ∈ Z' → axisGap p y a ≤ r' →
        (G y, s) ∈ Z ∧ ∃ a' ∈ foldPoints σ (G y (axisDir k n), s),
          (a', s) ∈ Z ∧ axisGap p (G y) a' ≤ r) :
    IsFreeNearAxis p τ Z' s r' := by
  intro y hy hyZ a ha haZ hle hv
  obtain ⟨hGy, c, hc, hG, hGv⟩ := hmem y hy
  obtain ⟨hGZ, a', ha', ha'Z, hle'⟩ := hnear y hy hyZ a ha haZ hle
  refine h (G y) hGy hGZ a' ha' ha'Z hle' ?_
  -- the vertical vector is the velocity of a curve in the member, pushed forward
  obtain ⟨u, hu, hue⟩ := hv
  obtain ⟨cc, F, hF, hker⟩ := Bridge.exists_isLocalEquation_fibre τ hy
  have hk : fderiv ℝ F (euclid 0 _ ((0 : Fin 0 → ℝ), y)) (euclid 0 _ u) = 0 := by
    refine (hker _).2 ?_
    rw [mem_verticalPlane_iff, ContinuousLinearEquiv.symm_apply_apply]
    exact hu
  obtain ⟨γ, hγ, hγ0, hγM⟩ := hF.exists_curve (euclid_mem_fibre hy) hk
  have hd : HasDerivAt (fun t ↦ ((euclid 0 _).symm (γ t)).2) (lastUnit k n) 0 := by
    have := ((ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) (Fin (k + (n + 1)) → ℝ)).comp
      (euclid 0 (k + (n + 1))).symm.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] at this
    rw [← show u.2 = lastUnit k n from hue]
    exact this
  have h0 : ((euclid 0 (k + (n + 1))).symm (γ 0)).2 = y := by
    rw [hγ0, ContinuousLinearEquiv.symm_apply_apply]
  have hcurve := hG.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h0.symm
  rw [hGv] at hcurve
  have hmemσ : ((0 : Fin 0 → ℝ), c • lastUnit k n) ∈
      verticalSpace σ.M ((0 : Fin 0 → ℝ), G y, s) := by
    show ((0, c • lastUnit k n, 0) : HigherBord.Ambient 0 (k + (n + 1)) l) ∈ tangentSpace _ _
    refine mem_tangentSpace_of_hasDerivAt
      (γ := fun t ↦ ((0 : Fin 0 → ℝ), G ((euclid 0 _).symm (γ t)).2, s.1))
      ((hasDerivAt_const 0 _).prodMk (hcurve.prodMk (hasDerivAt_const 0 _))) ?_ ?_
    · simp [Total.toAmbient, h0]
    · filter_upwards [hγM] with t ht
      refine ⟨((0 : Fin 0 → ℝ), G ((euclid 0 _).symm (γ t)).2, s), (hmem _ ?_).1, rfl⟩
      rw [Subsingleton.elim (0 : Fin 0 → ℝ) fun i ↦ γ t (Sum.inl i)]
      exact ht
  refine ⟨_, (verticalSpace σ.M ((0 : Fin 0 → ℝ), G y, s)).smul_mem c⁻¹ hmemσ, ?_⟩
  simp [smul_smul, inv_mul_cancel₀ hc]

/-- The points where the vertical vector is tangent are closed in the family. -/
theorem isClosed_setOf_lastUnit_mem :
    IsClosed {x : σ.M | lastUnit k n ∈ verticalCoords σ.M x.1} := by
  let e : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) :=
    euclid 0 _ ((0 : Fin 0 → ℝ), lastUnit k n)
  convert isClosed_eq (f := fun x : σ.M ↦ (σ.gauss x).1 e) (g := fun _ ↦ e)
    ((ContinuousLinearMap.apply ℝ _ e).continuous.comp
      (continuous_subtype_val.comp σ.continuous_gauss)) continuous_const using 1
  ext x
  obtain ⟨A, hA, hPA⟩ := isStarProjection_iff_eq_starProjection.1 (σ.gauss x).2.1
  have hAv := σ.toSubmodule_gauss x
  rw [RealGrassmannian.toSubmodule, hPA, Submodule.range_starProjection] at hAv
  show lastUnit k n ∈ verticalCoords σ.M x.1 ↔ (σ.gauss x).1 e = e
  rw [hPA, Submodule.starProjection_eq_self_iff, hAv, mem_verticalPlane_iff,
    ContinuousLinearEquiv.symm_apply_apply]
  exact ⟨fun ⟨v, hv, hve⟩ ↦ by
    rwa [show ((0 : Fin 0 → ℝ), lastUnit k n) = v from Prod.ext (Subsingleton.elim _ _) hve.symm],
    fun h ↦ ⟨_, h, rfl⟩⟩

/-- The pairs of points over one parameter and one axis value, the second on the fold, the first
with tangent vertical vector, are closed. -/
theorem isClosed_setOf_verticalPairs :
    IsClosed {z : σ.M × σ.M | z.1.1.2.2 = z.2.1.2.2 ∧
      z.1.1.2.1 (axisDir k n) = z.2.1.2.1 (axisDir k n) ∧
      IsFoldTangent σ.M z.2.1 ∧ lastUnit k n ∈ verticalCoords σ.M z.1.1} := by
  have hpos : Continuous fun x : σ.M ↦ x.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have hpar : Continuous fun x : σ.M ↦ x.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have hfold : IsClosed {x : σ.M | IsFoldTangent σ.M x.1} :=
    isClosed_iff_clusterPt.2 fun x hx ↦ isFoldTangent_of_mem_closure x.2 fun U hU ↦ by
      obtain ⟨y, hyU, hy⟩ := clusterPt_principal_iff.1 hx _
        (continuous_subtype_val.continuousAt.preimage_mem_nhds hU)
      exact ⟨y.1, hyU, y.2, hy⟩
  simp only [ofPred_and]
  exact (isClosed_eq (hpar.comp continuous_fst) (hpar.comp continuous_snd)).inter
    ((isClosed_eq (((continuous_apply _).comp hpos).comp continuous_fst)
      (((continuous_apply _).comp hpos).comp continuous_snd)).inter
      ((hfold.preimage continuous_snd).inter
        (isClosed_setOf_lastUnit_mem.preimage continuous_fst)))

/-- The gap of a pair of points is continuous. -/
theorem continuous_axisGap_pair {E : Type*} [TopologicalSpace E] :
    Continuous fun w : E × σ.M × σ.M ↦ axisGap p w.2.1.1.2.1 w.2.2.1.2.1 := by
  have hpos : Continuous fun x : σ.M ↦ x.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  exact Continuous.comp
    (g := fun z : (Fin (k + (n + 1)) → ℝ) × (Fin (k + (n + 1)) → ℝ) ↦ axisGap p z.1 z.2)
    (f := fun w : E × σ.M × σ.M ↦ (w.2.1.1.2.1, w.2.2.1.2.1)) (continuous_axisGap p)
    ((hpos.comp (continuous_fst.comp continuous_snd)).prodMk
      (hpos.comp (continuous_snd.comp continuous_snd)))

/-- **It is open** in the parameter and the distance around a core which meets the family
compactly near each parameter. -/
theorem isOpen_setOf_isFreeNearAxis
    (hZ : ∀ s, ∃ O ∈ 𝓝 s, IsCompact (σ.M ∩ Prod.snd ⁻¹' (Z ∩ univ ×ˢ O))) :
    IsOpen {q : ExtSimplex l × ℝ | IsFreeNearAxis p σ Z q.1 q.2} := by
  refine isOpen_iff_eventually.2 fun ⟨s₀, r₀⟩ h₀ ↦ ?_
  obtain ⟨O, hO, hcomp⟩ := hZ s₀
  let C := {x : σ.M | x.1.2 ∈ Z ∩ univ ×ˢ O}
  have hC : IsCompact C := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    convert hcomp
    ext x
    simp [C, and_comm, and_assoc]
  let P := {z : σ.M × σ.M | z.1.1.2.2 = z.2.1.2.2 ∧
    z.1.1.2.1 (axisDir k n) = z.2.1.2.1 (axisDir k n) ∧
    IsFoldTangent σ.M z.2.1 ∧ lastUnit k n ∈ verticalCoords σ.M z.1.1}
  have hP : IsClosed P := isClosed_setOf_verticalPairs
  have hev := ((hC.prod hC).inter_right hP).eventually_forall_of_forall_eventually
    (x₀ := (s₀, r₀)) (P := fun (q : ExtSimplex l × ℝ) (z : σ.M × σ.M) ↦
      z.1.1.2.2 ≠ q.1 ∨ q.2 < axisGap p z.1.1.2.1 z.2.1.2.1) fun z hz ↦ by
    by_cases hzs : z.1.1.2.2 = s₀
    · have hr : r₀ < axisGap p z.1.1.2.1 z.2.1.2.1 := by
        refine not_le.1 fun hle ↦ ?_
        obtain ⟨⟨⟨e, y, t⟩, hy⟩, ⟨⟨e', a, t'⟩, ha⟩⟩ := z
        obtain ⟨⟨⟨hyZ, -⟩, haZ, -⟩, rfl : t = t', hX, hf, hv⟩ := hz
        obtain rfl : t = s₀ := hzs
        obtain rfl : e = 0 := Subsingleton.elim _ _
        obtain rfl : e' = 0 := Subsingleton.elim _ _
        exact h₀ y hy hyZ a ⟨ha, hf, hX.symm⟩ haZ hle hv
      have hc : Continuous fun w : (ExtSimplex l × ℝ) × σ.M × σ.M ↦
          axisGap p w.2.1.1.2.1 w.2.2.1.2.1 := continuous_axisGap_pair
      have hr' : Continuous fun w : (ExtSimplex l × ℝ) × σ.M × σ.M ↦ w.1.2 :=
        continuous_snd.comp continuous_fst
      exact mem_of_superset ((isOpen_lt hr' hc).mem_nhds (x := ((s₀, r₀), z)) hr)
        fun w hw ↦ Or.inr hw
    · have hne : IsOpen {w : (ExtSimplex l × ℝ) × σ.M × σ.M | w.2.1.1.2.2 ≠ w.1.1} :=
        (isClosed_eq ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).comp
          (continuous_fst.comp continuous_snd)) (continuous_fst.comp continuous_fst)).isOpen_compl
      exact mem_of_superset (hne.mem_nhds (x := ((s₀, r₀), z)) hzs) fun w hw ↦ Or.inl hw
  filter_upwards [hev, continuous_fst.continuousAt.preimage_mem_nhds hO]
    with q hq hqO y hy hyZ a ha haZ hle hv
  rcases hq (⟨((0 : Fin 0 → ℝ), y, q.1), hy⟩, ⟨((0 : Fin 0 → ℝ), a, q.1), ha.1⟩)
    ⟨⟨⟨hyZ, trivial, hqO⟩, haZ, trivial, hqO⟩, rfl, ha.2.2.symm, ha.2.1, hv⟩ with h | h
  · exact h rfl
  · exact (not_le.2 h) hle

section Exists

variable (hn : 1 ≤ n) (hc : HasMemberCharts σ p)
include hn hc

/-- **With no distance a member is free**: its axis contains no vertical vector. -/
theorem isFreeNearAxis_zero : IsFreeNearAxis p σ Z s 0 := by
  intro y hy _ a ha _ hg hv
  obtain ⟨D, ψ, G, sg, g⟩ := hc s
  obtain ⟨V, dom, φ, F, sh, -, hCV, -, h, -, -, -, -⟩ :=
    exists_isBirthChart_near σ isOpen_univ (W₀ := univ) (by simpa using g)
      (((finite_singleton a).insert y).isCompact : IsCompact ({y, a} : Set _)) (subset_univ _)
      fun z hz ↦ by
        rcases hz with rfl | rfl
        exacts [hy, ha.1]
  obtain ⟨x, hx, rfl⟩ := (h.mem_iff y s).1 ⟨hy, hCV y (mem_insert _ _)⟩
  obtain ⟨u, hu, rfl⟩ := (h.mem_iff a s).1 ⟨ha.1, hCV a (mem_insert_of_mem _ rfl)⟩
  have hu' := h.eq_single_of_isFoldTangent hn inter_subset_left hu ha.2.1
  have hX : u p = x p := (h.part_axisDir hn hu).symm.trans (ha.2.2.trans (h.part_axisDir hn hx))
  rw [hX] at hu'
  subst hu'
  obtain ⟨hrows, hlast⟩ := max_le_iff.1 hg
  rw [norm_le_zero_iff] at hrows
  rw [abs_nonpos_iff, sub_eq_zero, h.last_eq _ hx, h.last_eq _ hu] at hlast
  have hxi : ∀ i, i ≠ p → HasRow p i → x i = 0 := fun i hip hi ↦ by
    have h₂ := hi.2
    have h₁ := Fin.le_def.1 hi.1
    have e := congrFun hrows i
    rw [readRows_apply hi _ ⟨k + n + i - ((p : ℕ) + 1), by omega⟩ (by simp only; omega)] at e
    change φ (x, s.1) ⟨k + n + i - ((p : ℕ) + 1), _⟩ -
      φ (Pi.single p (x p), s.1) ⟨k + n + i - ((p : ℕ) + 1), _⟩ = 0 at e
    rw [h.row_eq _ hx i hi.1 hi.2, h.row_eq _ hu i hi.1 hi.2] at e
    simpa [hip] using e
  have hF : ∀ w, ContDiff ℝ ∞ fun e ↦ F (e, w) := fun w ↦
    h.contDiff_height.comp (contDiff_id.prodMk contDiff_const)
  have hz : axisZoom p (fun q : (Fin (n + 1) → ℝ) × Unit ↦ F (q.1, s.1)) (x, (), 1) = 0 := by
    rw [axisZoom_one p (isSmoothAlongFibres_const_slice (hF _)) fun _ ↦ h.isAxisFunction _,
      hlast, sub_self]
  have hx' : x = Pi.single p (x p) := by
    by_contra hne
    have hne' : axisCross p x ≠ 0 := fun e ↦ hne (by
      conv_lhs => rw [← single_add_axisCross p x, e, add_zero])
    rcases (Fin.le_last p).eq_or_lt with hp | hp
    · exact (axisZoom_neg p (isSmoothAlongFibres_const_slice (hF _))
        (fun _ ↦ h.isAxisFunction _) (fun i hi ↦ absurd (hp ▸ hi) (Fin.le_last i).not_gt)
        hne').ne hz
    · exact (axisZoom_pos p (isSmoothAlongFibres_const_slice (hF _))
        (fun _ ↦ h.isAxisFunction _) (fun i hi ↦ hxi i hi.ne ⟨hi.le, by
          have := Fin.lt_def.1 hp; simp only [Fin.val_last] at this; omega⟩) hne').ne' hz
  rw [hx'] at hx hv
  rw [h.verticalCoords_eq_range inter_subset_left hx] at hv
  obtain ⟨v, hv⟩ := hv
  have hvp : v p = 0 := by
    have e := congrFun hv (axisDir k n)
    rw [ContinuousLinearMap.coe_coe, h.fderiv_coord hx _ (fun z hz ↦ h.part_axisDir hn hz),
      show (fun z : Fin (n + 1) → ℝ ↦ (z, s.1).1 p) =
        ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) p) from rfl,
      ContinuousLinearMap.fderiv] at e
    simpa [lastUnit, axisDir_ne_last (k := k) hn] using e
  have e := congrFun hv (Fin.last (k + n))
  rw [ContinuousLinearMap.coe_coe, h.fderiv_coord hx _ (fun z hz ↦ h.last_eq _ hz),
    (h.isAxisFunction s.1).axis _ _ hvp] at e
  simp [lastUnit] at e

/-- **Some positive distance is free.** -/
theorem exists_isFreeNearAxis
    (hZ : ∀ s, ∃ O ∈ 𝓝 s, IsCompact (σ.M ∩ Prod.snd ⁻¹' (Z ∩ univ ×ˢ O))) :
    ∃ r > 0, IsFreeNearAxis p σ Z s r := by
  have h := (Continuous.prodMk_right s).continuousAt.preimage_mem_nhds (x := (0 : ℝ))
    ((isOpen_setOf_isFreeNearAxis (p := p) hZ).mem_nhds (isFreeNearAxis_zero hn hc))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h
  exact ⟨ε / 2, half_pos hε, hball (by simp [abs_of_pos hε]; linarith)⟩

end Exists

namespace SteepSetting

variable {X : SSet.{0}} (S : SteepSetting p X K) (hn : 1 ≤ n)
include hn

/-- **The distances from the axis with no vertical vector, as margins.** -/
def nearMargins : SmoothMargins X ℝ where
  Allows _ x s r := 0 < r ∧ IsFreeNearAxis p (S.family x) (S.core x) s r
  map_iff _ _ f x s r := and_congr_right fun _ ↦ by
    rw [S.core_map]
    exact isFreeNearAxis_preimage_iff _ (S.family_map f x) s r
  isOpen L x := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_setOf_isFreeNearAxis (S.isCompact_core x))
  convex L x s := OrdConnected.convex ⟨fun a ha b hb c hc ↦
    ⟨ha.1.trans_le hc.1, hb.2.anti hc.2⟩⟩
  exists_allows L x s := exists_isFreeNearAxis hn (S.hasMemberCharts x) (S.isCompact_core x)

end SteepSetting

section Sources

variable {K' : Fin (k + (n + 1)) → ℕ} {J : ∀ i, IntSimplex (K' i) l}
  {T : (Fin (l + 1) → ℝ) → ℝ} (hn : 1 ≤ n) {z : Total 0 (k + (n + 1)) l}
  (hz : z ∈ acrossSet p σ.M T J)
include hn hz

/-- **A source is the point scaled towards the fold over it**, by the square in the last
coordinate. -/
theorem acrossSource_eq_update (hc : HasMemberCharts σ p) {a : Fin (k + (n + 1)) → ℝ}
    (ha : a ∈ foldPoints σ (z.2.1 (axisDir k n), z.2.2)) :
    acrossSource p σ.M T z = update (a + T z.2.2.1 • (z.2.1 - a)) (Fin.last (k + n))
      (a (Fin.last (k + n)) + T z.2.2.1 ^ 2 *
        (z.2.1 (Fin.last (k + n)) - a (Fin.last (k + n)))) := by
  obtain ⟨M, dom, φ, F, sh, hM, h, x, hx, he⟩ := exists_isBirthChart_acrossPath hn hz
  have hzp : z.2.1 (axisDir k n) = x p := by
    rw [← he, ← axisDir_eq_row p (by omega)]
    exact h.acrossPath_axis hn (q := (x, z.2.2.1)) hx
  have hfa : φ (Pi.single p (x p), z.2.2.1) ∈ foldPoints σ (z.2.1 (axisDir k n), z.2.2) :=
    ⟨hM ((h.mem_iff _ z.2.2).2 ⟨_, hx.1, rfl⟩), h.isFoldTangent_single hn hM hx.1,
      (h.part_axisDir hn hx.1).trans (by simp [hzp])⟩
  obtain rfl := hc.foldPoints_eq hn ha hfa
  rw [acrossSource_eq hn hz h hM hx he, h.apply_axisScale hx, he,
    h.last_eq _ hx.1]

/-- A source is over the axis value of its point, and nearer to each point of the fold over it. -/
theorem axisGap_acrossSource_le (hc : HasMemberCharts σ p) (hT : T z.2.2.1 ∈ Icc (0 : ℝ) 1)
    {a : Fin (k + (n + 1)) → ℝ}
    (ha : a ∈ foldPoints σ (z.2.1 (axisDir k n), z.2.2)) :
    acrossSource p σ.M T z (axisDir k n) = z.2.1 (axisDir k n) ∧
      axisGap p (acrossSource p σ.M T z) a ≤ axisGap p z.2.1 a := by
  have hs := acrossSource_eq_update hn hz hc ha
  refine ⟨?_, max_le_max ?_ ?_⟩
  · rw [hs, update_of_ne (axisDir_ne_last hn)]
    simp [ha.2.2]
  · have e : horizontal k n (acrossSource p σ.M T z - a) =
        T z.2.2.1 • horizontal k n (z.2.1 - a) := funext fun i ↦ by
      simp [hs, horizontal, update_of_ne, Fin.castSucc_ne_last]
    rw [e, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hT.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hT.2
  · rw [hs, update_self, add_sub_cancel_left, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hT.1 hT.2)

end Sources

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K l}
  {K' : Fin (k + (n + 1)) → ℕ} {J : ∀ i, IntSimplex (K' i) l} {T : (Fin (l + 1) → ℝ) → ℝ}

/-- **The labels follow a contraction within the margin.** -/
theorem missesVertical_of_isFreeNearAxis (hn : 1 ≤ n) (hc : HasMemberCharts σ.toPBordSimplex p)
    (hT : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1) (r : ExtSimplex l → ℝ)
    (hfree : ∀ s, IsFreeNearAxis p σ.toPBordSimplex Z s (r s))
    (hcore : ∀ z ∈ acrossSet p σ.M T J, (acrossSource p σ.M T z, z.2.2) ∈ Z ∧
      ∃ a ∈ foldPoints σ.toPBordSimplex (z.2.1 (axisDir k n), z.2.2),
        (a, z.2.2) ∈ Z ∧ axisGap p z.2.1 a ≤ r z.2.2) :
    MissesVertical p σ T J := by
  intro z hz q hq h0
  obtain ⟨hsZ, a, ha, haZ, hle⟩ := hcore z hz
  obtain ⟨hX, hgap⟩ := axisGap_acrossSource_le hn hz hc (hT _) ha
  obtain ⟨q, hq'⟩ := q
  obtain rfl : q = _ := hq
  refine hfree _ _ (acrossSource_mem hn hz) hsZ a (by rwa [hX]) haZ (hgap.trans hle) ?_
  have hv := (mem_orthogonal_toSubmodule_iff _).2 h0
  rw [σ.toSubmodule_label, StableFraming.gaussPlane_self, Submodule.orthogonal_orthogonal] at hv
  rw [show tangentSpace _ _ = verticalPlane σ.M ((0 : Fin 0 → ℝ), acrossSource p σ.M T z, z.2.2)
    from Bridge.tangentSpace_fibre_bord σ.toPBordSimplex (acrossSource_mem hn hz),
    mem_verticalPlane_iff] at hv
  refine ⟨_, hv, ?_⟩
  show ((euclid 0 _).symm (verticalVector k n)).2 = lastUnit k n
  rw [verticalVector, ← euclid_zero_eq_euclidVectorL, ContinuousLinearEquiv.symm_apply_apply]

end TangleGeneral.Higher
