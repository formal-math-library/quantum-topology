import Canon.Other.Proofs.Lemmas.Manifold.Boundary.InverseFunction
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinning.EdgeChart
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftPath

/-!
# The edge chart of a box at a marked point

The short interval of the edge on which slid ends land is the edge of a positive half plane chart
in the box, whose second coordinate is the slope of the end. So along the boundary the landing
points come in the order of decreasing slope, just before the marked point, and the landing points
of two marked points are never on one boundary edge.

## Main results

* `Canon.MarkedSurface.ShiftBoxes.isPositiveHalfPlaneChart_edgeChart`
* `Canon.MarkedSurface.ShiftBoxes.eq_of_sameBoundaryEdge`
-/

noncomputable section

open Set Filter Topology Function Module
open scoped Manifold ContDiff

namespace Canon

namespace MarkedSurface.BoundaryBox

variable {S : MarkedSurface} {p : S.carrier} (B : BoundaryBox S p)

/-- The coordinates send the inward vector to an inward one. -/
lemma differential_inward_pos {x : S.carrier} (hx : x ∈ B.nbhd) (hb : x ∈ S.boundary) :
    0 < differential (𝓡∂ 2) (𝓡 2) B.coord x (EuclideanSpace.single 0 1) 0 := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hne : differential (𝓡∂ 2) (𝓡 2) B.coord x e₀ 0 ≠ 0 := by
    rw [ne_eq, B.differential_zero_iff hx hb]
    simp [e₀]
  refine lt_of_le_of_ne ?_ hne.symm
  have hD := ((B.contMDiffOn_coord.contMDiffAt (B.isOpen_nbhd.mem_nhds hx)).mdifferentiableAt
    (by simp)).hasMFDerivAt.2
  have hg := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt _ hD
  have hmin : IsLocalMinOn ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∘
      writtenInExtChartAt (𝓡∂ 2) (𝓡 2) x B.coord) (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) x x) := by
    have h0 : B.coord x 0 = 0 := (B.coord_zero_iff x hx).2 hb
    have hn : (extChartAt (𝓡∂ 2) x).symm ⁻¹' B.nbhd ∈
        𝓝[range (𝓡∂ 2)] (extChartAt (𝓡∂ 2) x x) :=
      (continuousAt_extChartAt_symm x).continuousWithinAt.preimage_mem_nhdsWithin
        (by rw [extChartAt_to_inv]; exact B.isOpen_nbhd.mem_nhds hx)
    filter_upwards [hn] with v hv
    simp only [comp_apply, writtenInExtChartAt, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq, extChartAt_to_inv]
    exact h0.le.trans (B.coord_nonneg _ hv)
  refine hmin.hasFDerivWithinAt_nonneg hg (mem_posTangentConeAt_of_segment_subset ?_)
  refine (𝓡∂ 2).convex_range.segment_subset (mem_range_self _) ?_
  rw [range_modelWithCornersEuclideanHalfSpace]
  show 0 ≤ (extChartAt (𝓡∂ 2) x x + e₀) 0
  have := (chartAt (EuclideanHalfSpace 2) x x).2
  simp [e₀]
  linarith [this]

/-- A vector along the boundary has the surface on its left exactly when its second coordinate is
negative. -/
lemma isPositiveFrame_inward_iff {x : S.carrier} (hx : x ∈ B.nbhd) (hb : x ∈ S.boundary)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v 0 = 0) :
    IsPositiveFrame x v (EuclideanSpace.single 0 1) ↔
      differential (𝓡∂ 2) (𝓡 2) B.coord x v 1 < 0 := by
  have h := B.differential_inward_pos hx hb
  rw [B.isPositiveFrame_iff x hx, (B.differential_zero_iff hx hb v).2 hv, zero_mul, zero_sub,
    neg_pos]
  exact ⟨fun h' => neg_of_mul_neg_right h' h.le, mul_neg_of_pos_of_neg h⟩

end MarkedSurface.BoundaryBox

namespace MarkedSurface.ShiftBoxes

open Skein Skein.Shift

variable {S : MarkedSurface} (B : ShiftBoxes S)

/-- The half plane squeezed into the strip over the landing interval, the second coordinate going
by `shiftAngle`. -/
def edgeSqueeze (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.arctan (v 0) / 2, shiftAngle (v 1)]

lemma edgeSqueeze_mem {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 ≤ v 0) (p : S.marked) :
    edgeSqueeze v ∈ (B.box p).coord '' (B.box p).nbhd := by
  refine (B.box p).mem_image _ (div_nonneg (Real.arctan_nonneg.2 hv) two_pos.le) fun i => ?_
  have h := Real.arctan_mem_Ioo (v 0)
  have h' := shiftAngle_mem (v 1)
  have := Real.pi_le_four
  fin_cases i <;> simp [edgeSqueeze, abs_le] <;> constructor <;>
    linarith [h.1, h.2, h'.1, h'.2]

lemma edgeSqueeze_injective : Injective edgeSqueeze := fun v w h => by
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) h
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) h
  simp [edgeSqueeze] at h0 h1
  ext i
  fin_cases i
  exacts [h0, shiftAngle_strictMono.injective h1]

/-- The squeeze has a diagonal differential with positive entries. -/
lemma hasFDerivAt_edgeSqueeze (v : EuclideanSpace ℝ (Fin 2)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ HasFDerivAt edgeSqueeze
      ((a • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single 0 1) +
        (b • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single 1 1)) v :=
            by
  have e : edgeSqueeze = fun u => (Real.arctan (u 0) / 2) • EuclideanSpace.single (0 : Fin 2) 1 +
      shiftAngle (u 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := funext fun u => by
    ext i
    fin_cases i <;> simp [edgeSqueeze]
  have hp := fun i : Fin 2 => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := v)
  refine ⟨1 / (1 + v 0 ^ 2) / 2, 1 / (1 + v 1 ^ 2) / 20, by positivity, by positivity, ?_⟩
  rw [e]
  have h₀ := ((Real.hasDerivAt_arctan (v 0)).div_const 2).comp_hasFDerivAt v (hp 0)
  have h₁ := (((Real.hasDerivAt_arctan (v 1)).div_const 20).const_add (1 / 10)).comp_hasFDerivAt v
    (hp 1)
  exact (h₀.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    (h₁.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))

lemma contDiff_edgeSqueeze : ContDiff ℝ ∞ edgeSqueeze := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [edgeSqueeze] using
      ((Real.contDiff_arctan.comp (contDiff_piLp_apply 2)).div_const 2 :
        ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => Real.arctan (v 0) / 2)
  · simpa [edgeSqueeze, shiftAngle] using
      (contDiff_const.add ((Real.contDiff_arctan.comp (contDiff_piLp_apply 2)).div_const 20) :
        ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => 1 / 10 + Real.arctan (v 1) / 20)

lemma edgeChart_notMem_marked (p : S.marked) (q : EuclideanHalfSpace 2) :
    (B.box p).point (edgeSqueeze q.1) ∉ S.marked := fun h => by
  obtain ⟨hn, hc⟩ := (B.box p).point_mem (B.edgeSqueeze_mem q.2 p)
  rw [B.eq_of_mem p _ h hn, (B.box p).coord_self] at hc
  have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) hc
  simp [edgeSqueeze] at this
  exact (shiftAngle_mem (q.1 1)).1.ne this

/-- The chart of the half plane over the landing interval of a marked point. -/
def edgeChart (p : S.marked) (q : EuclideanHalfSpace 2) : S.punctured :=
  ⟨(B.box p).point (edgeSqueeze q.1), B.edgeChart_notMem_marked p q⟩

lemma edgeChart_mem (p : S.marked) (q : EuclideanHalfSpace 2) :
    (B.edgeChart p q).1 ∈ (B.box p).nbhd ∧
      (B.box p).coord (B.edgeChart p q).1 = edgeSqueeze q.1 :=
  (B.box p).point_mem (B.edgeSqueeze_mem q.2 p)

/-- The slope of an end, which is its place in the edge chart. -/
def endSlope (p : S.marked) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  differential (𝓡∂ 2) (𝓡 2) (B.box p).coord p u 1 /
    differential (𝓡∂ 2) (𝓡 2) (B.box p).coord p u 0

lemma edgeChart_endSlope (p : S.marked) (u : EuclideanSpace ℝ (Fin 2)) :
    (B.edgeChart p (planeCoords 0 (B.endSlope p u))).1 = B.edgePlace p u := by
  show (B.box p).point _ = (B.box p).point _
  congr 1
  ext i
  fin_cases i <;> simp [edgeSqueeze, endSlope, planeCoords_zero, planeCoords_one]

/-- The chart over the landing interval is positive. -/
theorem isPositiveHalfPlaneChart_edgeChart (p : S.marked) :
    IsPositiveHalfPlaneChart S.puncturedOrientation (B.edgeChart p) := by
  set K := B.box p
  set φ : EuclideanHalfSpace 2 → S.carrier := fun q => (B.edgeChart p q).1
  have hg : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ fun q : EuclideanHalfSpace 2 => edgeSqueeze q.1 := by
    refine contMDiff_iff.2 ⟨contDiff_edgeSqueeze.continuous.comp continuous_subtype_val,
      fun a b => ?_⟩
    simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq, mfld_simps]
    refine contDiff_edgeSqueeze.contDiffOn.congr fun x hx => ?_
    obtain ⟨q, rfl⟩ := hx
    simp only [Function.comp_apply, (𝓡∂ 2).left_inv]
    rfl
  have hφ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ φ :=
    K.contMDiffOn_point.comp_contMDiff hg fun q => B.edgeSqueeze_mem q.2 p
  have hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (B.edgeChart p) := fun q =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1 (hφ q)
  have hinj : Injective (B.edgeChart p) := fun q q' e => Subtype.ext <| edgeSqueeze_injective <| by
    rw [← (B.edgeChart_mem p q).2, ← (B.edgeChart_mem p q').2, e]
  have hb : ∀ q : EuclideanHalfSpace 2, (𝓡∂ 2).IsBoundaryPoint q →
      (𝓡∂ 2).IsBoundaryPoint (B.edgeChart p q) := fun q hq => by
    refine ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2 ?_
    refine (K.coord_zero_iff _ (B.edgeChart_mem p q).1).1 ?_
    rw [(B.edgeChart_mem p q).2]
    simp [edgeSqueeze, (isBoundaryPoint_halfPlane q).1 hq]
  have : T2Space (EuclideanHalfSpace 2) := Topology.IsEmbedding.subtypeVal.t2Space
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier
  have : SecondCountableTopology S.punctured :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  refine ⟨.of_continuous_injective_isOpenMap hψ.continuous hinj fun U hU =>
    isOpen_image_of_boundary hU hψ.continuous.continuousOn hinj.injOn fun x _ hx => hb x hx,
    hψ, fun q => ?_⟩
  obtain ⟨hn, -⟩ := B.edgeChart_mem p q
  obtain ⟨a, b, ha, hb', hd⟩ := hasFDerivAt_edgeSqueeze q.1
  set L := (a • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single 0 1) +
    (b • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hgd : HasMFDerivAt (𝓡∂ 2) (𝓡 2) (fun q : EuclideanHalfSpace 2 => edgeSqueeze q.1) q L := by
    refine ⟨hg.continuous.continuousAt, ?_⟩
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
      mfld_simps]
    refine hd.hasFDerivWithinAt.congr' (fun x hx => ?_) ⟨q, rfl⟩
    obtain ⟨r, rfl⟩ := hx
    simp only [Function.comp_apply, (𝓡∂ 2).left_inv]
    rfl
  set D := differential (𝓡∂ 2) (𝓡∂ 2) φ q with hD
  have hDL : ∀ u, differential (𝓡∂ 2) (𝓡 2) K.coord (φ q) (D u) = L u := fun u => by
    have e : K.coord ∘ φ = fun q : EuclideanHalfSpace 2 => edgeSqueeze q.1 :=
      funext fun r => (B.edgeChart_mem p r).2
    have h := mfderiv_comp q ((K.contMDiffOn_coord.contMDiffAt
      (K.isOpen_nbhd.mem_nhds hn)).mdifferentiableAt (by simp))
      ((hφ q).mdifferentiableAt (by simp))
    rw [e, hgd.mfderiv] at h
    exact (DFunLike.congr_fun h u).symm
  obtain ⟨hd', hiff⟩ := S.orientation.isOrientationPreserving_restrict S.punctured (B.edgeChart p q)
  refine (hiff _).2 ?_
  have hfr : MarkedSurface.IsPositiveFrame (φ q) (D (EuclideanSpace.single 0 1))
      (D (EuclideanSpace.single 1 1)) := by
    rw [K.isPositiveFrame_iff _ hn, hDL, hDL]
    simp [L]
    positivity
  refine (congrArg (Canon.IsPositiveFrame _) (funext fun j => ?_)).mpr hfr
  have e := mfderiv_comp q ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    ((hψ q).mdifferentiableAt (by simp))
  have hk : ∀ k : Fin 2, D (EuclideanSpace.single k (1 : ℝ)) =
      ![D (EuclideanSpace.single 0 1), D (EuclideanSpace.single 1 1)] k := fun k => by
    fin_cases k <;> rfl
  exact ((DFunLike.congr_fun e _).symm.trans (hk (Fin.cast finrank_euclideanSpace_fin j)))

/-- What follows a landing point along the boundary lies in the box of its marked point. -/
lemma mem_nbhd_of_boundaryPrecedes {p : S.marked} {u : EuclideanSpace ℝ (Fin 2)} {z : S.carrier}
    (h : S.BoundaryPrecedes (B.edgePlace p u) z) : z ∈ (B.box p).nbhd := by
  obtain ⟨γ, s, t, hγ, hs, hst, ht, hγs, hγt, hγu⟩ := h
  set K := B.box p
  set y := shiftAngle (B.endSlope p u)
  set Z : Set (EuclideanSpace ℝ (Fin 2)) := (fun w => !₂[0, w]) '' Icc (0 : ℝ) y
  have hy : y ∈ Ioo (0 : ℝ) (1 / 5) := shiftAngle_mem _
  have hZ : Z ⊆ K.coord '' K.nbhd := by
    rintro _ ⟨w, hw, rfl⟩
    refine K.mem_image _ (by simp) fun i => ?_
    fin_cases i
    · simp
    · simp [abs_le]
      constructor <;> linarith [hw.1, hw.2, hy.2]
  have hZc : IsCompact Z := isCompact_Icc.image <| (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
  have hmem : ∀ {x}, x ∈ K.point '' Z →
      x ∈ K.nbhd ∧ ∃ w ∈ Icc (0 : ℝ) y, K.coord x = !₂[0, w] := by
    rintro x ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := K.point_mem (hZ ⟨w, hw, rfl⟩)
    exact ⟨h1, w, hw, h2⟩
  have hI : Icc s t ⊆ Ioo 0 1 := fun w hw => ⟨hs.trans_le hw.1, hw.2.trans_lt ht⟩
  suffices Icc s t ⊆ γ ⁻¹' (K.point '' Z) by
    exact hγt ▸ (hmem (this ⟨hst.le, le_rfl⟩)).1
  refine IsClosed.Icc_subset_of_forall_exists_gt ?_ ?_ fun w ⟨hw, hwI⟩ v hv => ?_
  · rw [inter_comm]
    exact (hγ.continuousOn.mono hI).preimage_isClosed_of_isClosed isClosed_Icc
      (hZc.image_of_continuousOn (K.contMDiffOn_point.continuousOn.mono hZ)).isClosed
  · show γ s ∈ K.point '' Z
    exact ⟨_, ⟨y, ⟨hy.1.le, le_rfl⟩, rfl⟩, hγs.symm⟩
  · obtain ⟨hn, r, hr, hc⟩ := hmem hw
    have hw01 := hI (Ico_subset_Icc_self hwI)
    have hr0 : 0 < r := by
      refine lt_of_le_of_ne hr.1 fun e => (hγu w hw01).1 ?_
      have hz : (!₂[0, r] : EuclideanSpace ℝ (Fin 2)) = 0 := by
        ext i
        fin_cases i <;> simp [← e]
      have hp : γ w = p := calc
        γ w = K.point (K.coord (γ w)) := (K.point_coord _ hn).symm
        _ = K.point (K.coord p) := by rw [hc, hz, K.coord_self]
        _ = p := K.point_coord _ K.mem_nbhd
      exact hp ▸ p.2
    have hat : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ γ w := hγ.contMDiffAt (Ioo_mem_nhds hw01.1 hw01.2)
    obtain ⟨hvb, hv0, hvf⟩ := (hγu w hw01).2
    have hd := K.hasDerivWithinAt_coord (a := false)
      (hat.mdifferentiableAt (by simp)).mdifferentiableWithinAt hn
    rw [show paramDomain false = univ from rfl, hasDerivWithinAt_univ] at hd
    have hvel : curveVelocityWithin S false γ w = mfderiv 𝓘(ℝ) (𝓡∂ 2) γ w (1 : ℝ) := by
      simp [curveVelocityWithin, paramDomain, mfderivWithin_univ]
      rfl
    rw [hvel] at hd
    have hneg := (K.isPositiveFrame_inward_iff hn hvb hv0).1 hvf
    set f : ℝ → ℝ := fun x => K.coord (γ x) 1
    have hf : HasDerivAt f _ w :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt w hd
    have hfw : f w = r := by simp [f, hc]
    have hev : ∀ᶠ x in 𝓝[>] w, γ x ∈ K.point '' Z := by
      have h1 : ∀ᶠ x in 𝓝[>] w, slope f w x < 0 :=
        ((hasDerivAt_iff_tendsto_slope.1 hf).mono_left
          (nhdsWithin_mono w fun x hx => ne_of_gt hx)).eventually_lt_const hneg
      filter_upwards [h1, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hf.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (hfw ▸ hr0))),
        nhdsWithin_le_nhds (hat.continuousAt.preimage_mem_nhds (K.isOpen_nbhd.mem_nhds hn)),
        nhdsWithin_le_nhds (Ioo_mem_nhds hw01.1 hw01.2)] with x hx hxw hfx hxn hx01
      have hlt : f x < r := by
        rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hxw), zero_mul, hfw, sub_neg] at hx
        exact hx
      refine ⟨K.coord (γ x), ⟨f x, ⟨le_of_lt hfx, hlt.le.trans hr.2⟩, ?_⟩, K.point_coord _ hxn⟩
      ext i
      fin_cases i
      · simpa using ((K.coord_zero_iff _ hxn).2 (hγu x hx01).2.1).symm
      · simp [f]
    obtain ⟨x, hx, hxv⟩ := (hev.and (Ioc_mem_nhdsGT hv)).exists
    exact ⟨x, hx, hxv⟩

/-- The landing points of two marked points are never on one boundary edge. -/
theorem eq_of_sameBoundaryEdge {p q : S.marked} {u w : EuclideanSpace ℝ (Fin 2)}
    {x y : S.punctured} (hx : (x : S.carrier) = B.edgePlace p u)
    (hy : (y : S.carrier) = B.edgePlace q w) (h : SameBoundaryEdge x y) : p = q := by
  rcases eq_or_ne x y with rfl | hne
  · exact B.eq_of_mem_nbhd (x := (x : S.carrier)) (hx ▸ (B.edgePlace_mem p u).1)
      (hy ▸ (B.edgePlace_mem q w).1)
  rcases boundaryPrecedes_or h hne with h' | h'
  · rw [hx, hy] at h'
    exact B.eq_of_mem_nbhd (B.mem_nbhd_of_boundaryPrecedes h') (B.edgePlace_mem q w).1
  · rw [hx, hy] at h'
    exact B.eq_of_mem_nbhd (B.edgePlace_mem p u).1 (B.mem_nbhd_of_boundaryPrecedes h')

end MarkedSurface.ShiftBoxes

end Canon
