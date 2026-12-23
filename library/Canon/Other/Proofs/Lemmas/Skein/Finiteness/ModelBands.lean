import Canon.Other.Proofs.Lemmas.Skein.BandModel.Strip
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.MiddleSurfaceManifold
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.PortSectors
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Squares and bands in the middle surface of a graph model

Each end of an edge gets a square in its sector of the middle disc, at distance about one from the
centre. The band of an edge runs straight through the middle rectangle from the square of one end
to that of the other, and two squares of one disc are joined by a band along the circle between
their directions. A vertex without ends gets a square at its centre.
-/

noncomputable section

open scoped Real Manifold ContDiff Topology
open Set Filter

namespace Canon.Skein

open BandModel (Plane IsPositivePatch startCutoff area det_eq_area axisVec crossVec)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

namespace GraphModel

variable (Γ : GraphModel o)

/-! ## The pieces as positive patches -/

/-- The point of the middle surface with given coordinates in a piece. -/
def pieceAt (i : Γ.Vertex ⊕ Γ.Edge) : Plane → Γ.middleSurface := (Γ.middleChart i).symm

/-- The point of the manifold with given coordinates in a piece. -/
lemma val_pieceAt {i : Γ.Vertex ⊕ Γ.Edge} {p : Plane} (hp : p ∈ Γ.middleDomain i) :
    (Γ.pieceAt i p : M) = Γ.pieceMap i p 0 := by
  rw [pieceAt, Γ.middleChart_symm hp]; rfl

/-- Equal points of two pieces have glued coordinates. -/
lemma glued_of_pieceAt_eq {i j : Γ.Vertex ⊕ Γ.Edge} {p q : Plane} (hp : p ∈ Γ.middleDomain i)
    (hq : q ∈ Γ.middleDomain j) (h : Γ.pieceAt i p = Γ.pieceAt j q) : Γ.Glued i j p q :=
  (Γ.glued_of_pieceMap_eq hp hq (h := 0) (h' := 0) (by norm_num) (by norm_num)
    (by rw [← Γ.val_pieceAt hp, h, Γ.val_pieceAt hq])).2

/-- A point of a rectangle beyond a port is the point of the disc given by the port. -/
lemma pieceAt_port {e : Γ.Edge} {s : Bool} {q : Plane} (hq : q ∈ Γ.middleDomain (.inr e))
    (hs : 1 / 2 ≤ endSign s * q 0)
    (hb : planePort Γ.width (Γ.angle (e, s)) s q ∈ Γ.middleDomain (.inl (Γ.endPoint (e, s)))) :
    Γ.pieceAt (.inr e) q =
      Γ.pieceAt (.inl (Γ.endPoint (e, s))) (planePort Γ.width (Γ.angle (e, s)) s q) := by
  refine Subtype.ext ?_
  rw [Γ.val_pieceAt hq, Γ.val_pieceAt hb]
  exact Γ.pieceMap_eq_of_port hq hs (by simp)

/-- A piece is a positive patch on its domain. -/
lemma isPositivePatch_pieceAt (i : Γ.Vertex ⊕ Γ.Edge) :
    IsPositivePatch Γ.middleOrientation (Γ.middleDomain i) (Γ.pieceAt i) := by
  have hat : Γ.middleChart i ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Γ.middleSurface :=
    IsManifold.subset_maximalAtlas (mem_range_self i)
  have hsm : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (Γ.pieceAt i) (Γ.middleDomain i) := by
    rw [← Γ.middleChart_target i]
    exact contMDiffOn_symm_of_mem_maximalAtlas hat
  refine ⟨hsm, ?_, fun p _ => BoundarylessManifold.isInteriorPoint, fun p hp => ?_⟩
  · rw [← Γ.middleChart_target i]
    exact (Γ.middleChart i).symm.injOn
  · set x := Γ.pieceAt i p
    have hp' : p ∈ (Γ.middleChart i).target := by rwa [Γ.middleChart_target]
    have hxi : x ∈ (Γ.middleChart i).source := (Γ.middleChart i).map_target hp'
    obtain ⟨g, L, -, hd, hdet, hev⟩ :=
      Γ.exists_middleChart_change hxi (Γ.mem_middleIndex_source x)
    have hcx : Γ.middleChart i x = p := (Γ.middleChart i).right_inv hp'
    rw [hcx] at hd hev
    have hm : MDifferentiableAt (𝓡 2) (𝓡 2) (Γ.pieceAt i) p :=
      (hsm.contMDiffAt ((Γ.middleDomain i).isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
    have hw : writtenInExtChartAt (𝓡 2) (𝓡 2) p (Γ.pieceAt i) =ᶠ[𝓝 p] g := by
      filter_upwards [hev] with q hq
      rw [← hq]
      simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, pieceAt,
        modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, chartAt_self_eq,
        OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
        Function.comp_apply, id_eq]
      rfl
    rw [PreservesOrientationAt, differential, hm.mfderiv]
    simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id, fderivWithin_univ,
      chartAt_self_eq, OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_coe, id_eq]
    change PreservesOrientation
      (fderiv ℝ (writtenInExtChartAt (𝓡 2) (𝓡 2) p (Γ.pieceAt i)) p).toLinearMap
      (euclideanOrientation 2) (euclideanOrientation 2)
    rw [hw.fderiv_eq, hd.fderiv]
    exact (preservesOrientation_self_iff_det_pos _ _).2 hdet

/-- A map into a piece given in its coordinates is a positive patch. -/
lemma isPositivePatch_pieceAt_comp (i : Γ.Vertex ⊕ Γ.Edge) {g : Plane → Plane} {s : Set Plane}
    (hs : IsOpen s) (hg : ContDiffOn ℝ ∞ g s) (hm : ∀ p ∈ s, g p ∈ Γ.middleDomain i)
    (hinj : InjOn g s) (hdet : ∀ p ∈ s, 0 < LinearMap.det (fderiv ℝ g p).toLinearMap) :
    IsPositivePatch Γ.middleOrientation s (Γ.pieceAt i ∘ g) :=
  (Γ.isPositivePatch_pieceAt i).comp (Γ.middleDomain i).isOpen hs hg hm hinj hdet

/-! ## Squares -/

/-- The coordinates in its middle disc of the square of an end. -/
def squareCoord (a : Γ.Edge × Bool) (p : Plane) : Plane :=
  sectorPoint (Γ.portAngle a) (1 + p 0 / 10) (Γ.portScale * p 1)

/-- The square of an end. -/
def endSquare (a : Γ.Edge × Bool) : Plane → Γ.middleSurface :=
  Γ.pieceAt (.inl (Γ.endPoint a)) ∘ Γ.squareCoord a

/-- The square at the centre of a middle disc. -/
def centralSquare (v : Γ.Vertex) : Plane → Γ.middleSurface :=
  Γ.pieceAt (.inl v) ∘ fun p => (1 / 10 : ℝ) • p

/-- A point of the chart of a square in sector coordinates. -/
lemma squareCoord_bounds {p : Plane} (hp : p ∈ BandModel.vertexBox) :
    7 / 10 < 1 + p 0 / 10 ∧ 1 + p 0 / 10 < 13 / 10 ∧ |Γ.portScale * p 1| ≤ 4 * Γ.portScale := by
  obtain ⟨h0, h0'⟩ := abs_lt.1 (hp 0)
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_mul, abs_of_pos Γ.portScale_pos]
  nlinarith [hp 1, Γ.portScale_pos]

/-- The square of an end lies in its disc. -/
lemma squareCoord_mem (a : Γ.Edge × Bool) {p : Plane} (hp : p ∈ BandModel.vertexBox) :
    Γ.squareCoord a p ∈ Γ.middleDomain (.inl (Γ.endPoint a)) := by
  obtain ⟨h0, h0', h1⟩ := Γ.squareCoord_bounds hp
  have hc := Γ.lt_cos_of_abs_lt h1
  show _ ∈ Metric.ball (0 : Plane) (5 / 2)
  rw [mem_ball_zero_iff, squareCoord, norm_sectorPoint _ (by linarith) (by linarith),
    div_lt_iff₀ (by linarith)]
  linarith

/-- The Jacobian determinant of the coordinates of the square of an end. -/
lemma det_fderiv_squareCoord_pos (a : Γ.Edge × Bool) {p : Plane} (hp : p ∈ BandModel.vertexBox) :
    ContDiffAt ℝ ∞ (Γ.squareCoord a) p ∧
      0 < LinearMap.det (fderiv ℝ (Γ.squareCoord a) p).toLinearMap := by
  obtain ⟨h0, -, h1⟩ := Γ.squareCoord_bounds hp
  have hc : 0 < Real.cos (Γ.portScale * p 1) := by linarith [Γ.lt_cos_of_abs_lt h1]
  set R : Plane → ℝ := fun q => (1 + q 0 / 10) / Real.cos (Γ.portScale * q 1)
  set Φ : Plane → ℝ := fun q => Γ.portAngle a + Γ.portScale * q 1
  have hR : ContDiffAt ℝ ∞ R p :=
    ContDiffAt.div (by fun_prop) (Real.contDiff_cos.contDiffAt.comp p (by fun_prop)) hc.ne'
  have hΦ : ContDiffAt ℝ ∞ Φ p := by fun_prop
  refine ⟨contDiffAt_polarPlane hR hΦ, ?_⟩
  have hdR := (hR.differentiableAt (by simp)).hasFDerivAt
  have hdΦ : HasFDerivAt Φ (Γ.portScale • (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ)) p :=
    ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.const_mul _).const_add _
  have hline : fderiv ℝ R p (EuclideanSpace.single 0 1) =
      (1 / 10) / Real.cos (Γ.portScale * p 1) := by
    rw [← (hdR.hasLineDerivAt _).lineDeriv]
    refine HasLineDerivAt.lineDeriv ?_
    show HasDerivAt (fun t : ℝ => R (p + t • axisVec)) _ 0
    have : (fun t : ℝ => R (p + t • axisVec)) =
        fun t => (1 + (p 0 + t) / 10) / Real.cos (Γ.portScale * p 1) := by
      funext t; simp [R, axisVec]
    rw [this]
    exact ((((hasDerivAt_id' (0 : ℝ)).const_add (p 0)).div_const 10).const_add 1).div_const _
  have := det_fderiv_polarPlane hdR hdΦ
  simp only [hline, area] at this
  rw [show Γ.squareCoord a = fun q => polarPlane (R q) (Φ q) from rfl, this]
  simp
  have := Γ.portScale_pos
  positivity

/-- The sectors of two ends at one disc meet only if the ends are the same. -/
lemma eq_of_squareCoord_eq {a b : Γ.Edge × Bool} (hv : Γ.endPoint a = Γ.endPoint b) {p q : Plane}
    (hp : p ∈ BandModel.vertexBox) (hq : q ∈ BandModel.vertexBox)
    (h : Γ.squareCoord a p = Γ.squareCoord b q) : a = b ∧ p = q := by
  obtain ⟨h0, -, h1⟩ := Γ.squareCoord_bounds hp
  obtain ⟨h0', -, h1'⟩ := Γ.squareCoord_bounds hq
  obtain ⟨rfl, hX, hψ⟩ := Γ.eq_of_sectorPoint_eq hv (by linarith) (by linarith) h1 h1' h
  refine ⟨rfl, ?_⟩
  ext i
  fin_cases i
  · simpa using hX
  · simpa [Γ.portScale_pos.ne'] using hψ

/-- The square of an end is a positive patch. -/
lemma isPositivePatch_endSquare (a : Γ.Edge × Bool) :
    IsPositivePatch Γ.middleOrientation BandModel.vertexBox (Γ.endSquare a) :=
  Γ.isPositivePatch_pieceAt_comp _ BandModel.isOpen_vertexBox
    (fun _ hp => (Γ.det_fderiv_squareCoord_pos a hp).1.contDiffWithinAt)
    (fun _ hp => Γ.squareCoord_mem a hp)
    (fun _ hp _ hq h => (Γ.eq_of_squareCoord_eq rfl hp hq h).2)
    (fun _ hp => (Γ.det_fderiv_squareCoord_pos a hp).2)

/-- The central square of a disc lies in it. -/
lemma centralSquare_mem (v : Γ.Vertex) {p : Plane} (hp : p ∈ BandModel.vertexBox) :
    (1 / 10 : ℝ) • p ∈ Γ.middleDomain (.inl v) := by
  show _ ∈ Metric.ball (0 : Plane) (5 / 2)
  have h2 : ‖p‖ ^ 2 < 5 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    nlinarith [hp 0, hp 1, abs_nonneg (p 0), abs_nonneg (p 1)]
  have h := abs_lt_of_sq_lt_sq' h2 (by norm_num)
  rw [mem_ball_zero_iff, norm_smul]
  norm_num
  linarith [h.2]

/-- The central square of a disc is a positive patch. -/
lemma isPositivePatch_centralSquare (v : Γ.Vertex) :
    IsPositivePatch Γ.middleOrientation BandModel.vertexBox (Γ.centralSquare v) := by
  refine Γ.isPositivePatch_pieceAt_comp _ BandModel.isOpen_vertexBox
    ((contDiff_const_smul (1 / 10 : ℝ)).contDiffOn) (fun _ hp => Γ.centralSquare_mem v hp)
    (smul_right_injective Plane (by norm_num : (1 / 10 : ℝ) ≠ 0)).injOn fun p _ => ?_
  rw [show (fun p : Plane => (1 / 10 : ℝ) • p) = ⇑((1 / 10 : ℝ) • ContinuousLinearMap.id ℝ Plane)
    from rfl, ContinuousLinearMap.fderiv, det_eq_area]
  simp [area]

/-! ## The band of an edge -/

/-- The coordinate along the rectangle at the parameter `p 0` of the band of an edge. -/
def bandParam (p : Plane) : ℝ := -3 + (1 + p 0) / 10

/-- The width of the band of an edge in its rectangle, in units of the tangent of the angle. -/
def bandProfile (τ : ℝ) : ℝ :=
  ((1 - Real.smoothTransition ((τ + 1) / 2)) * (4 + τ) +
    Real.smoothTransition ((τ + 1) / 2) * (4 - τ)) / Γ.width

/-- The band of an edge in the coordinates of its rectangle. -/
def slabCoord (p : Plane) : Plane :=
  !₂[bandParam p, Γ.bandProfile (bandParam p) * Real.tan (Γ.portScale * p 1 / 2)]

/-- The band of an edge in the coordinates of the disc at one of its ends. -/
def radialCoord (a : Γ.Edge × Bool) (p : Plane) : Plane :=
  sectorPoint (Γ.portAngle a) (4 - endSign a.2 * bandParam p)
    (-(endSign a.2) * (Γ.portScale * p 1 / 2))

/-- The band of an edge. -/
def edgeBand (e : Γ.Edge) (p : Plane) : Γ.middleSurface :=
  if |bandParam p| < 2 then Γ.pieceAt (.inr e) (Γ.slabCoord p)
  else if bandParam p < 0 then Γ.pieceAt (.inl (Γ.endPoint (e, false))) (Γ.radialCoord (e, false) p)
  else Γ.pieceAt (.inl (Γ.endPoint (e, true))) (Γ.radialCoord (e, true) p)

/-- The domain of the band of an edge. -/
lemma edgeBand_bounds {p : Plane} (hp : p ∈ BandModel.bandBox 58) :
    -(59 / 20) < bandParam p ∧ bandParam p < 59 / 20 ∧
      |Γ.portScale * p 1 / 2| < Γ.portScale / 2 := by
  obtain ⟨h0, h0', h1⟩ := hp
  refine ⟨by unfold bandParam; linarith, by unfold bandParam; linarith, ?_⟩
  rw [abs_div, abs_mul, abs_of_pos Γ.portScale_pos, abs_two]
  have := Γ.portScale_pos
  gcongr
  nlinarith

/-- The sign of an end has absolute value one. -/
lemma abs_endSign (s : Bool) : |endSign s| = 1 := by cases s <;> simp [endSign]

/-- The angle of the band of an edge in a disc. -/
lemma abs_radial_lt {p : Plane} (hp : p ∈ BandModel.bandBox 58) (s : Bool) :
    |-(endSign s) * (Γ.portScale * p 1 / 2)| < Γ.portScale / 2 := by
  rw [abs_mul, abs_neg, abs_endSign, one_mul]
  exact (Γ.edgeBand_bounds hp).2.2

/-- The profile of a band is positive and at most `6 / w` in the rectangle. -/
lemma bandProfile_bounds {τ : ℝ} (hτ : |τ| < 3) :
    0 < Γ.bandProfile τ ∧ (|τ| < 2 → Γ.bandProfile τ ≤ 6 / Γ.width) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hτ
  have hχ0 := Real.smoothTransition.nonneg ((τ + 1) / 2)
  have hχ1 := Real.smoothTransition.le_one ((τ + 1) / 2)
  set χ := Real.smoothTransition ((τ + 1) / 2)
  refine ⟨div_pos (by nlinarith) Γ.width_pos, fun hτ' => ?_⟩
  obtain ⟨h1', h2'⟩ := abs_lt.1 hτ'
  exact div_le_div_of_nonneg_right (by nlinarith) Γ.width_pos.le

/-- The band of an edge lies in its rectangle in the middle part. -/
lemma slabCoord_mem (e : Γ.Edge) {p : Plane} (hp : p ∈ BandModel.bandBox 58)
    (hτ : |bandParam p| < 2) : Γ.slabCoord p ∈ Γ.middleDomain (.inr e) := by
  have hk := Γ.portScale_pos
  have hkl := Γ.portScale_le
  obtain ⟨-, -, h1⟩ := Γ.edgeBand_bounds hp
  obtain ⟨hg0, hg⟩ := Γ.bandProfile_bounds (hτ.trans (by norm_num))
  have hpi := Real.two_le_pi
  have ht : |Real.tan (Γ.portScale * p 1 / 2)| ≤ Real.tan Γ.portScale := by
    have hx := abs_lt.1 h1
    have hmono := Real.strictMonoOn_tan.monotoneOn
    refine abs_le.2 ⟨?_, hmono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)⟩
    rw [← Real.tan_neg]
    exact hmono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  refine ⟨by simpa [slabCoord] using hτ, ?_⟩
  show |Γ.slabCoord p 1| < 1
  have htk : 0 ≤ Real.tan Γ.portScale := (abs_nonneg _).trans ht
  calc |Γ.slabCoord p 1| = Γ.bandProfile (bandParam p) * |Real.tan (Γ.portScale * p 1 / 2)| := by
        simp [slabCoord, abs_mul, abs_of_pos hg0]
    _ ≤ 6 / Γ.width * Real.tan Γ.portScale := mul_le_mul (hg hτ) ht (abs_nonneg _)
        (div_nonneg (by norm_num) Γ.width_pos.le)
    _ < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one Γ.width_pos]
      linarith [Γ.tan_portScale_lt]

/-- Beyond `± 7/4` the band of an edge lies in the disc of the end. -/
lemma radialCoord_mem {a : Γ.Edge × Bool} {p : Plane} (hp : p ∈ BandModel.bandBox 58)
    (hτ : 7 / 4 < endSign a.2 * bandParam p) :
    Γ.radialCoord a p ∈ Γ.middleDomain (.inl (Γ.endPoint a)) := by
  obtain ⟨h0, h0', -⟩ := Γ.edgeBand_bounds hp
  have hψ := Γ.abs_radial_lt hp a.2
  have hk := Γ.portScale_pos
  have hc := Γ.lt_cos_of_abs_lt (ψ := -(endSign a.2) * (Γ.portScale * p 1 / 2)) (by linarith)
  have hX : 0 ≤ 4 - endSign a.2 * bandParam p := by
    rcases a with ⟨e, _ | _⟩ <;> simp [endSign] <;> linarith
  show _ ∈ Metric.ball (0 : Plane) (5 / 2)
  rw [mem_ball_zero_iff, radialCoord, norm_sectorPoint _ hX (by linarith),
    div_lt_iff₀ (by linarith)]
  nlinarith

/-- In a port the two descriptions of the band of an edge agree. -/
lemma planePort_slabCoord {a : Γ.Edge × Bool} {p : Plane} (hp : p ∈ BandModel.bandBox 58)
    (hτ : 1 ≤ endSign a.2 * bandParam p) :
    planePort Γ.width (Γ.angle a) a.2 (Γ.slabCoord p) = Γ.radialCoord a p := by
  have hψ := Γ.abs_radial_lt hp a.2
  have hk := Γ.portScale_pos
  have hc := Γ.lt_cos_of_abs_lt (ψ := -(endSign a.2) * (Γ.portScale * p 1 / 2)) (by linarith)
  rw [planePort_eq_sectorPoint (ψ := -(endSign a.2) * (Γ.portScale * p 1 / 2)) (by linarith),
    sectorPoint_congr (Γ.coe_portAngle a).symm]
  · simp [radialCoord, slabCoord]
  · have hw := Γ.width_pos
    rcases a with ⟨e, _ | _⟩ <;> simp [endSign] at hτ ⊢
    · simp [slabCoord, bandProfile,
        Real.smoothTransition.zero_of_nonpos (show (bandParam p + 1) / 2 ≤ 0 by linarith)]
      field_simp
    · simp [slabCoord, bandProfile,
        Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ (bandParam p + 1) / 2 by linarith)]
      field_simp

/-- In the middle part the band of an edge is given in the rectangle. -/
lemma edgeBand_eq_slab {e : Γ.Edge} {p : Plane} (hτ : |bandParam p| < 2) :
    Γ.edgeBand e p = Γ.pieceAt (.inr e) (Γ.slabCoord p) := if_pos hτ

/-- Beyond `± 7/4` the band of an edge is given in the disc of the end. -/
lemma edgeBand_eq_radial {e : Γ.Edge} {s : Bool} {p : Plane} (hp : p ∈ BandModel.bandBox 58)
    (hτ : 7 / 4 < endSign s * bandParam p) :
    Γ.edgeBand e p = Γ.pieceAt (.inl (Γ.endPoint (e, s))) (Γ.radialCoord (e, s) p) := by
  by_cases h2 : |bandParam p| < 2
  · rw [edgeBand_eq_slab Γ h2]
    have hq := Γ.slabCoord_mem e hp h2
    have hs : (1 : ℝ) / 2 ≤ endSign s * Γ.slabCoord p 0 := by simp [slabCoord]; linarith
    have hport := Γ.planePort_slabCoord (a := (e, s)) hp (by linarith)
    rw [Γ.pieceAt_port (s := s) hq hs (by rw [hport]; exact Γ.radialCoord_mem hp hτ), hport]
  · unfold edgeBand
    rw [if_neg h2]
    cases s <;> simp [endSign] at hτ
    · rw [if_pos (by linarith)]
    · rw [if_neg (by linarith)]

/-- Where the band of an edge meets a middle disc it runs radially. -/
lemma exists_of_edgeBand_eq_pieceAt {e : Γ.Edge} {v : Γ.Vertex} {p q : Plane}
    (hp : p ∈ BandModel.bandBox 58) (hq : q ∈ Γ.middleDomain (.inl v))
    (h : Γ.edgeBand e p = Γ.pieceAt (.inl v) q) :
    ∃ s, v = Γ.endPoint (e, s) ∧ 3 / 2 < endSign s * bandParam p ∧
      q = Γ.radialCoord (e, s) p := by
  by_cases h2 : |bandParam p| < 2
  · rw [edgeBand_eq_slab Γ h2] at h
    rcases Γ.glued_of_pieceAt_eq (Γ.slabCoord_mem e hp h2) hq h with
      ⟨h, -⟩ | ⟨e', s, he, hv, hs, hq'⟩ | ⟨e', s, he, -⟩
    · exact absurd h (by simp)
    · cases Sum.inr.inj he
      simp [slabCoord] at hs
      refine ⟨s, Sum.inl.inj hv, hs, ?_⟩
      rw [hq', Γ.planePort_slabCoord (a := (e, s)) hp (by linarith)]
    · exact absurd he (by simp)
  · obtain ⟨s, hs⟩ : ∃ s, 7 / 4 < endSign s * bandParam p := by
      rcases le_abs'.1 (not_lt.1 h2) with h' | h'
      · exact ⟨false, by simp [endSign]; linarith⟩
      · exact ⟨true, by simp [endSign]; linarith⟩
    rw [Γ.edgeBand_eq_radial hp hs] at h
    rcases Γ.glued_of_pieceAt_eq (Γ.radialCoord_mem hp hs) hq h with
      ⟨hv, hq'⟩ | ⟨e', s', he, -⟩ | ⟨e', s', he, -⟩
    · exact ⟨s, (Sum.inl.inj hv).symm, by linarith, hq'.symm⟩
    · exact absurd he (by simp)
    · exact absurd he (by simp)

/-- The radial coordinates of bands determine the band and the parameters. -/
lemma eq_of_radialCoord_eq {a b : Γ.Edge × Bool} (hv : Γ.endPoint a = Γ.endPoint b) {p q : Plane}
    (hp : p ∈ BandModel.bandBox 58) (hq : q ∈ BandModel.bandBox 58)
    (h : Γ.radialCoord a p = Γ.radialCoord b q) : a = b ∧ p = q := by
  have h1 := Γ.abs_radial_lt hp a.2
  have h1' := Γ.abs_radial_lt hq b.2
  obtain ⟨l, l', -⟩ := Γ.edgeBand_bounds hp
  obtain ⟨m, m', -⟩ := Γ.edgeBand_bounds hq
  have hk := Γ.portScale_pos
  obtain ⟨rfl, hX, hψ⟩ := Γ.eq_of_sectorPoint_eq hv
    (by rcases a with ⟨e, _ | _⟩ <;> simp [endSign] <;> linarith)
    (by rcases b with ⟨e, _ | _⟩ <;> simp [endSign] <;> linarith)
    (by linarith) (by linarith) h
  refine ⟨rfl, ?_⟩
  have hs : endSign a.2 ≠ 0 := by rcases a.2 <;> simp [endSign]
  ext i
  fin_cases i
  · simpa [bandParam, hs] using hX
  · simpa [hs, hk.ne'] using hψ

/-- Equal points of the bands of edges have the same edge and parameters. -/
lemma eq_of_edgeBand_eq {e e' : Γ.Edge} {p q : Plane} (hp : p ∈ BandModel.bandBox 58)
    (hq : q ∈ BandModel.bandBox 58) (h : Γ.edgeBand e p = Γ.edgeBand e' q) : e = e' ∧ p = q := by
  have key : ∀ (e e' : Γ.Edge) (p q : Plane), p ∈ BandModel.bandBox 58 →
      q ∈ BandModel.bandBox 58 → ¬|bandParam p| < 2 → Γ.edgeBand e p = Γ.edgeBand e' q →
      e = e' ∧ p = q := by
    intro e e' p q hp hq hp2 h
    obtain ⟨s, hs⟩ : ∃ s, 7 / 4 < endSign s * bandParam p := by
      rcases le_abs'.1 (not_lt.1 hp2) with h' | h'
      · exact ⟨false, by simp [endSign]; linarith⟩
      · exact ⟨true, by simp [endSign]; linarith⟩
    obtain ⟨t, hv, -, hqc⟩ := Γ.exists_of_edgeBand_eq_pieceAt hq (Γ.radialCoord_mem hp hs)
      (h.symm.trans (Γ.edgeBand_eq_radial hp hs))
    obtain ⟨hab, hpq⟩ := Γ.eq_of_radialCoord_eq hv hp hq hqc
    exact ⟨congrArg Prod.fst hab, hpq⟩
  by_cases hp2 : |bandParam p| < 2
  · by_cases hq2 : |bandParam q| < 2
    · rw [edgeBand_eq_slab Γ hp2, edgeBand_eq_slab Γ hq2] at h
      rcases Γ.glued_of_pieceAt_eq (Γ.slabCoord_mem e hp hp2) (Γ.slabCoord_mem e' hq hq2) h with
        ⟨hee, hpq⟩ | ⟨e₁, s, -, he, -⟩ | ⟨e₁, s, -, he, -⟩
      · refine ⟨Sum.inr.inj hee, ?_⟩
        have h0 := congrArg (fun v : Plane => v 0) hpq
        have h1 := congrArg (fun v : Plane => v 1) hpq
        simp [slabCoord] at h0 h1
        rw [h0] at h1
        have hg := (Γ.bandProfile_bounds (hq2.trans (by norm_num))).1.ne'
        simp [hg] at h1
        obtain ⟨-, -, hx⟩ := Γ.edgeBand_bounds hp
        obtain ⟨-, -, hy⟩ := Γ.edgeBand_bounds hq
        have hpi := Real.two_le_pi
        have hk := Γ.portScale_pos
        have hkl := Γ.portScale_le
        have h1' := Real.strictMonoOn_tan.injOn
          ⟨by linarith [abs_lt.1 hx], by linarith [abs_lt.1 hx]⟩
          ⟨by linarith [abs_lt.1 hy], by linarith [abs_lt.1 hy]⟩ h1
        ext i
        fin_cases i
        · simpa [bandParam] using h0
        · simpa [hk.ne'] using h1'
      · exact absurd he (by simp)
      · exact absurd he (by simp)
    · exact (key e' e q p hq hp hq2 h.symm).imp Eq.symm Eq.symm
  · exact key e e' p q hp hq hp2 h

/-- The coordinates of a band in its rectangle have positive Jacobian determinant. -/
lemma det_fderiv_slabCoord_pos {p : Plane} (hp : p ∈ BandModel.bandBox 58)
    (hτ : |bandParam p| < 2) :
    ContDiffAt ℝ ∞ Γ.slabCoord p ∧ 0 < LinearMap.det (fderiv ℝ Γ.slabCoord p).toLinearMap := by
  obtain ⟨-, -, hψ⟩ := Γ.edgeBand_bounds hp
  have hk := Γ.portScale_pos
  have hc : 0 < Real.cos (Γ.portScale * p 1 / 2) := by
    linarith [Γ.lt_cos_of_abs_lt (ψ := Γ.portScale * p 1 / 2) (by linarith)]
  have hsm : ContDiffAt ℝ ∞ Γ.slabCoord p := contDiffAt_euclidean.2 fun i => by
    fin_cases i
    · simp [slabCoord, bandParam]; fun_prop
    · have hg : ContDiffAt ℝ ∞ (fun q : Plane => Γ.bandProfile (bandParam q)) p := by
        unfold bandProfile bandParam
        have := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
        fun_prop
      simpa [slabCoord] using hg.mul ((Real.contDiffAt_tan.2 hc.ne').comp p
        (show ContDiffAt ℝ ∞ (fun q : Plane => Γ.portScale * q 1 / 2) p by fun_prop))
  refine ⟨hsm, ?_⟩
  have hd := (hsm.differentiableAt (by simp)).hasFDerivAt
  have hline : ∀ (v : Plane) (i : Fin 2) (c : ℝ),
      HasDerivAt (fun t : ℝ => Γ.slabCoord (p + t • v) i) c 0 →
      fderiv ℝ Γ.slabCoord p v i = c := fun v i c h => by
    have h' : HasLineDerivAt ℝ (fun q : Plane => Γ.slabCoord q i) c p v := h
    simpa [Function.comp_def, h'.lineDeriv] using
      (((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp p hd).hasLineDerivAt
        v).lineDeriv.symm
  have h0 : fderiv ℝ Γ.slabCoord p axisVec 0 = 1 / 10 := by
    refine hline _ _ _ ?_
    simp [slabCoord, bandParam, axisVec]
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_add (p 0)).const_add 1).div_const 10
      |>.const_add (-3)
  have h10 : fderiv ℝ Γ.slabCoord p crossVec 0 = 0 := by
    refine hline _ _ _ ?_
    simp [slabCoord, bandParam, crossVec]
    exact hasDerivAt_const _ _
  have h11 : fderiv ℝ Γ.slabCoord p crossVec 1 = Γ.bandProfile (bandParam p) *
      (1 / Real.cos (Γ.portScale * p 1 / 2) ^ 2 * (Γ.portScale / 2)) := by
    refine hline _ _ _ ?_
    simp [slabCoord, bandParam, crossVec]
    have hin : HasDerivAt (fun t : ℝ => Γ.portScale * (p 1 + t) / 2) (Γ.portScale / 2) 0 := by
      simpa using ((((hasDerivAt_id' (0 : ℝ)).const_add (p 1)).const_mul Γ.portScale).div_const 2)
    simpa [one_div] using (((Real.hasDerivAt_tan (x := Γ.portScale * (p 1 + 0) / 2)
      (by simpa using hc.ne')).comp 0 hin).const_mul _)
  rw [BandModel.det_fderiv_eq_area, area, h0, h10, h11]
  simp
  have := (Γ.bandProfile_bounds (hτ.trans (by norm_num))).1
  positivity

/-- The coordinates of a band in a disc have positive Jacobian determinant. -/
lemma det_fderiv_radialCoord_pos (a : Γ.Edge × Bool) {p : Plane} (hp : p ∈ BandModel.bandBox 58) :
    ContDiffAt ℝ ∞ (Γ.radialCoord a) p ∧
      0 < LinearMap.det (fderiv ℝ (Γ.radialCoord a) p).toLinearMap := by
  obtain ⟨l, l', -⟩ := Γ.edgeBand_bounds hp
  have hψ := Γ.abs_radial_lt hp a.2
  have hk := Γ.portScale_pos
  set s := endSign a.2
  have hc : 0 < Real.cos (-s * (Γ.portScale * p 1 / 2)) := by
    linarith [Γ.lt_cos_of_abs_lt (ψ := -s * (Γ.portScale * p 1 / 2)) (by linarith)]
  set R : Plane → ℝ := fun q =>
    (4 - s * bandParam q) / Real.cos (-s * (Γ.portScale * q 1 / 2))
  set Φ : Plane → ℝ := fun q => Γ.portAngle a + -s * (Γ.portScale * q 1 / 2)
  have hR : ContDiffAt ℝ ∞ R p := ContDiffAt.div (by unfold bandParam; fun_prop)
    (Real.contDiff_cos.contDiffAt.comp p (by fun_prop)) hc.ne'
  have hΦ : ContDiffAt ℝ ∞ Φ p := by fun_prop
  refine ⟨contDiffAt_polarPlane hR hΦ, ?_⟩
  have hdR := (hR.differentiableAt (by simp)).hasFDerivAt
  have hdΦ := (hΦ.differentiableAt (by simp)).hasFDerivAt
  have hR0 : fderiv ℝ R p axisVec = (-s / 10) / Real.cos (-s * (Γ.portScale * p 1 / 2)) := by
    rw [← (hdR.hasLineDerivAt _).lineDeriv]
    refine HasLineDerivAt.lineDeriv ?_
    show HasDerivAt (fun t : ℝ => R (p + t • axisVec)) _ 0
    simp [R, bandParam, axisVec]
    simpa [neg_div, div_eq_mul_inv] using
      ((((((hasDerivAt_id' (0 : ℝ)).const_add (p 0)).const_add 1).div_const
        10).const_add (-3)).const_mul s |>.const_sub 4).div_const
        (Real.cos (s * (Γ.portScale * p 1 / 2)))
  have hΦ0 : fderiv ℝ Φ p axisVec = 0 := by
    rw [← (hdΦ.hasLineDerivAt _).lineDeriv]
    refine HasLineDerivAt.lineDeriv ?_
    show HasDerivAt (fun t : ℝ => Φ (p + t • axisVec)) _ 0
    simp [Φ, axisVec]
    exact hasDerivAt_const _ _
  have hΦ1 : fderiv ℝ Φ p crossVec = -s * (Γ.portScale / 2) := by
    rw [← (hdΦ.hasLineDerivAt _).lineDeriv]
    refine HasLineDerivAt.lineDeriv ?_
    show HasDerivAt (fun t : ℝ => Φ (p + t • crossVec)) _ 0
    simp [Φ, crossVec]
    simpa [mul_add, add_div] using (((((hasDerivAt_id' (0 : ℝ)).const_add (p 1)).const_mul
      Γ.portScale).div_const 2).const_mul s).neg.const_add (Γ.portAngle a)
  have hdet := det_fderiv_polarPlane hdR hdΦ
  rw [show Γ.radialCoord a = fun q => polarPlane (R q) (Φ q) from rfl, hdet]
  have hRp : 0 < R p := div_pos (by rcases a with ⟨e, _ | _⟩ <;> simp [s, endSign] <;> linarith) hc
  refine mul_pos hRp ?_
  simp only [axisVec, crossVec] at hR0 hΦ0 hΦ1
  simp [area, hR0, hΦ0, hΦ1]
  have hs : s * s = 1 := endSign_mul_self a.2
  have : -s / 10 / Real.cos (s * (Γ.portScale * p 1 / 2)) * (s * (Γ.portScale / 2)) =
      -(Γ.portScale / 20 / Real.cos (s * (Γ.portScale * p 1 / 2))) := by
    rw [show -s / 10 / Real.cos (s * (Γ.portScale * p 1 / 2)) * (s * (Γ.portScale / 2)) =
      -(s * s * (Γ.portScale / 20 / Real.cos (s * (Γ.portScale * p 1 / 2)))) by ring, hs, one_mul]
  rw [this]
  rw [neg_mul, Real.cos_neg] at hc
  have : 0 < Γ.portScale / 20 / Real.cos (s * (Γ.portScale * p 1 / 2)) := by positivity
  linarith

/-- The band of an edge is a positive patch. -/
lemma isPositivePatch_edgeBand (e : Γ.Edge) :
    IsPositivePatch Γ.middleOrientation (BandModel.bandBox 58) (Γ.edgeBand e) := by
  have hcont : Continuous bandParam := by unfold bandParam; fun_prop
  have hlocal : ∀ p ∈ BandModel.bandBox 58, ∃ (i : Γ.Vertex ⊕ Γ.Edge) (g : Plane → Plane),
      g p ∈ Γ.middleDomain i ∧ ContDiffAt ℝ ∞ g p ∧
      0 < LinearMap.det (fderiv ℝ g p).toLinearMap ∧ Γ.edgeBand e =ᶠ[𝓝 p] Γ.pieceAt i ∘ g := by
    intro p hp
    by_cases h2 : |bandParam p| < 2
    · obtain ⟨hs, hd⟩ := Γ.det_fderiv_slabCoord_pos hp h2
      refine ⟨.inr e, _, Γ.slabCoord_mem e hp h2, hs, hd, ?_⟩
      filter_upwards [(hcont.abs).continuousAt.preimage_mem_nhds (Iio_mem_nhds h2)] with q hq
      exact Γ.edgeBand_eq_slab hq
    · obtain ⟨s, hs⟩ : ∃ s, 7 / 4 < endSign s * bandParam p := by
        rcases le_abs'.1 (not_lt.1 h2) with h' | h'
        · exact ⟨false, by simp [endSign]; linarith⟩
        · exact ⟨true, by simp [endSign]; linarith⟩
      obtain ⟨hsm, hd⟩ := Γ.det_fderiv_radialCoord_pos (e, s) hp
      refine ⟨.inl (Γ.endPoint (e, s)), _, Γ.radialCoord_mem hp hs, hsm, hd, ?_⟩
      filter_upwards [(BandModel.isOpen_bandBox 58).mem_nhds hp,
        (continuous_const.mul hcont).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hs)] with q hq hq'
      exact Γ.edgeBand_eq_radial hq hq'
  refine ⟨fun p hp => ?_, fun p hp q hq h => (Γ.eq_of_edgeBand_eq hp hq h).2,
    fun p _ => BoundarylessManifold.isInteriorPoint, fun p hp => ?_⟩ <;>
    obtain ⟨i, g, hm, hg, hd, hev⟩ := hlocal p hp <;>
    have hP := Γ.isPositivePatch_pieceAt i <;>
    have hPc := hP.smooth.contMDiffAt ((Γ.middleDomain i).isOpen.mem_nhds hm)
  · exact ((hPc.comp p hg.contMDiffAt).congr_of_eventuallyEq hev).contMDiffWithinAt
  · exact ((hP.positive _ hm).comp (BandModel.preservesOrientationAt_standard_iff.2 hd)
      (hPc.mdifferentiableAt (by simp))
      (hg.contMDiffAt.mdifferentiableAt (by simp))).congr hev

/-- The band of an edge starts in the square of its first end. -/
lemma edgeBand_start (e : Γ.Edge) {p : Plane} (hp : p ∈ BandModel.bandBox 58) (h : p 0 < 1 / 2) :
    Γ.edgeBand e p = Γ.endSquare (e, false) (BandModel.outPort 0 (1 / 2) p) := by
  rw [Γ.edgeBand_eq_radial (s := false) hp
    (by simp [bandParam, endSign]; linarith [hp.1])]
  simp [endSquare, squareCoord, radialCoord, BandModel.outPort, BandModel.quarterTurn, endSign,
    bandParam]
  ring_nf

/-- The band of an edge ends in the square of its last end. -/
lemma edgeBand_end (e : Γ.Edge) {p : Plane} (hp : p ∈ BandModel.bandBox 58)
    (h : 58 - 1 / 2 < p 0) :
    Γ.edgeBand e p = Γ.endSquare (e, true) (BandModel.inPort 0 (1 / 2) 58 p) := by
  rw [Γ.edgeBand_eq_radial (s := true) hp (by simp [bandParam, endSign]; linarith [hp.2.1])]
  simp [endSquare, squareCoord, radialCoord, BandModel.inPort, BandModel.quarterTurn, endSign,
    bandParam]
  ring_nf

/-- The band of an edge meets the squares only at its ends. -/
lemma edgeBand_square {e : Γ.Edge} {a : Γ.Edge × Bool} {p q : Plane}
    (hp : p ∈ BandModel.bandBox 58) (hq : q ∈ BandModel.vertexSquare)
    (h : Γ.edgeBand e p = Γ.endSquare a q) :
    (p 0 ≤ 0 ∧ a = (e, false)) ∨ (58 ≤ p 0 ∧ a = (e, true)) := by
  have hq' : q ∈ BandModel.vertexBox := fun i => (hq i).trans_lt (by norm_num)
  obtain ⟨s, hv, hs, hc⟩ := Γ.exists_of_edgeBand_eq_pieceAt hp (Γ.squareCoord_mem a hq') h
  obtain ⟨h0, -, h1⟩ := Γ.squareCoord_bounds hq'
  obtain ⟨l, l', -⟩ := Γ.edgeBand_bounds hp
  have hψ := Γ.abs_radial_lt hp s
  have hk := Γ.portScale_pos
  obtain ⟨rfl, hX, -⟩ := Γ.eq_of_sectorPoint_eq (b := (e, s)) hv (by linarith)
    (by cases s <;> simp [endSign] <;> linarith) h1 (by linarith) hc
  obtain ⟨hq0, hq0'⟩ := abs_le.1 (hq 0)
  cases s <;> simp [endSign, bandParam] at hX ⊢ <;> linarith

end GraphModel

end Canon.Skein
