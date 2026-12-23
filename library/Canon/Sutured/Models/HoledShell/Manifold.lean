/-
The shell without a small ball about a point of its equator.
-/
import Canon.Lemmas.Manifold.OutwardOfNegative
import Canon.Lemmas.Sutured.DiagramOfField.Frames
import Canon.Sutured.Models.HoledShell.Chart
import Canon.Sutured.Models.ShellSutures

/-!
# The holed shell

`Sutured.HoledShell` is `Sutured.Shell` without the open ball of radius `1/2` of the chart
`Sutured.HoledShell.chart`: the 3-sphere less three balls.  It is a regular superlevel set of
space, with the orientation of space.

## Main results

* `Sutured.HoledShell.mem_carrier_iff`: its points.
* `Sutured.HoledShell.isBoundaryPoint_iff`: its boundary.
* `Sutured.HoledShell.isOutwardPointing_shell`, `isOutwardPointing_hole`: outward vectors.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Module Set Manifold Filter

noncomputable section

namespace Sutured

namespace HoledShell

open Shell (Space level)

/-- The margin in the chart. -/
def chartMargin (y : Space) : ℝ :=
  (1 - Real.smoothTransition (‖y‖ ^ 2 - 1)) * (‖y‖ ^ 2 - 1 / 4) +
    Real.smoothTransition (‖y‖ ^ 2 - 1)

theorem chartMargin_of_far {y : Space} (hy : 2 ≤ ‖y‖) : chartMargin y = 1 := by
  rw [chartMargin, Real.smoothTransition.one_of_one_le (by nlinarith)]
  ring

theorem contDiff_chartMargin : ContDiff ℝ ∞ chartMargin := by
  have hn : ContDiff ℝ ∞ fun y : Space => ‖y‖ ^ 2 := contDiff_norm_sq ℝ
  have hb : ContDiff ℝ ∞ fun y : Space => Real.smoothTransition (‖y‖ ^ 2 - 1) :=
    Real.smoothTransition.contDiff.comp (hn.sub contDiff_const)
  exact ((contDiff_const.sub hb).mul (hn.sub contDiff_const)).add hb

theorem chartMargin_pos {y : Space} (hy : 1 / 2 < ‖y‖) : 0 < chartMargin y := by
  have h1 : 0 < ‖y‖ ^ 2 - 1 / 4 := by nlinarith
  have hb := Real.smoothTransition.nonneg (‖y‖ ^ 2 - 1)
  rcases (Real.smoothTransition.le_one (‖y‖ ^ 2 - 1)).lt_or_eq with h | h
  · have := mul_pos (sub_pos.2 h) h1
    unfold chartMargin
    linarith
  · simp [chartMargin, h]

theorem chartMargin_of_le {y : Space} (hy : ‖y‖ ≤ 1) : chartMargin y = ‖y‖ ^ 2 - 1 / 4 := by
  rw [chartMargin, Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg y])]
  ring

/-- The function on space that is negative exactly in the removed ball. -/
def margin (x : Space) : ℝ := extend chartMargin 1 x

theorem contDiff_margin : ContDiff ℝ ∞ margin :=
  contDiff_iff_contDiffAt.2 fun x =>
    contDiffAt_extend (fun _ h => chartMargin_of_far h) x fun _ => contDiff_chartMargin.contDiffAt

theorem margin_point {y : Space} (hy : y ∈ box) : margin (point y) = chartMargin y :=
  extend_point (fun _ h => chartMargin_of_far h) hy

theorem margin_of_far {x : Space} (hx : x ∈ domain → 1 / 2 < ‖coord x‖) : 0 < margin x := by
  by_cases h : x ∈ domain
  · rw [margin, extend_of_mem (fun _ h => chartMargin_of_far h) h]
    exact chartMargin_pos (hx h)
  · rw [margin, extend_eq_of_far (fun _ h => chartMargin_of_far h) fun h' => absurd h' h]
    exact one_pos

/-- A point with margin at most zero lies in the closed ball. -/
theorem exists_of_margin_nonpos {x : Space} (hx : margin x ≤ 0) :
    ∃ y ∈ box, point y = x ∧ ‖y‖ ≤ 1 / 2 := by
  by_contra hn
  push Not at hn
  refine absurd hx (not_le.2 (margin_of_far fun h => ?_))
  exact hn (coord x) (coord_mem h) (point_coord h)

theorem shellGauge_pos_of_mem_domain {x : Space} (hx : x ∈ domain) : 0 < Shell.gauge x := by
  have := abs_lt.1 hx.2
  unfold Shell.gauge
  nlinarith

/-- The function whose superlevel set is the holed shell. -/
def gauge (x : Space) : ℝ := Shell.gauge x * margin x

/-- The points of the holed shell in space. -/
def carrier : Set Space := {x | 0 ≤ gauge x}

end HoledShell

/-- The shell without a small open ball about a point of its equator. -/
def HoledShell : Type := HoledShell.carrier

namespace HoledShell

open Shell (Space level)

/-- The points of the holed shell are those of the shell outside the open ball. -/
theorem mem_carrier_iff {x : Space} : x ∈ carrier ↔ x ∈ Shell.carrier ∧ 0 ≤ margin x := by
  show 0 ≤ Shell.gauge x * margin x ↔ 0 ≤ Shell.gauge x ∧ 0 ≤ margin x
  refine ⟨fun h => ?_, fun h => mul_nonneg h.1 h.2⟩
  rcases lt_or_ge 0 (margin x) with hm | hm
  · exact ⟨nonneg_of_mul_nonneg_left h hm, hm.le⟩
  · obtain ⟨y, hy, rfl, -⟩ := exists_of_margin_nonpos hm
    have hg := shellGauge_pos_of_mem_domain (point_mem hy)
    exact ⟨hg.le, nonneg_of_mul_nonneg_right h hg⟩

theorem contDiff_gauge : ContDiff ℝ ∞ gauge := Shell.contDiff_gauge.mul contDiff_margin

theorem fderiv_gauge (x v : Space) : fderiv ℝ gauge x v =
    Shell.gauge x * fderiv ℝ margin x v + margin x * fderiv ℝ Shell.gauge x v := by
  rw [show gauge = fun x => Shell.gauge x * margin x from rfl,
    fderiv_fun_mul (Shell.contDiff_gauge.differentiable (by simp) x)
      (contDiff_margin.differentiable (by simp) x)]
  simp

/-- The differential of the margin on the removed sphere, in the chart. -/
theorem fderiv_margin_point {y : Space} (hy : y ∈ box) (hn : ‖y‖ < 1) (v : Space) :
    fderiv ℝ margin (point y) (fderiv ℝ point y v) = 2 * ⟪y, v⟫ := by
  have h1 : HasFDerivAt (margin ∘ point) _ y :=
    (contDiff_margin.differentiable (by simp) _).hasFDerivAt.comp y
      ((contDiffAt_point hy).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (margin ∘ point) (2 • innerSL ℝ y) y := by
    refine ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.sub_const (1 / 4)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_box.eventually_mem hy,
      (isOpen_lt continuous_norm continuous_const).mem_nhds hn] with z hz hz1
    rw [Function.comp_apply, margin_point hz, chartMargin_of_le (le_of_lt hz1)]
  simpa using congrArg (fun L => L v) (h1.unique h2)

theorem exists_of_margin_eq_zero {x : Space} (hx : margin x = 0) :
    ∃ y ∈ box, point y = x ∧ ‖y‖ = 1 / 2 := by
  obtain ⟨y, hy, rfl, hle⟩ := exists_of_margin_nonpos hx.le
  refine ⟨y, hy, rfl, ?_⟩
  rw [margin_point hy, chartMargin_of_le (by linarith)] at hx
  nlinarith [norm_nonneg y]

theorem regular (x : Space) (hx : gauge x = 0) :
    Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) gauge x) := by
  rw [mfderiv_eq_fderiv]
  show Function.Surjective (fun v => (fderiv ℝ gauge x v : ℝ))
  suffices h : ∃ v, fderiv ℝ gauge x v ≠ 0 by
    obtain ⟨v, hv⟩ := h
    intro (r : ℝ)
    refine ⟨(r / fderiv ℝ gauge x v) • v, ?_⟩
    show fderiv ℝ gauge x ((r / fderiv ℝ gauge x v) • v) = r
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  rcases mul_eq_zero.1 hx with h | h
  · have hm : margin x ≠ 0 := fun hm => by
      obtain ⟨y, hy, rfl, -⟩ := exists_of_margin_eq_zero hm
      exact (shellGauge_pos_of_mem_domain (point_mem hy)).ne' h
    have hs := Shell.regular x h
    rw [mfderiv_eq_fderiv] at hs
    obtain ⟨v, hv⟩ := hs (1 : ℝ)
    have key : ∀ w : Space, fderiv ℝ Shell.gauge x w = 1 → fderiv ℝ gauge x w ≠ 0 := fun w hw => by
      rw [fderiv_gauge, h, hw, zero_mul, zero_add, mul_one]
      exact hm
    exact ⟨v, key v hv⟩
  · obtain ⟨y, hy, rfl, hn⟩ := exists_of_margin_eq_zero h
    refine ⟨fderiv ℝ point y y, ?_⟩
    rw [fderiv_gauge, h, zero_mul, add_zero, fderiv_margin_point hy (by linarith),
      real_inner_self_eq_norm_sq, hn]
    exact mul_ne_zero (shellGauge_pos_of_mem_domain (point_mem hy)).ne' (by norm_num)

theorem mem_interior_of_pos {x : Space} (hx : 0 < gauge x) : x ∈ interior carrier :=
  mem_interior.2 ⟨{y | 0 < gauge y}, fun y (hy : 0 < gauge y) => (le_of_lt hy : 0 ≤ gauge y),
    isOpen_lt continuous_const contDiff_gauge.continuous, hx⟩

theorem exists_chart (x : carrier) :
    ∃ c : SubdomainChart 3 carrier, (x : Space) ∈ c.toFlat.source := by
  rcases (show 0 ≤ gauge x from x.2).lt_or_eq with h | h
  · exact SubdomainChart.exists_of_mem_interior (mem_interior_of_pos h)
  · exact (exists_subdomainChart_superlevel (m := 2) contDiff_gauge.contMDiff
      (fun _ => Iff.rfl) regular h.symm).imp fun c hc => hc.1

instance : TopologicalSpace HoledShell := inferInstanceAs (TopologicalSpace carrier)

instance : T2Space HoledShell := inferInstanceAs (T2Space carrier)

instance : SecondCountableTopology HoledShell :=
  inferInstanceAs (SecondCountableTopology carrier)

instance instChartedSpace : ChartedSpace (EuclideanHalfSpace 3) HoledShell :=
  SubdomainChart.chartedSpace exists_chart

instance : IsManifold (𝓡∂ 3) ∞ HoledShell := SubdomainChart.isManifold exists_chart

instance : CompactSpace HoledShell :=
  isCompact_iff_compactSpace.1 <| Shell.isCompact_carrier.of_isClosed_subset
    (isClosed_le continuous_const contDiff_gauge.continuous) fun _ hx => (mem_carrier_iff.1 hx).1

/-- The point of space underlying a point of the holed shell. -/
def val (p : HoledShell) : Space := Subtype.val p

/-- The point of the holed shell given by a point of space in it. -/
def mk (x : Space) (hx : x ∈ carrier) : HoledShell := ⟨x, hx⟩

@[simp]
theorem val_mk (x : Space) (hx : x ∈ carrier) : (mk x hx).val = x := rfl

theorem ext {p q : HoledShell} (h : p.val = q.val) : p = q := Subtype.ext h

theorem val_mem (p : HoledShell) : p.val ∈ carrier := p.2

theorem val_mem_shell (p : HoledShell) : p.val ∈ Shell.carrier := (mem_carrier_iff.1 p.2).1

theorem margin_nonneg (p : HoledShell) : 0 ≤ margin p.val := (mem_carrier_iff.1 p.2).2

theorem continuous_val : Continuous val := continuous_subtype_val

theorem isEmbedding_val : Topology.IsEmbedding val := Topology.IsEmbedding.subtypeVal

theorem val_ne_zero (p : HoledShell) : p.val ≠ 0 :=
  norm_pos_iff.1 (Shell.norm_val_pos (Shell.mk _ (val_mem_shell p)))

theorem sq_level_le (p : HoledShell) : level p.val ^ 2 ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).2 (Shell.abs_level_le (val_mem_shell p))

theorem half_le_norm_coord (p : HoledShell) (h : p.val ∈ domain) : 1 / 2 ≤ ‖coord p.val‖ := by
  have h0 := margin_nonneg p
  rw [margin, extend_of_mem (fun _ h => chartMargin_of_far h) h] at h0
  by_contra hn
  rw [not_le] at hn
  rw [chartMargin_of_le (by linarith)] at h0
  nlinarith [norm_nonneg (coord p.val)]

theorem point_mem_carrier {y : Space} (hy : y ∈ box) (hn : 1 / 2 ≤ ‖y‖) : point y ∈ carrier := by
  refine mem_carrier_iff.2 ⟨(shellGauge_pos_of_mem_domain (point_mem hy)).le, ?_⟩
  rw [margin_point hy]
  rcases hn.lt_or_eq with h | h
  · exact (chartMargin_pos h).le
  · rw [chartMargin_of_le (by linarith), ← h]
    norm_num

theorem contMDiff_val : ContMDiff (𝓡∂ 3) 𝓘(ℝ, Space) ∞ val :=
  SubdomainChart.contMDiff_val exists_chart

theorem bijective_mfderiv_val (p : HoledShell) :
    Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) val p) :=
  SubdomainChart.bijective_mfderiv_val exists_chart p

theorem bijective_mvfderiv_val (p : HoledShell) :
    Function.Bijective (mvfderiv (𝓡∂ 3) val p) := bijective_mfderiv_val p

/-- A map into the holed shell is smooth when it is smooth into space. -/
theorem contMDiff_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {f : X → HoledShell} (hf : ContMDiff J 𝓘(ℝ, Space) ∞ fun x => (f x).val) :
    ContMDiff J (𝓡∂ 3) ∞ f :=
  fun x => SubdomainChart.contMDiffWithinAt_of_comp_val exists_chart (hf x)

/-- The boundary is the zero set of the gauge. -/
theorem isBoundaryPoint_iff (p : HoledShell) :
    (𝓡∂ 3).IsBoundaryPoint p ↔ gauge p.val = 0 := by
  rcases (show 0 ≤ gauge p.val from p.2).lt_or_eq with h | h
  · refine iff_of_false (fun hb => ?_) h.ne'
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint p).1
      (SubdomainChart.isInteriorPoint_of_mem_interior exists_chart (mem_interior_of_pos h)) hb
  · obtain ⟨c, hcp, hc⟩ := exists_subdomainChart_superlevel (m := 2) contDiff_gauge.contMDiff
      (fun _ => Iff.rfl) regular h.symm
    refine (SubdomainChart.isBoundaryPoint_iff exists_chart c p hcp).trans ?_
    show c.toFlat p.val 0 = 0 ↔ _
    exact iff_of_eq (congrArg (· = 0) (hc _ hcp))

/-- The boundary is made of the two spheres of the shell and the sphere around the hole. -/
theorem mem_boundary_iff (p : HoledShell) :
    p ∈ (𝓡∂ 3).boundary HoledShell ↔ level p.val ^ 2 = 1 ∨ margin p.val = 0 := by
  refine (isBoundaryPoint_iff p).trans ?_
  rw [gauge, mul_eq_zero, Shell.gauge, sub_eq_zero, eq_comm]

/-- The interior is the rest. -/
theorem mem_interior_iff (p : HoledShell) :
    p ∈ (𝓡∂ 3).interior HoledShell ↔ level p.val ^ 2 < 1 ∧ 0 < margin p.val := by
  show (𝓡∂ 3).IsInteriorPoint p ↔ _
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  show ¬ p ∈ (𝓡∂ 3).boundary HoledShell ↔ _
  rw [mem_boundary_iff, not_or]
  exact ⟨fun h => ⟨lt_of_le_of_ne (sq_level_le p) h.1,
    lt_of_le_of_ne (margin_nonneg p) (Ne.symm h.2)⟩, fun h => ⟨h.1.ne, h.2.ne'⟩⟩

/-- The orientation of space. -/
def orientation : Manifold.Orientation (𝓡∂ 3) HoledShell :=
  (Manifold.Orientation.euclidean 3).comap val (contMDiff_val.of_le (by simp))
    bijective_mfderiv_val

/-- Outward vectors are those in whose direction the gauge decreases. -/
theorem isOutwardPointing_iff {p : HoledShell} (hp : gauge p.val = 0)
    (v : TangentSpace (𝓡∂ 3) p) :
    IsOutwardPointing (𝓡∂ 3) p v ↔ fderiv ℝ gauge p.val (mvfderiv (𝓡∂ 3) val p v) < 0 := by
  have hg : MDifferentiableAt 𝓘(ℝ, Space) 𝓘(ℝ, ℝ) gauge p.val :=
    (contDiff_gauge.contMDiff p.val).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, Space) val p :=
    (contMDiff_val p).mdifferentiableAt (by simp)
  have happ : ∀ u : TangentSpace (𝓡∂ 3) p,
      @id ℝ (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (gauge ∘ val) p u) =
        fderiv ℝ gauge p.val (mvfderiv (𝓡∂ 3) val p u) := fun u => by
    rw [mfderiv_comp p hg hval, mfderiv_eq_fderiv]
    rfl
  have hne : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (gauge ∘ val) p ≠ 0 := fun h => by
    have hs := regular p.val hp
    rw [mfderiv_eq_fderiv] at hs
    obtain ⟨u, hu⟩ := hs (1 : ℝ)
    obtain ⟨u', rfl⟩ := (bijective_mvfderiv_val p).2 u
    have h1 := happ u'
    rw [h] at h1
    exact one_ne_zero (α := ℝ) (hu.symm.trans h1.symm)
  rw [isOutwardPointing_iff_mfderiv_neg (f := gauge ∘ val) ((isBoundaryPoint_iff p).2 hp)
    (hg.comp p hval) (fun x => hp.le.trans x.2) hne, happ]

/-- On the spheres of the shell outward vectors have positive product with the position times
the level. -/
theorem isOutwardPointing_shell {p : HoledShell} (hp : level p.val ^ 2 = 1)
    (v : TangentSpace (𝓡∂ 3) p) :
    IsOutwardPointing (𝓡∂ 3) p v ↔ 0 < level p.val * ⟪p.val, mvfderiv (𝓡∂ 3) val p v⟫ := by
  have hs : Shell.gauge p.val = 0 := by rw [Shell.gauge, hp, sub_self]
  have hm : 0 < margin p.val := margin_of_far fun h => by
    exact absurd hs (shellGauge_pos_of_mem_domain h).ne'
  rw [isOutwardPointing_iff (by rw [gauge, hs, zero_mul]), fderiv_gauge, hs, zero_mul, zero_add,
    Shell.fderiv_gauge]
  constructor <;> intro h <;> nlinarith

/-- On the sphere around the hole outward vectors point, in the chart, to the centre. -/
theorem isOutwardPointing_hole {p : HoledShell} {y : Space} (hy : y ∈ box) (hn : ‖y‖ = 1 / 2)
    (hp : p.val = point y) {v : TangentSpace (𝓡∂ 3) p} {u : Space}
    (hv : mvfderiv (𝓡∂ 3) val p v = fderiv ℝ point y u) :
    IsOutwardPointing (𝓡∂ 3) p v ↔ ⟪y, u⟫ < 0 := by
  have hm : margin p.val = 0 := by
    rw [hp, margin_point hy, chartMargin_of_le (by linarith), hn]
    norm_num
  have hg := shellGauge_pos_of_mem_domain (point_mem hy)
  rw [isOutwardPointing_iff (by rw [gauge, hm, mul_zero]), fderiv_gauge, hm, zero_mul, add_zero,
    hv, hp, fderiv_margin_point hy (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- The tangent space at a point is space. -/
def tangentEquiv (p : HoledShell) : Space ≃L[ℝ] Space :=
  (LinearEquiv.ofBijective
    (LinearMap.mk ⟨fun v => mvfderiv (𝓡∂ 3) val p v, fun v w => map_add _ v w⟩
      fun r v => map_smul _ r v : Space →ₗ[ℝ] Space)
    (bijective_mvfderiv_val p)).toContinuousLinearEquiv

/-- The tangent vector with a given image in space. -/
def vector (W : Space → Space) (p : HoledShell) : TangentSpace (𝓡∂ 3) p :=
  (tangentEquiv p).symm (W p.val)

theorem mvfderiv_vector (W : Space → Space) (p : HoledShell) :
    mvfderiv (𝓡∂ 3) val p (vector W p) = W p.val :=
  (tangentEquiv p).apply_symm_apply _

/-- A smooth field of space restricts to a smooth field. -/
theorem contMDiff_vector {W : Space → Space} (hW : ∀ x : Space, x ≠ 0 → ContDiffAt ℝ ∞ W x) :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun p => (⟨p, vector W p⟩ : TangentBundle (𝓡∂ 3) HoledShell)) := by
  refine contMDiff_totalSpaceMk_symm_mvfderiv contMDiff_val tangentEquiv (fun p v => rfl) ?_
  intro p
  exact ((hW p.val (val_ne_zero p)).contMDiffAt).comp p (contMDiff_val p)

/-- Three tangent vectors make a positive frame when their images in space have positive
determinant. -/
theorem isPositiveFrame_of_det_pos {p : HoledShell} (v : Fin 3 → TangentSpace (𝓡∂ 3) p)
    (h : 0 < spaceDet fun i => mvfderiv (𝓡∂ 3) val p (v i)) :
    IsPositiveFrame orientation p v := by
  have hli := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.is_basis_iff_det.2
    (isUnit_iff_ne_zero.2 h.ne')).1
  have : Nonempty (Fin (finrank ℝ Space)) := ⟨Fin.cast finrank_euclideanSpace_fin.symm 0⟩
  let b : Basis (Fin (finrank ℝ Space)) ℝ (TangentSpace (𝓡∂ 3) p) :=
    basisOfLinearIndependentOfCardEqFinrank
      ((LinearIndependent.of_comp (mvfderiv (𝓡∂ 3) val p).toLinearMap hli).comp
        (Fin.cast finrank_euclideanSpace_fin) (Fin.cast_injective _))
      (Fintype.card_fin _)
  have hb : ∀ i, b i = v (Fin.cast finrank_euclideanSpace_fin i) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i
  refine ⟨b, hb, ?_⟩
  obtain ⟨A, hA, hAo⟩ :=
    Manifold.Orientation.preserves_comap (Manifold.Orientation.euclidean 3) val
      (contMDiff_val.of_le (by simp)) bijective_mfderiv_val p
  have hAo' : _root_.Orientation.map (Fin (finrank ℝ Space)) A (orientation.toFun p) =
      (Manifold.Orientation.euclidean 3).toFun p.val :=
    (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo
  obtain ⟨bE, hbE1, hbE2⟩ : ∃ bE : Basis (Fin (finrank ℝ Space)) ℝ Space,
      (∀ k, bE k = A (b k)) ∧
        bE.orientation = _root_.Orientation.map (Fin (finrank ℝ Space)) A b.orientation :=
    ⟨b.map A, fun k => Basis.map_apply _ _ _, Basis.orientation_map _ _⟩
  have hdet : spaceDet (fun i => mvfderiv (𝓡∂ 3) val p (v i)) =
      (Matrix.of fun a c : Fin 3 =>
        bE (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm c) a).det := by
    rw [spaceDet, Basis.det_apply]
    congr 1
    ext a c
    rw [Basis.toMatrix_apply, Matrix.of_apply, hbE1, hA, hb]
    rfl
  rw [hdet, ← Manifold.orientation_eq_euclidean_iff bE p.val] at h
  exact (_root_.Orientation.map (Fin (finrank ℝ Space)) A).injective
    ((hbE2.symm.trans h).trans hAo'.symm)

/-- The velocity of a curve, seen in space. -/
theorem mvfderiv_val_velocity {c : ℝ → HoledShell} {s₀ : ℝ} {p : HoledShell} (hc0 : c s₀ = p)
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c s₀) {w : Space}
    (hw : HasDerivAt (fun s => (c s).val) w s₀) :
    mvfderiv (𝓡∂ 3) val p (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c s₀ (1 : ℝ)) = w := by
  have h1 := mvfderiv_comp_mfderiv ((contMDiff_val (c s₀)).mdifferentiableAt (by simp)) hc
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space) (val ∘ c) s₀ = fderiv ℝ (val ∘ c) s₀ := mfderiv_eq_fderiv
  have h3 := congrArg (fun L => L (1 : ℝ)) h1
  simp only [mvfderiv] at h3
  rw [hc0] at h3
  refine h3.symm.trans ?_
  rw [h2]
  exact congrArg (fun L : ℝ →L[ℝ] _ => L 1) hw.hasFDerivAt.fderiv |>.trans (by simp)

end HoledShell

end Sutured
