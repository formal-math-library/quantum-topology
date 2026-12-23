import Canon.Topology.BranchedCover.BranchingIndex
import Canon.Lemmas.BranchedCover.GreatCircleDouble
import Canon.Lemmas.BranchedCover.SphereSquareCover
import Canon.Lemmas.BranchedCover.ThreeFold.CubicModel
import Canon.Lemmas.FurtherTheory.BranchedCover.LinkIndex
import Canon.Lemmas.Links3.Analysis.MulAbs
import Canon.Lemmas.FurtherNotions.BranchedCover.Tripod
import Canon.Lemmas.Topology.BranchedCover.BranchingIndex
import Canon.Lemmas.Topology.BranchedCover.BranchingSheets
import Canon.Lemmas.Topology.BranchedCover.IndexOfBranching
import Canon.Lemmas.Topology.BranchedCover.BranchingIndexSmooth
import Canon.Lemmas.Topology.BranchedCover.LocalForm
import Canon.Lemmas.Topology.BranchedCover.SheetCount
import Canon.Lemmas.Topology.ConnectedDiff
import Canon.Lemmas.Topology.BranchedCover.SimplicialIndex
import Canon.Lemmas.Covering.ProdMap
import Canon.Lemmas.RiemannSurface.SphereCharts
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Tests for branching indices

* The model `(z, t) ↦ (z ^ m, t)` has branching index `m` along the axis and none off it; the
  identity has index `1` and no other; the squaring model has index `2`, not `1` or `3`.
* In a double branched covering every point over the branch set has index `2`; so it is for the
  covering `(z, w) ↦ (z, w² / |w|)` of the 3-sphere over the great circle, whose points off the
  circle have none.
* The index is positive and unique, it is the number of sheets near the point, and the second
  neighbourhood is the image of the first.  The local form alone makes the map a branched covering
  near the point.  In a Hausdorff space the index is the number of sheets of the component of the
  point over small connected neighbourhoods of its image, which is the index of branching defined
  over an open star; and it is the only number with that property.
* The smooth index of the model is `m`, and a smooth index is an index; the angle doubling map
  `(r e^{iθ}, t) ↦ (r e^{2iθ}, t)` has index `2` and no smooth index, and a model stretched by a
  map of class `C¹` has no smooth index either.
* The index belongs to a point and not to its image: over each branch point of the three-sheeted
  covering `(z, θ) ↦ (z³ - 3 z, θ)` of the 3-sphere one point has index `2` and another has index
  `1`, and smooth indices differ likewise within a fibre.
* The smooth squaring map of the 3-sphere has smooth index `2` along its branch circle.
* For surfaces the directions along the branch set form the zero space: `z ↦ z ^ m` has index
  and smooth index `m` at the origin of the plane and of the closed disc; the squaring map of the
  Riemann sphere has index `2` at `0` and `∞` and none elsewhere; the three-sheeted covering
  `z ↦ z³ - 3 z` of the plane over `±2` has smooth indices `2` and `1` over each branch point,
  and so has its product with a line, a smooth covering of `ℝ³` of type `{1, 2}`.
* Where some chart has the branch set as its axis, the branching index is the index of branching,
  the number of sheets.  In a branched covering of the 3-sphere over a link every point over the
  link has one.
* Where the branch set is not flat there is only an index of branching.  It is `4` at the vertex of
  the three branch half-lines of space modulo the half-turns about its axes, `1` at an isolated
  point of the branch set of the identity of space, and `4` where the two branch planes of
  `(z, w) ↦ (z², w²)` cross; there the map has no branching index.
* Both indices depend on the map and the point alone: every branch set that can be given yields the
  same number, and where the map is a covering the branching index is `1`.
* For a simplicial map that is injective on the faces the index of branching is the number of sheets
  over the open star of the image face.
* Squaring while collapsing the axis, a constant map, and two planes with a point in common, each
  mapped identically, have no index: they are not branched coverings near the point.
-/

namespace BranchingIndexSanity

open Set Topology Manifold3
open scoped Manifold ContDiff

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {M X : Type*} [TopologicalSpace M]
  [TopologicalSpace X] {p : M → X} {B : Set X} {x : M} {m n : ℕ}

/-- The axis of `ℂ × ℝ`. -/
abbrev axis : Set (ℂ × ℝ) := {q | q.1 = 0}

/-- The model `(z, t) ↦ (z ^ m, t)` has branching index `m` at every point of the axis. -/
theorem hasBranchingIndex_model (hm : 0 < m) (t : ℝ) :
    HasBranchingIndex ℝ (fun q : ℂ × ℝ => (q.1 ^ m, q.2)) axis ((0 : ℂ), t) m :=
  HasBranchingIndex.of_charts (e := OpenPartialHomeomorph.refl _)
    (e' := OpenPartialHomeomorph.refl _) hm (by simp) rfl (fun _ _ => mem_univ _)
    (fun _ _ => rfl) fun _ _ => Iff.rfl

/-- The squaring model has index `2` at the origin, and neither `1` nor `3`. -/
theorem squaring_index (n : ℕ) :
    HasBranchingIndex ℝ (fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) axis ((0 : ℂ), (0 : ℝ)) n ↔ n = 2 :=
  ⟨fun h => h.unique (hasBranchingIndex_model two_pos 0),
    fun h => h ▸ hasBranchingIndex_model two_pos 0⟩

/-- The identity has branching index `1` at a point of the axis and no other. -/
theorem id_index (t : ℝ) (n : ℕ) :
    HasBranchingIndex ℝ (id : ℂ × ℝ → ℂ × ℝ) axis ((0 : ℂ), t) n ↔ n = 1 := by
  have h1 : HasBranchingIndex ℝ (id : ℂ × ℝ → ℂ × ℝ) axis ((0 : ℂ), t) 1 :=
    HasBranchingIndex.of_charts (e := OpenPartialHomeomorph.refl _)
      (e' := OpenPartialHomeomorph.refl _) one_pos (by simp) rfl (fun _ _ => mem_univ _)
      (fun y _ => by simp) fun _ _ => Iff.rfl
  exact ⟨fun h => h.unique h1, fun h => h ▸ h1⟩

/-- Off the axis there is no branching index: the point must lie over the branch set. -/
theorem no_index_off_axis (n : ℕ) :
    ¬ HasBranchingIndex ℝ (fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) axis ((1 : ℂ), (0 : ℝ)) n := fun h => by
  have := h.mem
  simp at this

/-- The identity has no index at a point off the axis, though it is a homeomorphism there. -/
theorem id_no_index_off_axis (n : ℕ) :
    ¬ HasBranchingIndex ℝ (id : ℂ × ℝ → ℂ × ℝ) axis ((1 : ℂ), (0 : ℝ)) n := fun h => by
  have := h.mem
  simp at this

/-- Squaring while collapsing the axis has no index: a map with an index is open near the point. -/
theorem collapse_no_index (n : ℕ) :
    ¬ HasBranchingIndex ℝ (fun q : ℂ × ℝ => (q.1 ^ 2, (0 : ℝ))) axis ((0 : ℂ), (0 : ℝ)) n :=
  fun h => by
  obtain ⟨U, V, -, hV, hx, hy, hUV⟩ := h.image_source
  have hc : Continuous fun s : ℝ => (((0 : ℂ) ^ 2), s) := by fun_prop
  have hW : {(0 : ℝ)} ∈ nhds (0 : ℝ) := by
    filter_upwards [(hV.preimage hc).mem_nhds (show ((0 : ℂ) ^ 2, (0 : ℝ)) ∈ V from hy)] with s hs
    obtain ⟨q, -, hq⟩ := hUV.symm.subset hs
    exact (congrArg Prod.snd hq).symm
  exact not_isOpen_singleton (0 : ℝ) (isOpen_iff_mem_nhds.2 fun s hs => by
    rwa [mem_singleton_iff.1 hs])

/-- An index is positive. -/
theorem index_pos (h : HasBranchingIndex F p B x m) : 0 < m :=
  h.pos

/-- The index is determined by the map and the point. -/
theorem index_unique (h : HasBranchingIndex F p B x m) (h' : HasBranchingIndex F p B x n) : m = n :=
  h.unique h'

/-- The index is the number of sheets near the point. -/
theorem index_eq_sheets (h : HasBranchingIndex F p B x m) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ p x ∈ V ∧ MapsTo p U V ∧
      ∀ v ∈ V, v ∉ B → (U ∩ p ⁻¹' {v}).ncard = m :=
  h.exists_ncard_preimage

/-- The two neighbourhoods correspond: the second is the image of the first. -/
theorem index_image (h : HasBranchingIndex F p B x m) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ p x ∈ V ∧ p '' U = V :=
  h.image_source

/-- **The charts are enough**: a map that is `(z, t) ↦ (z ^ m, t)` in charts in which `B` is the axis
is a branched covering over `B` near the point. -/
theorem index_iff_charts : HasBranchingIndex F p B x m ↔ 0 < m ∧
    ∃ (e : OpenPartialHomeomorph M (ℂ × F)) (e' : OpenPartialHomeomorph X (ℂ × F)),
      x ∈ e.source ∧ e.target = branchingCylinder ∧ e'.target = branchingCylinder ∧
        MapsTo p e.source e'.source ∧ e x = (0, 0) ∧
        (∀ y ∈ e.source, e' (p y) = ((e y).1 ^ m, (e y).2)) ∧
        ∀ y ∈ e'.source, y ∈ B ↔ (e' y).1 = 0 :=
  HasBranchingIndex.iff_charts

/-- The source's count: over arbitrarily small connected neighbourhoods `V` of `p x`, such as an
open star, the index is the number of sheets of the component of `x` in `p ⁻¹' V`. -/
theorem index_eq_component_sheets (h : HasIndexOfBranching p B x m) {W : Set X}
    (hW : W ∈ nhds (p x)) : ∃ V ⊆ W, IsOpen V ∧ p x ∈ V ∧ IsConnected V ∧
      ∀ v ∈ V, v ∉ B → (connectedComponentIn (p ⁻¹' V) x ∩ p ⁻¹' {v}).ncard = m :=
  h.exists_isConnected hW

/-- The cubic covering has two sheets on the component of one point of a branch fibre over small
neighbourhoods, and one sheet on that of the other. -/
theorem cubicCover_component_sheets (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hy : y ∈ BranchedCover.cubicBranch) :
    ∃ x₁ x₂, BranchedCover.cubicCover ⁻¹' {y} = {x₁, x₂} ∧
      (∃ V, y ∈ V ∧ IsOpen V ∧ ∀ v ∈ V, v ∉ BranchedCover.cubicBranch →
        (connectedComponentIn (BranchedCover.cubicCover ⁻¹' V) x₁ ∩
          BranchedCover.cubicCover ⁻¹' {v}).ncard = 2) ∧
      ∃ V, y ∈ V ∧ IsOpen V ∧ ∀ v ∈ V, v ∉ BranchedCover.cubicBranch →
        (connectedComponentIn (BranchedCover.cubicCover ⁻¹' V) x₂ ∩
          BranchedCover.cubicCover ⁻¹' {v}).ncard = 1 := by
  obtain ⟨x₁, x₂, -, hfib, h₁, h₂⟩ :=
    BranchedCover.isThreeFoldModel_cubicCover.exists_pair y hy
  have e₁ : BranchedCover.cubicCover x₁ = y := hfib.symm.subset (Set.mem_insert _ _)
  have e₂ : BranchedCover.cubicCover x₂ = y :=
    hfib.symm.subset (Set.mem_insert_of_mem _ rfl)
  refine ⟨x₁, x₂, hfib, ?_, ?_⟩
  · obtain ⟨V, -, hV, hx, -, hc⟩ := h₁.hasIndexOfBranching.exists_isConnected Filter.univ_mem
    exact ⟨V, e₁ ▸ hx, hV, hc⟩
  · obtain ⟨V, -, hV, hx, -, hc⟩ := h₂.hasIndexOfBranching.exists_isConnected Filter.univ_mem
    exact ⟨V, e₂ ▸ hx, hV, hc⟩

/-- In a double branched covering every point over the branch set has branching index `2`. -/
theorem doubleCover_index (hp : IsDoubleBranchedCover p B) (hx : p x ∈ B) :
    HasBranchingIndex ℝ p B x 2 := by
  obtain ⟨e, e', hb, hs, -, hf, hB⟩ :=
    (BranchedCover.exists_charts_sq_iff_polarDouble p B (p x)).2 (hp.2 _ hx)
  have hxe : x ∈ e.source := by rw [hs]; exact hb
  refine HasBranchingIndex.of_charts two_pos hxe ?_ (fun y hy => ?_) hf hB
  · have := (hB _ hb).1 hx
    rw [hf x hxe] at this
    simpa using this
  · rw [hs] at hy
    exact hy

/-- The covering `(z, w) ↦ (z, w² / |w|)` of the 3-sphere has index `2` on the great circle
`w = 0` and no index elsewhere. -/
theorem polarCover_index (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n : ℕ) :
    HasBranchingIndex ℝ Sphere3.polarCover Sphere3.greatCircle x n ↔
      x ∈ Sphere3.greatCircle ∧ n = 2 := by
  constructor
  · intro h
    refine ⟨(Sphere3.polarCover_mem_greatCircle_iff x).1 h.mem, h.unique ?_⟩
    exact doubleCover_index BranchedCover.isDoubleBranchedCover_polarCover h.mem
  · rintro ⟨hx, rfl⟩
    exact doubleCover_index BranchedCover.isDoubleBranchedCover_polarCover
      ((Sphere3.polarCover_mem_greatCircle_iff x).2 hx)

/-- The cylinder `D × (-1, 1)`, as a partial diffeomorphism to itself by the identity. -/
abbrev cylinderId : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) (ℂ × ℝ) ∞ :=
  branchingCylinderDiffeomorph ℝ

/-- The model has smooth branching index `m` at the origin, and only that. -/
theorem hasSmoothBranchingIndex_model (hm : 0 < m) (n : ℕ) :
    HasSmoothBranchingIndex ℝ 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (fun q : ℂ × ℝ => (q.1 ^ m, q.2)) axis
      ((0 : ℂ), (0 : ℝ)) n ↔ n = m := by
  refine ⟨fun h => h.hasBranchingIndex.unique (hasBranchingIndex_model hm 0), ?_⟩
  rintro rfl
  refine ⟨hm, cylinderId, cylinderId, zero_mem_branchingCylinder, rfl, rfl, fun q hq => ?_, rfl,
    fun _ _ => rfl, fun _ _ => Iff.rfl⟩
  have hq' : q ∈ branchingCylinder := hq
  obtain ⟨h1, h2⟩ := mem_branchingCylinder.1 hq'
  exact mem_branchingCylinder.2
    ⟨by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h1 hm.ne', h2⟩

/-- Doubling the angle has branching index `2` at the origin but no smooth branching index: in
smooth charts it would be differentiable there, and on the real axis it is `r ↦ |r|`. -/
theorem angleDoubling_index_not_smooth :
    HasBranchingIndex ℝ angleDoubling axis ((0 : ℂ), (0 : ℝ)) 2 ∧
      ∀ n, ¬ HasSmoothBranchingIndex ℝ 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) angleDoubling axis
        ((0 : ℂ), (0 : ℝ)) n := by
  refine ⟨doubleCover_index ⟨fun _ hx => BranchedCover.isEvenlyCovered_polarModel hx, fun b _ =>
    ⟨OpenPartialHomeomorph.refl _, OpenPartialHomeomorph.refl _, by simp, by simp, by simp,
      fun _ _ => rfl, fun _ _ => Iff.rfl⟩⟩ (by simp [angleDoubling]), fun n h => ?_⟩
  obtain ⟨hn, e, e', hx, -, het', hmaps, hx0, hf, -⟩ := h
  have he : DifferentiableAt ℝ e ((0 : ℂ), (0 : ℝ)) :=
    (e.contMDiffOn_toFun.contDiffOn.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt
      (by simp)
  have h0 : ((0 : ℂ), (0 : ℝ)) ∈ e'.target := het' ▸ zero_mem_branchingCylinder
  have he' : DifferentiableAt ℝ e'.symm ((0 : ℂ), (0 : ℝ)) :=
    (e'.contMDiffOn_invFun.contDiffOn.contDiffAt (e'.open_target.mem_nhds h0)).differentiableAt
      (by simp)
  have hsq : DifferentiableAt ℝ (fun q => ((e q).1 ^ n, (e q).2)) ((0 : ℂ), (0 : ℝ)) :=
    (he.fst.pow n).prodMk he.snd
  have hsq0 : ((e ((0 : ℂ), (0 : ℝ))).1 ^ n, (e ((0 : ℂ), (0 : ℝ))).2) = ((0 : ℂ), (0 : ℝ)) := by
    rw [hx0]
    simp [hn.ne']
  have hd : DifferentiableAt ℝ (fun q => e'.symm ((e q).1 ^ n, (e q).2)) ((0 : ℂ), (0 : ℝ)) :=
    DifferentiableAt.comp (g := e'.symm) _ (by rw [hsq0]; exact he') hsq
  have hp : DifferentiableAt ℝ angleDoubling ((0 : ℂ), (0 : ℝ)) := by
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    rw [← hf y hy]
    exact (e'.left_inv (hmaps hy)).symm
  have hg : DifferentiableAt ℝ (fun r : ℝ => (angleDoubling ((r : ℂ), 0)).1.re) 0 := by
    refine (Complex.reCLM.differentiableAt.comp _ ((DifferentiableAt.comp (g := angleDoubling) _
      ?_ (Complex.ofRealCLM.differentiableAt.prodMk (differentiableAt_const _))).fst))
    simpa using hp
  refine not_differentiableAt_abs_zero (hg.congr_of_eventuallyEq (.of_forall fun r => ?_))
  show |r| = (BranchedCover.polarDouble (r : ℂ)).re
  rw [BranchedCover.polarDouble_eq_div, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow,
    ← Complex.ofReal_div, Complex.ofReal_re, ← sq_abs, pow_two, mul_self_div_self]

/-- Charts of class `C¹` are not enough: stretching the axis by `t ↦ t + t |t|`, which is of class
`C¹` with inverse and not of class `C²`, leaves the squaring model without a smooth index. -/
theorem stretched_no_smooth_index (n : ℕ) :
    ¬ HasSmoothBranchingIndex ℝ 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ)
      (fun q : ℂ × ℝ => (q.1 ^ 2, q.2 + q.2 * |q.2|)) axis ((0 : ℂ), (0 : ℝ)) n := by
  rintro ⟨hn, e, e', hx, -, het', hmaps, hx0, hf, -⟩
  have he : ContDiffAt ℝ 2 e ((0 : ℂ), (0 : ℝ)) :=
    (e.contMDiffOn_toFun.contDiffOn.contDiffAt (e.open_source.mem_nhds hx)).of_le
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have h0 : ((0 : ℂ), (0 : ℝ)) ∈ e'.target := het' ▸ zero_mem_branchingCylinder
  have he' : ContDiffAt ℝ 2 e'.symm ((0 : ℂ), (0 : ℝ)) :=
    (e'.contMDiffOn_invFun.contDiffOn.contDiffAt (e'.open_target.mem_nhds h0)).of_le
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hsq0 : ((e ((0 : ℂ), (0 : ℝ))).1 ^ n, (e ((0 : ℂ), (0 : ℝ))).2) = ((0 : ℂ), (0 : ℝ)) := by
    rw [hx0]
    simp [hn.ne']
  have hd : ContDiffAt ℝ 2 (fun q => e'.symm ((e q).1 ^ n, (e q).2)) ((0 : ℂ), (0 : ℝ)) :=
    ContDiffAt.comp (g := e'.symm) _ (by rw [hsq0]; exact he') ((he.fst.pow n).prodMk he.snd)
  have hp : ContDiffAt ℝ 2 (fun q : ℂ × ℝ => (q.1 ^ 2, q.2 + q.2 * |q.2|)) ((0 : ℂ), (0 : ℝ)) := by
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    rw [← hf y hy]
    exact (e'.left_inv (hmaps hy)).symm
  have hg : ContDiffAt ℝ 2 (fun t : ℝ => t * |t|) 0 := by
    have h1 : ContDiffAt ℝ 2 (fun t : ℝ => t + t * |t|) 0 :=
      (ContDiffAt.comp (g := fun q : ℂ × ℝ => (q.1 ^ 2, q.2 + q.2 * |q.2|)) (0 : ℝ) hp
        (contDiffAt_const.prodMk contDiffAt_id)).snd
    simpa using h1.sub contDiffAt_id
  have hd1 : DifferentiableAt ℝ (fun t : ℝ => fderiv ℝ (fun t : ℝ => t * |t|) t 1) 0 :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const 1)
  refine not_differentiableAt_abs_zero ((hd1.const_mul (1 / 2)).congr_of_eventuallyEq
    (.of_forall fun t => ?_))
  show |t| = 1 / 2 * fderiv ℝ (fun t : ℝ => t * |t|) t 1
  rw [fderiv_apply_one_eq_deriv, Published3.deriv_mul_abs]
  ring

/-- Forgetting smoothness gives the branching index. -/
theorem smooth_index_forget {E E' H H' M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace X] [ChartedSpace H' X]
    [IsManifold J ∞ X] {p : M → X} {B : Set X} {x : M}
    {m : ℕ} (h : HasSmoothBranchingIndex F I J p B x m) : HasBranchingIndex F p B x m :=
  h.hasBranchingIndex

/-- Over each point of the two branch circles of the covering `(z, θ) ↦ (z³ - 3 z, θ)` of the
3-sphere lie exactly two points, of indices `2` and `1`. -/
theorem cubicCover_fibre (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hy : y ∈ BranchedCover.cubicBranch) :
    ∃ x₁ x₂, x₁ ≠ x₂ ∧ BranchedCover.cubicCover ⁻¹' {y} = {x₁, x₂} ∧
      HasBranchingIndex ℝ BranchedCover.cubicCover BranchedCover.cubicBranch x₁ 2 ∧
      HasBranchingIndex ℝ BranchedCover.cubicCover BranchedCover.cubicBranch x₂ 1 :=
  BranchedCover.isThreeFoldModel_cubicCover.exists_pair y hy

/-- Off the axis there is no smooth index either: the point lies in the centre of its chart. -/
theorem no_smooth_index_off_axis (n : ℕ) :
    ¬ HasSmoothBranchingIndex ℝ 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) axis
      ((1 : ℂ), (0 : ℝ)) n := fun h => no_index_off_axis n h.hasBranchingIndex

/-- The identity has no smooth index at a point off the axis. -/
theorem id_no_smooth_index_off_axis (n : ℕ) :
    ¬ HasSmoothBranchingIndex ℝ 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (id : ℂ × ℝ → ℂ × ℝ) axis
      ((1 : ℂ), (0 : ℝ)) n := fun h => id_no_index_off_axis n h.hasBranchingIndex

/-- Squaring while collapsing the axis has no smooth index. -/
theorem collapse_no_smooth_index (n : ℕ) :
    ¬ HasSmoothBranchingIndex ℝ 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (fun q : ℂ × ℝ => (q.1 ^ 2, (0 : ℝ))) axis
      ((0 : ℂ), (0 : ℝ)) n := fun h => collapse_no_index n h.hasBranchingIndex

/-- The smooth squaring map of the 3-sphere has smooth index `2`, and only that, along the great
circle. -/
theorem sphereSq_smooth_index {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ Sphere3.greatCircle) (n : ℕ) :
    HasSmoothBranchingIndex ℝ (𝓡 3) (𝓡 3) BranchedCover.sphereSq Sphere3.greatCircle x n ↔
      n = 2 :=
  have h := SphereSquareCover.hasSmoothBranchingIndex_sphereSq hx
  ⟨fun h' => h'.hasBranchingIndex.unique h.hasBranchingIndex, fun h' => h'.symm ▸ h⟩

/-- The cylinder about `(0, c)`, as a partial diffeomorphism onto the cylinder by translation. -/
def cylinderShift (c : ℝ) :
    PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) (ℂ × ℝ) ∞ where
  toFun q := (q.1, q.2 - c)
  invFun q := (q.1, q.2 + c)
  source := {q | (q.1, q.2 - c) ∈ branchingCylinder}
  target := branchingCylinder
  map_source' _ hq := hq
  map_target' q hq := by simpa using hq
  left_inv' q _ := by simp
  right_inv' q _ := by simp
  open_source := isOpen_branchingCylinder.preimage
    (continuous_fst.prodMk (continuous_snd.sub continuous_const))
  open_target := isOpen_branchingCylinder
  contMDiffOn_toFun :=
    (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contMDiff.contMDiffOn
  contMDiffOn_invFun :=
    (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contMDiff.contMDiffOn

/-- Smooth indices belong to the points: the map that is `(z, t) ↦ (z², t)` for `t < 2` and
`(z, t) ↦ (z, t - 4)` beyond sends two points to the origin, one of index `2`, one of index `1`. -/
theorem smooth_indices_in_one_fibre :
    let p : ℂ × ℝ → ℂ × ℝ := fun q => if q.2 < 2 then (q.1 ^ 2, q.2) else (q.1, q.2 - 4)
    p ((0 : ℂ), (4 : ℝ)) = p ((0 : ℂ), (0 : ℝ)) ∧
      HasSmoothBranchingIndex ℝ 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) p axis ((0 : ℂ), (0 : ℝ)) 2 ∧
      HasSmoothBranchingIndex ℝ 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) p axis ((0 : ℂ), (4 : ℝ)) 1 := by
  intro p
  have h2 : ∀ q ∈ branchingCylinder, p q = (q.1 ^ 2, q.2) := fun q hq => by
    have := (mem_branchingCylinder.1 hq).2
    exact if_pos (by linarith [(abs_lt.1 this).2])
  have h1 : ∀ q : ℂ × ℝ, (q.1, q.2 - 4) ∈ branchingCylinder → p q = (q.1, q.2 - 4) :=
    fun q hq => if_neg (by linarith [(abs_lt.1 (mem_branchingCylinder.1 hq).2).1])
  refine ⟨by simp [p]; norm_num, ⟨two_pos, cylinderId, cylinderId, zero_mem_branchingCylinder,
    rfl, rfl, fun q hq => ?_, rfl, fun q hq => h2 q hq, fun _ _ => Iff.rfl⟩,
    ⟨one_pos, cylinderShift 4, cylinderId, ?_, rfl, rfl, fun q hq => ?_, ?_, fun q hq => ?_,
      fun _ _ => Iff.rfl⟩⟩
  · show p q ∈ branchingCylinder
    rw [h2 q hq]
    obtain ⟨ha, hb⟩ := mem_branchingCylinder.1 hq
    exact mem_branchingCylinder.2
      ⟨by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ha two_ne_zero, hb⟩
  · show (((0 : ℂ), (4 : ℝ) - 4) : ℂ × ℝ) ∈ branchingCylinder
    rw [sub_self]
    exact zero_mem_branchingCylinder
  · show p q ∈ branchingCylinder
    rw [h1 q hq]
    exact hq
  · show (((0 : ℂ), (4 : ℝ) - 4) : ℂ × ℝ) = (0, 0)
    rw [sub_self]
  · show p q = ((q.1) ^ 1, q.2 - 4)
    rw [h1 q hq, pow_one]

/-! ### Surfaces: the directions along the branch set form the zero space -/

/-- The zero space, of directions along a branch set which consists of points. -/
abbrev NoDirection : Type := Fin 0 → ℝ

/-- The map `z ↦ z ^ m` of the plane has smooth branching index `m` at the origin, and only
that. -/
theorem surface_power_smooth_index (hm : 0 < m) (n : ℕ) :
    HasSmoothBranchingIndex NoDirection 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z ^ m) {0} 0 n ↔ n = m := by
  have h : HasSmoothBranchingIndex NoDirection 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z ^ m) {0} 0 m :=
    hasSmoothBranchingIndex_of_sub_eq_pow (φ := id) hm (continuous_pow m).continuousAt
      (.of_forall fun u => by simp [hm.ne']) (.of_forall fun _ => contDiffAt_id) (hasDerivAt_id 0)
      one_ne_zero rfl (.of_forall fun z => by simp [hm.ne'])
  exact ⟨fun h' => h'.hasBranchingIndex.unique h.hasBranchingIndex, fun h' => h'.symm ▸ h⟩

/-- The map `z ↦ z ^ m` of the plane has branching index `m` at the origin, and only that. -/
theorem surface_power_index (hm : 0 < m) (n : ℕ) :
    HasBranchingIndex NoDirection (fun z : ℂ => z ^ m) {0} 0 n ↔ n = m := by
  have h := ((surface_power_smooth_index hm m).2 rfl).hasBranchingIndex
  exact ⟨fun h' => h'.unique h, fun h' => h'.symm ▸ h⟩

/-- The plane with the zero space of directions. -/
def planeChart : ℂ ≃ₜ ℂ × NoDirection :=
  (ContinuousLinearEquiv.prodUnique ℝ ℂ NoDirection).symm.toHomeomorph

/-- The value of `planeChart`. -/
theorem planeChart_fst (z : ℂ) : (planeChart z).1 = z := rfl

/-- A constant map of the plane has no index: near a point with an index a map is onto. -/
theorem surface_constant_no_index (n : ℕ) :
    ¬ HasBranchingIndex NoDirection (fun _ : ℂ => (0 : ℂ)) {0} 0 n := fun h => by
  obtain ⟨U, V, -, hV, hx, hy, hUV⟩ := h.image_source
  have hV0 : V = {0} := by
    rw [← hUV, Set.Nonempty.image_const ⟨0, hx⟩]
  exact not_isOpen_singleton (0 : ℂ) (hV0 ▸ hV)

/-- The closed unit disc `D²`. -/
abbrev Disc : Type := Metric.closedBall (0 : ℂ) 1

/-- The squaring map of the closed disc. -/
def discSq (z : Disc) : Disc :=
  ⟨(z : ℂ) ^ 2, mem_closedBall_zero_iff.2 (by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 z.2))⟩

/-- The double covering `z ↦ z²` of the disc branched at the centre has index `2` there. -/
theorem disc_index (n : ℕ) :
    HasBranchingIndex NoDirection discSq {⟨0, by simp⟩} (⟨0, by simp⟩ : Disc) n ↔ n = 2 := by
  have h : HasBranchingIndex NoDirection discSq {⟨0, by simp⟩} (⟨0, by simp⟩ : Disc) 2 := by
    classical
    let e : OpenPartialHomeomorph Disc (ℂ × NoDirection) :=
      { toFun := fun z => planeChart z
        invFun := fun q => if h : q.1 ∈ Metric.closedBall (0 : ℂ) 1 then ⟨q.1, h⟩ else ⟨0, by simp⟩
        source := {z | (z : ℂ) ∈ Metric.ball 0 1}
        target := {q | q.1 ∈ Metric.ball 0 1}
        map_source' := fun _ hz => hz
        map_target' := fun q hq => by
          show _ ∈ Metric.ball (0 : ℂ) 1
          rw [dif_pos (Metric.ball_subset_closedBall hq)]
          exact hq
        left_inv' := fun z _ => by simp [planeChart_fst, z.2]
        right_inv' := fun q hq => by
          rw [dif_pos (Metric.ball_subset_closedBall hq)]
          exact Prod.ext rfl (Subsingleton.elim _ _)
        open_source := Metric.isOpen_ball.preimage continuous_subtype_val
        open_target := Metric.isOpen_ball.preimage continuous_fst
        continuousOn_toFun := (planeChart.continuous.comp continuous_subtype_val).continuousOn
        continuousOn_invFun := by
          rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
          exact continuous_fst.continuousOn.congr fun q hq => by
            show ((if h : q.1 ∈ Metric.closedBall (0 : ℂ) 1 then _ else _ : Disc) : ℂ) = q.1
            rw [dif_pos (Metric.ball_subset_closedBall hq)] }
    refine HasBranchingIndex.of_charts (e := e) (e' := e) two_pos (by simp [e]) rfl
      (fun z hz => ?_) (fun z _ => Prod.ext rfl (Subsingleton.elim _ _)) fun z _ => ?_
    · have hz' : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.1 hz
      exact mem_ball_zero_iff.2
        ((norm_pow _ 2).trans_lt (pow_lt_one₀ (norm_nonneg _) hz' two_ne_zero))
    · rw [mem_singleton_iff, Subtype.ext_iff]
      rfl
  exact ⟨fun h' => h'.unique h, fun h' => h'.symm ▸ h⟩

open Canon.Models.RiemannSphereOnePoint in
/-- The squaring map of the Riemann sphere, a double covering of the 2-sphere with two branch
points, has branching index `2` at `0` and at `∞`, and none elsewhere. -/
theorem sphereSquaring_index (x : OnePoint ℂ) (n : ℕ) :
    HasBranchingIndex NoDirection (fun x : OnePoint ℂ => x.map (· ^ 2))
      {((0 : ℂ) : OnePoint ℂ), OnePoint.infty} x n ↔
      (x = ((0 : ℂ) : OnePoint ℂ) ∨ x = OnePoint.infty) ∧ n = 2 := by
  set B : Set (OnePoint ℂ) := {((0 : ℂ) : OnePoint ℂ), OnePoint.infty} with hBdef
  have h0 : HasBranchingIndex NoDirection (fun x : OnePoint ℂ => x.map (· ^ 2)) B
      ((0 : ℂ) : OnePoint ℂ) 2 := by
    refine HasBranchingIndex.of_charts (e := chartZero.trans planeChart.toOpenPartialHomeomorph)
      (e' := chartZero.trans planeChart.toOpenPartialHomeomorph) two_pos ?_ ?_ ?_ ?_ ?_
    · simp [chartZero_source]
    · simp [planeChart_fst]
    · intro y hy
      obtain ⟨z, rfl⟩ : y ∈ range ((↑) : ℂ → OnePoint ℂ) := by simpa [chartZero_source] using hy
      simp [chartZero_source]
    · intro y hy
      obtain ⟨z, rfl⟩ : y ∈ range ((↑) : ℂ → OnePoint ℂ) := by simpa [chartZero_source] using hy
      exact Prod.ext (by simp [planeChart_fst]) (Subsingleton.elim _ _)
    · intro y hy
      obtain ⟨z, rfl⟩ : y ∈ range ((↑) : ℂ → OnePoint ℂ) := by simpa [chartZero_source] using hy
      simp [hBdef, planeChart_fst]
  have hinv : ∀ y : OnePoint ℂ, sphereInv (y.map (· ^ 2)) = (sphereInv y).map (· ^ 2) := fun y => by
    induction y using OnePoint.rec with
    | infty => simp
    | coe z => by_cases hz : z = 0 <;> simp [sphereInv_coe, hz]
  have hi : HasBranchingIndex NoDirection (fun x : OnePoint ℂ => x.map (· ^ 2)) B
      OnePoint.infty 2 := by
    refine HasBranchingIndex.of_charts (e := chartInfty.trans planeChart.toOpenPartialHomeomorph)
      (e' := chartInfty.trans planeChart.toOpenPartialHomeomorph) two_pos ?_ ?_ ?_ ?_ ?_
    · simp [chartInfty_source]
    · simp [planeChart_fst, chartInfty_apply]
    · intro y hy
      obtain ⟨z, hz⟩ : sphereInv y ∈ range ((↑) : ℂ → OnePoint ℂ) := by
        simpa [chartInfty_source] using hy
      simp [chartInfty_source, hinv, ← hz]
    · intro y hy
      obtain ⟨z, hz⟩ : sphereInv y ∈ range ((↑) : ℂ → OnePoint ℂ) := by
        simpa [chartInfty_source] using hy
      exact Prod.ext (by simp [planeChart_fst, chartInfty_apply, hinv, ← hz])
        (Subsingleton.elim _ _)
    · intro y hy
      obtain ⟨z, hz⟩ : sphereInv y ∈ range ((↑) : ℂ → OnePoint ℂ) := by
        simpa [chartInfty_source] using hy
      rw [show y = sphereInv (z : OnePoint ℂ) from hz ▸ (sphereInv_sphereInv y).symm]
      by_cases hz0 : z = 0 <;>
        simp [hBdef, planeChart_fst, chartInfty_apply, sphereInv_coe, hz0]
  constructor
  · intro h
    have hx : x = ((0 : ℂ) : OnePoint ℂ) ∨ x = OnePoint.infty := by
      have hm := h.mem
      induction x using OnePoint.rec with
      | infty => exact .inr rfl
      | coe z => simpa [hBdef] using hm
    exact ⟨hx, by rcases hx with rfl | rfl <;> exact h.unique (by assumption)⟩
  · rintro ⟨rfl | rfl, rfl⟩
    exacts [h0, hi]

/-- The cubic `z ↦ z³ - 3 z`. -/
def cubic (z : ℂ) : ℂ := z ^ 3 - 3 * z

/-- The branch points `±2` of the cubic. -/
abbrev cubicPoints : Set ℂ := {2, -2}

/-- Off `±2` the cubic is a covering of the plane. -/
theorem cubic_isCoveringMapOn : IsCoveringMapOn cubic cubicPointsᶜ := by
  open Polynomial in
  have h := Polynomial.isCoveringMapOn_eval (X ^ 3 - C 3 * X : ℂ[X])
  have he : (Polynomial.X ^ 3 - Polynomial.C 3 * Polynomial.X : Polynomial ℂ).eval = cubic := by
    funext z
    simp [cubic]
  rw [he] at h
  refine h.mono ?_
  rintro y hy ⟨z, hz, rfl⟩
  have hz2 : z ^ 2 = 1 := by
    have : (2 + 1 : ℂ) * z ^ 2 - 3 = 0 := by simpa using hz
    linear_combination this / 3
  rcases sq_eq_one_iff.1 hz2 with rfl | rfl <;> exact hy (by norm_num [cubic, cubicPoints])

/-- The fibre of the cubic over `-2 ε`, for `ε = ±1`, is the double point `ε` and the simple point
`-2 ε`. -/
theorem cubic_fibre {ε : ℂ} (hε : ε ^ 2 = 1) :
    cubic ⁻¹' {-2 * ε} = {ε, -2 * ε} := by
  ext z
  have key : cubic z - -2 * ε = (z - ε) ^ 2 * (z + 2 * ε) := by
    unfold cubic
    linear_combination (3 * z - 2 * ε) * hε
  simp only [mem_preimage, mem_singleton_iff, mem_insert_iff]
  rw [← sub_eq_zero, key, mul_eq_zero, pow_eq_zero_iff two_ne_zero, sub_eq_zero,
    add_eq_zero_iff_eq_neg, neg_mul]

/-- The branch points are isolated from each other. -/
theorem eventually_cubicPoints {ε : ℂ} (hε : ε ^ 2 = 1) :
    ∀ᶠ u in nhds (-2 * ε), u ∈ cubicPoints ↔ u = -2 * ε := by
  have hne : (2 * ε : ℂ) ≠ -2 * ε := fun h => by
    have h4 : (4 : ℂ) * ε = 0 := by linear_combination h
    have : ε = 0 := by simpa using h4
    simp [this] at hε
  filter_upwards [isOpen_ne.mem_nhds hne.symm] with u hu
  rcases sq_eq_one_iff.1 hε with rfl | rfl <;> simp only [cubicPoints, mem_insert_iff,
    mem_singleton_iff] <;> norm_num at hu ⊢ <;> simp [hu]

/-- At the double point `ε` the cubic times the identity has smooth index `2`, at the simple
point `-2 ε` index `1`. -/
theorem cubic_prod_indices (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] {ε : ℂ}
    (hε : ε ^ 2 = 1) (t : G) :
    HasSmoothBranchingIndex G 𝓘(ℝ, ℂ × G) 𝓘(ℝ, ℂ × G) (fun q : ℂ × G => (cubic q.1, q.2))
        (Prod.fst ⁻¹' cubicPoints) (ε, t) 2 ∧
      HasSmoothBranchingIndex G 𝓘(ℝ, ℂ × G) 𝓘(ℝ, ℂ × G) (fun q : ℂ × G => (cubic q.1, q.2))
        (Prod.fst ⁻¹' cubicPoints) (-2 * ε, t) 1 := by
  have hc : Continuous cubic := by unfold cubic; fun_prop
  have hv : cubic ε = -2 * ε ∧ cubic (-2 * ε) = -2 * ε := by
    constructor <;> unfold cubic
    · linear_combination ε * hε
    · linear_combination (-8 * ε) * hε
  constructor
  · obtain ⟨c, hc2⟩ := IsAlgClosed.exists_pow_nat_eq (3 * ε) two_pos
    have hε0 : ε ≠ 0 := fun h => by simp [h] at hε
    have hc0 : c ≠ 0 := fun h => by simp [h, hε0] at hc2
    set g : ℂ → ℂ := fun z => (z + 2 * ε) / (3 * ε)
    have hg : g ε = 1 := by
      simp only [g]
      field_simp
      ring
    have hgc : ∀ᶠ z in nhds ε, g z ∈ Complex.slitPlane :=
      (by fun_prop : Continuous g).continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds (by rw [hg]; exact Complex.one_mem_slitPlane))
    refine hasSmoothBranchingIndex_prod_of_sub_eq_pow
      (φ := fun z => (z - ε) * (c * Complex.exp (Complex.log (g z) / 2)))
      two_pos hc.continuousAt (hv.1 ▸ eventually_cubicPoints hε) (hgc.mono fun z hz => ?_)
      (d := c) ?_ hc0 (by simp) (hgc.mono fun z hz => ?_) t
    · have hg' : ContDiffAt ℝ ∞ g z :=
        ((contDiff_id.add contDiff_const).div_const (3 * ε)).contDiffAt
      exact (contDiffAt_id.sub contDiffAt_const).mul (contDiffAt_const.mul
        (((Complex.contDiffAt_log hz).restrict_scalars ℝ |>.comp z hg').div_const 2).cexp)
    · have hg' : DifferentiableAt ℂ (fun z => c * Complex.exp (Complex.log (g z) / 2)) ε :=
        ((((by fun_prop : DifferentiableAt ℂ g ε)).clog (by rw [hg]; exact
          Complex.one_mem_slitPlane)).div_const 2).cexp.const_mul c
      simpa [hg] using ((hasDerivAt_id ε).sub_const ε).fun_mul hg'.hasDerivAt
    · have h0 : g z ≠ 0 := Complex.slitPlane_ne_zero hz
      rw [hv.1, mul_pow, mul_pow, ← Complex.exp_nat_mul, Nat.cast_ofNat,
        mul_div_cancel₀ _ two_ne_zero, Complex.exp_log h0, hc2]
      simp only [g, cubic]
      field_simp
      linear_combination (3 * z - 2 * ε) * hε
  · refine hasSmoothBranchingIndex_prod_of_sub_eq_pow (φ := fun z => cubic z - -2 * ε) one_pos
      hc.continuousAt (by rw [hv.2]; exact eventually_cubicPoints hε)
      (.of_forall fun z => (((contDiff_id.pow 3).sub (contDiff_const.mul contDiff_id)).sub
        contDiff_const).contDiffAt) (d := 9) ?_ (by norm_num) (by rw [hv.2, sub_self])
      (.of_forall fun z => by rw [hv.2, pow_one]) t
    have h : HasDerivAt (fun z : ℂ => z ^ 3 - 3 * z - -2 * ε) (3 * (-2 * ε) ^ 2 - 3) (-2 * ε) := by
      simpa using
        ((hasDerivAt_pow 3 (-2 * ε)).fun_sub ((hasDerivAt_id (-2 * ε)).const_mul 3)).sub_const
          (-2 * ε)
    exact h.congr_deriv (by linear_combination (12 : ℂ) * hε)

/-- The product of the cubic with a line is a smooth three-sheeted covering of `ℝ³` of type
`{1, 2}`: over each point of the two branch lines lie exactly two points, of smooth indices `2`
and `1`, and off the lines it is a covering. -/
theorem cubicLine_type_one_two :
    IsCoveringMapOn (fun q : ℂ × ℝ => (cubic q.1, q.2)) (Prod.fst ⁻¹' cubicPoints)ᶜ ∧
      ∀ y : ℂ × ℝ, y.1 ∈ cubicPoints → ∃ x₁ x₂ : ℂ × ℝ, x₁ ≠ x₂ ∧
        (fun q : ℂ × ℝ => (cubic q.1, q.2)) ⁻¹' {y} = {x₁, x₂} ∧
        HasSmoothBranchingIndex ℝ 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (fun q : ℂ × ℝ => (cubic q.1, q.2))
          (Prod.fst ⁻¹' cubicPoints) x₁ 2 ∧
        HasSmoothBranchingIndex ℝ 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (fun q : ℂ × ℝ => (cubic q.1, q.2))
          (Prod.fst ⁻¹' cubicPoints) x₂ 1 := by
  refine ⟨fun y hy => ((cubic_isCoveringMapOn y.1 hy).prodMap
    (IsCoveringMap.id y.2)).to_isEvenlyCovered_preimage, fun y hy => ?_⟩
  obtain ⟨ε, hε, hy1⟩ : ∃ ε : ℂ, ε ^ 2 = 1 ∧ y.1 = -2 * ε := by
    rcases hy with h | h
    · exact ⟨-1, by norm_num, by simpa using h⟩
    · exact ⟨1, by norm_num, by simpa using h⟩
  refine ⟨(ε, y.2), (-2 * ε, y.2), fun h => ?_, ?_, cubic_prod_indices ℝ hε y.2⟩
  · have h3 : (3 : ℂ) * ε = 0 := by linear_combination congrArg Prod.fst h
    have h0 : ε = 0 := by simpa using h3
    simp [h0] at hε
  · ext q
    have := congrArg (fun s : Set ℂ => q.1 ∈ s) (cubic_fibre hε)
    simp only [mem_preimage, mem_singleton_iff, mem_insert_iff, eq_iff_iff] at this
    simp only [mem_preimage, mem_singleton_iff, mem_insert_iff, Prod.ext_iff, hy1, this]
    tauto

/-- The cubic is a three-sheeted covering of the plane with two branch points and branching
indices `1` and `2`, as in the characterisation of unfoldings of surfaces. -/
theorem cubic_surface_indices (y : ℂ) (hy : y ∈ cubicPoints) :
    ∃ x₁ x₂ : ℂ, x₁ ≠ x₂ ∧ cubic ⁻¹' {y} = {x₁, x₂} ∧
      (∀ n, HasSmoothBranchingIndex NoDirection 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) cubic cubicPoints x₁ n ↔ n = 2) ∧
      ∀ n, HasSmoothBranchingIndex NoDirection 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) cubic cubicPoints x₂ n ↔
        n = 1 := by
  obtain ⟨ε, hε, rfl⟩ : ∃ ε : ℂ, ε ^ 2 = 1 ∧ y = -2 * ε := by
    rcases hy with h | h
    · exact ⟨-1, by norm_num, by simpa using h⟩
    · exact ⟨1, by norm_num, by simpa using h⟩
  obtain ⟨h₂, h₁⟩ := cubic_prod_indices NoDirection hε 0
  have key : ∀ {a : ℂ} {k : ℕ}, HasSmoothBranchingIndex NoDirection 𝓘(ℝ, ℂ × NoDirection)
      𝓘(ℝ, ℂ × NoDirection) (fun q : ℂ × NoDirection => (cubic q.1, q.2))
      (Prod.fst ⁻¹' cubicPoints) (a, 0) k → ∀ n,
      HasSmoothBranchingIndex NoDirection 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) cubic cubicPoints a n ↔ n = k := by
    intro a k h n
    have h' := h.of_prod_zero
    exact ⟨fun hn => hn.hasBranchingIndex.unique h'.hasBranchingIndex, fun hn => hn.symm ▸ h'⟩
  refine ⟨ε, -2 * ε, fun h => ?_, cubic_fibre hε, key h₂, key h₁⟩
  have h3 : (3 : ℂ) * ε = 0 := by linear_combination h
  have h0 : ε = 0 := by simpa using h3
  simp [h0] at hε

/-! ### The index of branching, with and without charts -/

/-- The branching index is the index of branching: where there is one, the two numbers are one. -/
theorem index_iff_indexOfBranching [T2Space M] [ProperSpace F] (h : HasBranchingIndex F p B x m)
    (n : ℕ) : HasIndexOfBranching p B x n ↔ HasBranchingIndex F p B x n :=
  ⟨fun hn => h.hasIndexOfBranching.unique hn ▸ h, fun hn => hn.hasIndexOfBranching⟩

/-- **The branching index is the number of sheets.**  Where some chart has the branch set as its
axis, the charts in which the map is `(z, t) ↦ (z ^ m, t)` exist as soon as there are `m` sheets. -/
theorem index_iff_sheets [T2Space M] [FiniteDimensional ℝ F]
    {c : OpenPartialHomeomorph X (ℂ × F)} (hc : p x ∈ c.source)
    (hB : ∀ y ∈ c.source, y ∈ B ↔ (c y).1 = 0) :
    HasBranchingIndex F p B x m ↔ HasIndexOfBranching p B x m :=
  hasBranchingIndex_iff_hasIndexOfBranching hc hB

/-- In every branched covering of the 3-sphere over a smooth link each point over the link has a
branching index, and it is the number of sheets over small neighbourhoods. -/
theorem linkCovering_index {n : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {q : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hq : IsBranchedCoveringOverLink L.carrier q) (hx : q x ∈ L.carrier) :
    ∃ m, ∀ k, (HasBranchingIndex ℝ q L.carrier x k ↔ k = m) ∧
      (HasIndexOfBranching q L.carrier x k ↔ k = m) := by
  obtain ⟨m, hm⟩ := FurtherTheory.exists_hasBranchingIndex_of_link hq hx
  have h : ∀ k, HasBranchingIndex ℝ q L.carrier x k ↔ k = m :=
    fun k => ⟨fun hk => hk.unique hm, fun hk => hk ▸ hm⟩
  exact ⟨m, fun k => ⟨h k, (FurtherTheory.hasIndexOfBranching_iff_of_link hq k).trans (h k)⟩⟩

/-- The index of branching is determined by the map and the point. -/
theorem indexOfBranching_unique (h : HasIndexOfBranching p B x m)
    (h' : HasIndexOfBranching p B x n) : m = n :=
  h.unique h'

/-- The model `(z, t) ↦ (z ^ m, t)` has index of branching `m` at the origin, and only that. -/
theorem indexOfBranching_model (hm : 0 < m) (n : ℕ) :
    HasIndexOfBranching (fun q : ℂ × ℝ => (q.1 ^ m, q.2)) axis ((0 : ℂ), (0 : ℝ)) n ↔ n = m :=
  have h := (hasBranchingIndex_model hm 0).hasIndexOfBranching
  ⟨fun h' => h'.unique h, fun h' => h' ▸ h⟩

/-- Off the branch set there is no index of branching, even for a homeomorphism. -/
theorem indexOfBranching_id_off_axis (n : ℕ) :
    ¬ HasIndexOfBranching (id : ℂ × ℝ → ℂ × ℝ) axis ((1 : ℂ), (0 : ℝ)) n := fun h => by
  simpa using h.2.1

/-- Where every point is a branch point there are no sheets to count. -/
theorem indexOfBranching_univ (n : ℕ) : ¬ HasIndexOfBranching (id : ℂ → ℂ) univ 0 n := fun h => by
  obtain ⟨V, O, _, -, -, hx, -, -, hb, -⟩ := h.2.2 univ Filter.univ_mem
  obtain ⟨_, -, -, -, ⟨v, -, hv⟩, -⟩ := hb.exists_isConnected_diff ⟨_, hx⟩ Filter.univ_mem
  exact hv (mem_univ (v : ℂ))

/-- The map `(z, w) ↦ (z², w²)` of `ℂ²`. -/
def squares (q : ℂ × ℂ) : ℂ × ℂ := (q.1 ^ 2, q.2 ^ 2)

/-- Its branch set: the two coordinate planes, which cross at the origin. -/
abbrev crossing : Set (ℂ × ℂ) := {q | q.1 = 0 ∨ q.2 = 0}

/-- The four sheets over a point off the planes. -/
theorem squares_fibre (a b : ℂ) :
    squares ⁻¹' {(a ^ 2, b ^ 2)} = ({a, -a} : Set ℂ) ×ˢ ({b, -b} : Set ℂ) := by
  ext q
  simp [squares, sq_eq_sq_iff_eq_or_eq_neg]

/-- The map `(z, w) ↦ (z², w²)` is proper. -/
theorem isProperMap_squares : IsProperMap squares :=
  BranchedCover.isProperMap_sq.prodMap BranchedCover.isProperMap_sq

/-- The map `(z, w) ↦ (z², w²)` is a branched covering over the two planes. -/
theorem isBranchedCovering_squares : IsBranchedCovering squares crossing := by
  have hloc : ∀ x, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ crossing) := by
    rintro ⟨a, b⟩ N hN
    obtain ⟨A, hA, C, hC, hAC⟩ := mem_nhds_prod_iff.1 hN
    have hd : ∀ a : ℂ, ∀ N ∈ 𝓝 a, ∃ V ⊆ N, IsOpen V ∧ a ∈ V ∧ IsConnected (V \ {0}) := fun a N =>
      exists_isConnected_diff_of_countable (by simp) (countable_singleton 0) a
    obtain ⟨V, hVA, hV, ha, hVc⟩ := hd a A hA
    obtain ⟨V', hVC, hV', hb, hVc'⟩ := hd b C hC
    refine ⟨V ×ˢ V', (prod_mono hVA hVC).trans hAC, hV.prod hV', ⟨ha, hb⟩, ?_⟩
    convert hVc.prod hVc'
    ext q
    simp only [crossing, mem_sdiff, mem_prod, mem_ofPred_eq, mem_singleton_iff]
    tauto
  have hs : ∀ v, ∃ a b : ℂ, v = (a ^ 2, b ^ 2) := fun v =>
    let ⟨a, ha⟩ := BranchedCover.sq_surjective v.1
    let ⟨b, hb⟩ := BranchedCover.sq_surjective v.2
    ⟨a, b, Prod.ext ha.symm hb.symm⟩
  have hcov : ∀ a : ℂ, a ^ 2 ≠ 0 → IsEvenlyCovered (fun z : ℂ => z ^ 2) (a ^ 2) (Fin 2) :=
    fun a ha => isEvenlyCovered_fin_two_of_involution BranchedCover.isQuotientMap_sq continuous_neg
      neg_neg BranchedCover.sq_eq_sq_iff fun h => ha (by simp [neg_eq_self.1 h])
  refine .of_isProperMap isProperMap_squares (fun v => ?_) (fun v => ?_) (fun v hv => ?_) hloc ?_
  · obtain ⟨a, b, rfl⟩ := hs v
    exact ⟨(a, b), rfl⟩
  · obtain ⟨a, b, rfl⟩ := hs v
    rw [squares_fibre]
    exact toFinite _
  · obtain ⟨a, b, rfl⟩ := hs v
    obtain ⟨ha, hb⟩ := not_or.1 hv
    exact ((hcov a ha).prodMap (hcov b hb)).to_isEvenlyCovered_preimage
  · convert hloc using 11
    ext q
    simp [squares]

/-- The index of branching is defined at the crossing, a point with no chart: it is `4`, all the
sheets of the covering lying in one component over each bidisc. -/
theorem squares_indexOfBranching (n : ℕ) :
    HasIndexOfBranching squares crossing 0 n ↔ n = 4 := by
  have h0 : squares 0 = 0 := by simp [squares, Prod.ext_iff]
  have h4 : HasIndexOfBranching squares crossing 0 4 := by
    refine (isBranchedCovering_squares.hasIndexOfBranching_iff isProperMap_squares).2
      ⟨by norm_num, by simp [squares], fun W hW => ?_⟩
    rw [h0] at hW ⊢
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hW
    set r := Real.sqrt ε with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hε
    have hpre : squares ⁻¹' Metric.ball 0 ε = Metric.ball 0 r := by
      ext q
      simp only [mem_preimage, mem_ball_zero_iff, squares, Prod.norm_def, norm_pow, max_lt_iff, hr,
        Real.lt_sqrt (norm_nonneg _)]
    have hcomp : connectedComponentIn (squares ⁻¹' Metric.ball 0 ε) 0 = Metric.ball 0 r :=
      hpre ▸ (convex_ball (0 : ℂ × ℂ) r).isPreconnected.connectedComponentIn
        (Metric.mem_ball_self hr0)
    refine ⟨Metric.ball 0 ε, hball, Metric.isOpen_ball, Metric.mem_ball_self hε,
      (convex_ball (0 : ℂ × ℂ) ε).isConnected ⟨0, Metric.mem_ball_self hε⟩, fun v hv hvB => ?_⟩
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq v.1 two_pos
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq v.2 two_pos
    have hv' : v = (a ^ 2, b ^ 2) := by rw [ha, hb]
    have hab : a ≠ 0 ∧ b ≠ 0 := by
      constructor <;> rintro rfl <;> exact hvB (by simp [hv'])
    have hsub : squares ⁻¹' {v} ⊆ Metric.ball 0 r := fun q hq =>
      hpre ▸ (by rw [mem_preimage, mem_singleton_iff.1 hq]; exact hv)
    rw [hcomp, inter_eq_right.2 hsub, hv', squares_fibre, ncard_prod,
      ncard_pair (fun h => hab.1 (by simpa using self_eq_neg.1 h)),
      ncard_pair (fun h => hab.2 (by simpa using self_eq_neg.1 h))]
  exact ⟨fun h => h.unique h4, fun h => h ▸ h4⟩

/-- A connected part of the two planes that misses their common point lies in one of them. -/
theorem crossing_connected {S : Set (ℂ × ℂ)} (hS : IsPreconnected S) (hSB : S ⊆ crossing \ {0}) :
    S ⊆ {q | q.1 = 0} ∨ S ⊆ {q | q.2 = 0} := by
  by_contra! h
  obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := h.imp not_subset.1 not_subset.1
  obtain ⟨q, hq, h1, h2⟩ := hS {q | q.1 ≠ 0} {q | q.2 ≠ 0}
    (isOpen_ne_fun continuous_fst continuous_const) (isOpen_ne_fun continuous_snd continuous_const)
    (fun q hq => not_and_or.1 fun h3 => (hSB hq).2 (Prod.ext h3.1 h3.2)) ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
  exact (hSB hq).1.elim h1 h2

/-- At the crossing of the two planes the branch set is not flat: there the map has no branching
index, only the index of branching `4`. -/
theorem squares_index (n : ℕ) : ¬ HasBranchingIndex ℂ squares crossing 0 n := by
  rintro ⟨hn, e, e', hmaps, -, hx, -, het, hx0, hf, hB⟩
  have h0 : squares 0 = 0 := by simp [squares, Prod.ext_iff]
  have hs : 0 ∈ e'.source := h0 ▸ hmaps hx
  have he0 : e' 0 = (0, 0) := by
    have h1 := hf 0 hx
    rwa [h0, hx0, zero_pow hn.ne'] at h1
  -- the axis of the chart, without its centre, is connected
  obtain ⟨V, hV1, hV, hV0, hVc⟩ := exists_isConnected_diff_of_countable (E := ℂ) (by simp)
    (countable_singleton 0) 0 (Metric.ball_mem_nhds 0 one_pos)
  have ht (v : ℂ) (hv : v ∈ V) : ((0 : ℂ), v) ∈ e'.target := by
    rw [het]
    exact ⟨Metric.mem_ball_self one_pos, hV1 hv⟩
  have hS := crossing_connected (S := (fun v : ℂ => e'.symm (0, v)) '' (V \ {0}))
    (hVc.isPreconnected.image _ (e'.continuousOn_symm.comp (by fun_prop) fun v hv => ht v hv.1)) (by
      rintro _ ⟨v, ⟨hv, hv0⟩, rfl⟩
      have h1 : (e' (e'.symm (0, v))).1 = 0 := by rw [e'.right_inv (ht v hv)]
      refine ⟨(hB _ (e'.map_target (ht v hv))).2 h1, fun h => hv0 ?_⟩
      have h2 := e'.right_inv (ht v hv)
      rw [show e'.symm (0, v) = 0 from h, he0] at h2
      exact (congrArg Prod.snd h2).symm)
  -- but it has points on each of the planes
  have hmem : ∀ j : ℂ → ℂ × ℂ, Continuous j → j 0 = 0 → (∀ t, j t ∈ crossing) →
      (∀ t, j t = 0 → t = 0) → ∃ t ≠ 0, j t ∈ (fun v : ℂ => e'.symm (0, v)) '' (V \ {0}) :=
    fun j hj hj0 hjc hji => by
    have hN : e'.source ∩ e' ⁻¹' (univ ×ˢ V) ∈ 𝓝 (j 0) :=
      (e'.isOpen_inter_preimage (isOpen_univ.prod hV)).mem_nhds
        (by rw [hj0]; exact ⟨hs, by simp [he0, hV0]⟩)
    obtain ⟨t, ht0, hts, -, htV⟩ := Filter.nonempty_of_mem
      (inter_mem_nhdsWithin {0}ᶜ (hj.continuousAt.preimage_mem_nhds hN))
    have h1 : e' (j t) = (0, (e' (j t)).2) := Prod.ext ((hB _ hts).1 (hjc t)) rfl
    refine ⟨t, ht0, _, ⟨htV, fun h2 => ht0 (hji t (e'.injOn hts hs ?_))⟩, ?_⟩
    · rw [h1, mem_singleton_iff.1 h2, he0]
    · show e'.symm (0, (e' (j t)).2) = j t
      rw [← h1, e'.left_inv hts]
  rcases hS with h1 | h1
  · obtain ⟨t, ht, h2⟩ := hmem (fun t => (t, 0)) (by fun_prop) rfl (fun t => .inr rfl)
      fun t h => congrArg Prod.fst h
    exact ht (h1 h2)
  · obtain ⟨t, ht, h2⟩ := hmem (fun t => (0, t)) (by fun_prop) rfl (fun t => .inl rfl)
      fun t h => congrArg Prod.snd h
    exact ht (h1 h2)
/-- Two planes with a point in common, each mapped identically to the plane: off the image of that
point there are two sheets, and the point has no index of branching, since the planes come apart
there when it is removed and the map is no branched covering. -/
theorem twoPlanes_no_indexOfBranching (n : ℕ) :
    ¬ HasIndexOfBranching (fun q : crossing => q.1.1 + q.1.2) {0} ⟨0, .inl rfl⟩ n := fun h => by
  obtain ⟨V, O, hm, -, -, hx, rfl, hO, hb, -⟩ := h.2.2 univ Filter.univ_mem
  obtain ⟨T, -, hT, h0, hTc⟩ := hb.exists_isConnected_diff_preimage
    ⟨_, mem_connectedComponentIn hx⟩ Filter.univ_mem
  have hT' := hO.isOpenMap_subtype_val T hT
  have hS := crossing_connected (hTc.isPreconnected.image _
    (continuous_subtype_val.comp continuous_subtype_val).continuousOn) (by
      rintro _ ⟨y, ⟨-, hy⟩, rfl⟩
      exact ⟨y.1.2, fun h => hy (by simp_all)⟩)
  -- each of the planes has points in `T` other than the common one
  have hmem : ∀ j : ℂ → crossing, Continuous j → (∀ t, (j t).1.1 + (j t).1.2 = t) →
      j 0 = ⟨0, .inl rfl⟩ → ∃ t ≠ 0, (j t).1 ∈ (Subtype.val ∘ Subtype.val) ''
        (T \ hm.restrict ⁻¹' (Subtype.val ⁻¹' {0})) := fun j hj hjt hj0 => by
    have h1 : j ⁻¹' (Subtype.val '' T) ∈ 𝓝 0 :=
      (hT'.preimage hj).mem_nhds (by rw [mem_preimage, hj0]; exact ⟨_, h0, rfl⟩)
    obtain ⟨t, ht, y, hy, h⟩ := Filter.nonempty_of_mem (inter_mem_nhdsWithin {0}ᶜ h1)
    exact ⟨t, ht, y, ⟨hy, fun h2 => ht ((hjt t).symm.trans (h ▸ h2))⟩, congrArg Subtype.val h⟩
  rcases hS with h1 | h1
  · obtain ⟨t, ht, h2⟩ := hmem (fun t => ⟨(t, 0), .inr rfl⟩) (by fun_prop) (fun t => add_zero t) rfl
    exact ht (h1 h2)
  · obtain ⟨t, ht, h2⟩ := hmem (fun t => ⟨(0, t), .inl rfl⟩) (by fun_prop) (fun t => zero_add t) rfl
    exact ht (h1 h2)

/-- At a vertex of the branch graph: space modulo the half-turns about its three axes is branched
over three half-lines from a point, and there the index is the number `4` of these rotations. -/
theorem vertex_index (n : ℕ) :
    HasIndexOfBranching FurtherNotions.tripodMap FurtherNotions.tripod 0 n ↔ n = 4 :=
  have h4 := FurtherNotions.hasIndexOfBranching_tripodMap
  ⟨fun h => h.unique h4, fun h => h ▸ h4⟩

/-- At an isolated point of the branch set, which in space is not flat either, the identity has
index of branching `1`. -/
theorem isolated_point_index (n : ℕ) :
    HasIndexOfBranching (id : ℂ × ℝ → ℂ × ℝ) {0} 0 n ↔ n = 1 := by
  have hd : ∀ x : ℂ × ℝ, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ {0}) := fun x N =>
    exists_isConnected_diff_of_countable (by norm_num) (countable_singleton 0) x
  have hb : IsBranchedCovering (id : ℂ × ℝ → ℂ × ℝ) {0} :=
    .of_isProperMap isProperMap_id Function.surjective_id (fun y => finite_singleton y)
      (fun y _ => isEvenlyCovered_id y) hd hd
  have h1 : HasIndexOfBranching (id : ℂ × ℝ → ℂ × ℝ) {0} 0 1 := by
    refine (hb.hasIndexOfBranching_iff isProperMap_id).2 ⟨one_pos, rfl, fun W hW => ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hW
    have hconn := (convex_ball (0 : ℂ × ℝ) ε).isConnected ⟨0, Metric.mem_ball_self hε⟩
    refine ⟨Metric.ball 0 ε, hball, Metric.isOpen_ball, Metric.mem_ball_self hε, hconn,
      fun v hv _ => ?_⟩
    rw [preimage_id, hconn.isPreconnected.connectedComponentIn (Metric.mem_ball_self hε),
      preimage_id, inter_eq_right.2 (singleton_subset_iff.2 hv), ncard_singleton]
  exact ⟨fun h => h.unique h1, fun h => h ▸ h1⟩

/-- The plane twice, squared on the first sheet and mapped identically on the second. -/
def twoSheets : ℂ ⊕ ℂ → ℂ := Sum.elim (fun z => z ^ 2) id

/-- Only the sheets at the point count: over the branch point `0` of `twoSheets` one point has
index of branching `2` and the other `1`, though nearby fibres have three points. -/
theorem twoSheets_indexOfBranching :
    HasIndexOfBranching twoSheets {0} (Sum.inl 0) 2 ∧
      HasIndexOfBranching twoSheets {0} (Sum.inr 0) 1 := by
  have chart : ∀ (j : ℂ → ℂ ⊕ ℂ) (hj : IsOpenEmbedding j) (k : ℕ), 0 < k →
      (∀ z, twoSheets (j z) = z ^ k) → HasIndexOfBranching twoSheets {0} (j 0) k := by
    intro j hj k hk hjk
    refine (HasBranchingIndex.of_charts (F := NoDirection)
      (e := (hj.toOpenPartialHomeomorph j).symm.trans planeChart.toOpenPartialHomeomorph)
      (e' := planeChart.toOpenPartialHomeomorph) hk ?_ ?_ (fun _ _ => ?_) (fun y hy => ?_)
      ?_).hasIndexOfBranching
    · simp
    · simp [planeChart_fst, hj.toOpenPartialHomeomorph_left_inv]
    · simp
    · obtain ⟨z, rfl⟩ : y ∈ range j := by simpa using hy
      exact Prod.ext (by simp [planeChart_fst, hjk, hj.toOpenPartialHomeomorph_left_inv])
        (Subsingleton.elim _ _)
    · intro y _
      simp [planeChart_fst]
  exact ⟨chart _ IsOpenEmbedding.inl 2 two_pos fun _ => rfl,
    chart _ IsOpenEmbedding.inr 1 one_pos fun z => (pow_one z).symm⟩

/-- Only small neighbourhoods count: at `1` the squaring map has index of branching `1` over the
marked points `0` and `1`, though over the whole plane it has two sheets. -/
theorem indexOfBranching_simple_point (n : ℕ) :
    HasIndexOfBranching (fun z : ℂ => z ^ 2) {0, 1} 1 n ↔ n = 1 := by
  have hd : HasDerivAt (fun z : ℂ => z ^ 2 - 1) 2 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℂ)).sub_const 1
  have h : HasSmoothBranchingIndex NoDirection 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z ^ 2) {0, 1} 1 1 :=
    hasSmoothBranchingIndex_of_sub_eq_pow (φ := fun z => z ^ 2 - 1) one_pos
      (continuous_pow 2).continuousAt
      (by
        filter_upwards [isOpen_ne.mem_nhds (show (1 : ℂ) ^ 2 ≠ 0 by simp)] with u hu
        simp [hu])
      (.of_forall fun z => ((contDiff_id.pow 2).sub contDiff_const).contDiffAt) hd two_ne_zero
      (by simp) (.of_forall fun z => by simp)
  have h1 := h.hasBranchingIndex.hasIndexOfBranching
  exact ⟨fun h' => h'.unique h1, fun h' => h' ▸ h1⟩

open AbstractSimplicialComplex in
/-- The source's index.  Let `p` be the map of realisations of a simplicial map that is injective on
the faces, and a branched covering over the union `B` of some closed faces; let `S` be the open star
of the face that has `p x` in its relative interior.  Then `m` is the index of branching at `x`
exactly when `p x` lies in `B` and the component of `x` over `S` has `m` sheets. -/
theorem simplicial_indexOfBranching {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {J : AbstractSimplicialComplex ι} {K : AbstractSimplicialComplex κ} {φ : ι → κ}
    (hφ : ∀ s ∈ J.faces, s.image φ ∈ K.faces) (hinj : ∀ s ∈ J.faces, InjOn φ s)
    {F : Set (Finset κ)} {B : Set K.stdRealization}
    (hB : ∀ y, y ∈ B ↔ ∃ s ∈ F, (y : κ → ℝ) ∈ closedFace s)
    (hb : IsBranchedCovering (simplicialMap hφ) B) (x : J.stdRealization) (m : ℕ) :
    letI p : J.stdRealization → K.stdRealization := simplicialMap hφ
    letI S : Set K.stdRealization := {y | ∀ k, 0 < (p x : κ → ℝ) k → 0 < (y : κ → ℝ) k}
    HasIndexOfBranching p B x m ↔ 0 < m ∧ p x ∈ B ∧
      ∀ y ∈ S, y ∉ B → (connectedComponentIn (p ⁻¹' S) x ∩ p ⁻¹' {y}).ncard = m := by
  have hS : {y : K.stdRealization | ∀ k, 0 < (simplicialMap hφ x : κ → ℝ) k →
      0 < (y : κ → ℝ) k} = starAt (simplicialMap hφ x) 1 := by
    simp [starAt]
  rw [hS]
  exact hasIndexOfBranching_simplicialMap_iff hinj hB hb x m

end

end BranchingIndexSanity

/-! ### The branch set that is given -/

namespace Supplements.BranchingIndexSanity

variable {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X}
  {B B' : Set X} {x : M} {m n : ℕ}

/-- The index of branching does not depend on the given branch set: if one works, as the singular
set of a branched covering does, then no other gives another number. -/
theorem indexOfBranching_independent (h : HasIndexOfBranching p B x m)
    (h' : HasIndexOfBranching p B' x n) : m = n :=
  eq_of_hasIndexOfBranching h h'

/-- The branching index depends neither on the given branch set nor on the space of directions. -/
theorem index_independent [T2Space M] [ProperSpace F] [ProperSpace F']
    (h : HasBranchingIndex F p B x m) (h' : HasBranchingIndex F' p B' x n) : m = n :=
  eq_of_hasIndexOfBranching h.hasIndexOfBranching h'.hasIndexOfBranching

/-- Only singular points count: where the map is a covering the index is `1`, whatever the branch
set.  So a point of index greater than `1` lies over the singular set of the map. -/
theorem index_eq_one_of_covering (h : HasBranchingIndex F p B x m)
    (hp : IsCoveringMapOn p {p x}) : m = 1 := by
  obtain ⟨q, hq, rfl⟩ := hp.isLocalHomeomorphOn x rfl
  have hb := h.mem
  obtain ⟨-, e, e', hmaps, -, hx, -, -, -, -, hB⟩ := id h
  refine h.unique (.of_charts (e := q.trans e') (e' := e') one_pos ⟨hq, hmaps hx⟩
    ((hB _ (hmaps hx)).1 hb) (fun y hy => hy.2) (fun y _ => ?_) hB)
  rw [pow_one]
  rfl

end Supplements.BranchingIndexSanity
