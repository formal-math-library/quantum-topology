import Canon.Other.Proofs.Lemmas.TQFT.Extended.Immersion
import Canon.Other.Proofs.Manifold.Orientation
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Signed submanifolds as manifolds

The carrier of a signed submanifold is a manifold without boundary: the charts are the retractions
of its submanifold charts. Its inclusion is an immersion, a map into it is smooth when it is smooth
into the ambient space, and a map on it is smooth when it is smooth within the carrier. For signs
in `ℤˣ` the signs orient it, and signed maps are the orientation preserving ones.

## Main definitions

* `SignedSubmanifold.Space M`: the carrier as a manifold, with `incl` into the ambient space.
* `SignedSubmanifold.frameSign M p`: the sign of the coordinate frame at `p`.
* `SignedSubmanifold.orientation M`: the orientation by the signs.
-/

open Set Filter Topology Module Function
open scoped Manifold ContDiff

noncomputable section

namespace Canon.SignedSubmanifold

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {ε : Type*} [InvolutiveNeg ε] {d : ℕ} (M : SignedSubmanifold ε d V)
  {M' : SignedSubmanifold ε d V'}

/-- The carrier of a signed submanifold as a space of its own. -/
def Space : Type _ := M.carrier

instance : TopologicalSpace M.Space := inferInstanceAs (TopologicalSpace M.carrier)

instance : T2Space M.Space := inferInstanceAs (T2Space M.carrier)

/-- The inclusion in the ambient space. -/
def incl (p : M.Space) : V := Subtype.val p

theorem incl_mem (p : M.Space) : M.incl p ∈ M.carrier := Subtype.property p

theorem isEmbedding_incl : IsEmbedding M.incl := IsEmbedding.subtypeVal

theorem range_incl : range M.incl = M.carrier := Subtype.range_coe

theorem incl_injective : Injective M.incl := Subtype.val_injective

/-- The point of the space given by a point of the carrier. -/
def point (q : V) (h : q ∈ M.carrier) : M.Space := ⟨q, h⟩

@[simp]
theorem incl_point (q : V) (h : q ∈ M.carrier) : M.incl (M.point q h) = q := rfl

/-- The chosen submanifold chart at a point. -/
def coordChart (p : M.Space) : SubmanifoldChart d M.carrier :=
  (M.isSubmanifold _ (M.incl_mem p)).choose

theorem incl_mem_source (p : M.Space) : M.incl p ∈ (M.coordChart p).source :=
  (M.isSubmanifold _ (M.incl_mem p)).choose_spec

/-- Euclidean space read as tuples of coordinates. -/
def coordEquiv (d : ℕ) : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
  EuclideanSpace.equiv (Fin d) ℝ

theorem coordEquiv_basisFun (i : Fin d) :
    coordEquiv d (EuclideanSpace.basisFun (Fin d) ℝ i) = Pi.single i 1 := by
  ext j
  simp [coordEquiv, EuclideanSpace.basisFun_apply, Pi.single_apply]

open scoped Classical in
/-- The point of the space at `q`, or `p` if `q` is off the carrier. -/
def pointNear (p : M.Space) (q : V) : M.Space := if h : q ∈ M.carrier then M.point q h else p

theorem incl_pointNear (p : M.Space) {q : V} (h : q ∈ M.carrier) :
    M.incl (M.pointNear p q) = q := by
  rw [pointNear, dif_pos h, incl_point]

/-- The chart at a point: the retraction of the chosen submanifold chart. -/
def spaceChart (p : M.Space) : OpenPartialHomeomorph M.Space (EuclideanSpace ℝ (Fin d)) where
  toFun q := (coordEquiv d).symm ((M.coordChart p).coord (M.incl q))
  invFun w := M.pointNear p ((M.coordChart p).param (coordEquiv d w))
  source := M.incl ⁻¹' (M.coordChart p).source
  target := coordEquiv d ⁻¹' (M.coordChart p).domain
  map_source' q hq := by simpa using (M.coordChart p).coord_mem _ hq
  map_target' w hw := by
    have h := (M.coordChart p).param_mem _ hw
    show M.incl (M.pointNear p ((M.coordChart p).param (coordEquiv d w))) ∈
      (M.coordChart p).source
    rw [M.incl_pointNear p h.1]
    exact h.2
  left_inv' q hq := by
    have h := (M.coordChart p).param_coord _ ⟨M.incl_mem q, hq⟩
    have h' : (M.coordChart p).param (coordEquiv d ((coordEquiv d).symm
        ((M.coordChart p).coord (M.incl q)))) = M.incl q := by simpa using h
    have hm : (M.coordChart p).param (coordEquiv d ((coordEquiv d).symm
        ((M.coordChart p).coord (M.incl q)))) ∈ M.carrier := by rw [h']; exact M.incl_mem q
    exact M.incl_injective ((M.incl_pointNear p hm).trans h')
  right_inv' w hw := by
    show (coordEquiv d).symm ((M.coordChart p).coord (M.incl (M.pointNear p _))) = w
    rw [M.incl_pointNear p ((M.coordChart p).param_mem _ hw).1,
      (M.coordChart p).coord_param _ hw, ContinuousLinearEquiv.symm_apply_apply]
  open_source := (M.coordChart p).isOpen_source.preimage M.isEmbedding_incl.continuous
  open_target := (M.coordChart p).isOpen_domain.preimage (coordEquiv d).continuous
  continuousOn_toFun := (coordEquiv d).symm.continuous.comp_continuousOn
    ((M.coordChart p).contDiffOn_coord.continuousOn.comp
      (s := M.incl ⁻¹' (M.coordChart p).source) M.isEmbedding_incl.continuous.continuousOn
      fun _ hq ↦ hq)
  continuousOn_invFun := by
    refine M.isEmbedding_incl.isInducing.continuousOn_iff.2 ?_
    refine ((M.coordChart p).contDiffOn_param.continuousOn.comp
      (coordEquiv d).continuous.continuousOn
      fun _ hw ↦ hw).congr fun w hw ↦ ?_
    exact M.incl_pointNear p ((M.coordChart p).param_mem _ hw).1

theorem spaceChart_apply (p q : M.Space) :
    M.spaceChart p q = (coordEquiv d).symm ((M.coordChart p).coord (M.incl q)) :=
  rfl

theorem incl_spaceChart_symm (p : M.Space) {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ (M.spaceChart p).target) :
    M.incl ((M.spaceChart p).symm w) = (M.coordChart p).param (coordEquiv d w) := by
  exact M.incl_pointNear p ((M.coordChart p).param_mem _ hw).1

instance : ChartedSpace (EuclideanSpace ℝ (Fin d)) M.Space where
  atlas := range M.spaceChart
  chartAt := M.spaceChart
  mem_chart_source := M.incl_mem_source
  chart_mem_atlas p := ⟨p, rfl⟩

theorem chartAt_eq (p : M.Space) :
    chartAt (EuclideanSpace ℝ (Fin d)) p = M.spaceChart p :=
  rfl

instance : IsManifold (𝓡 d) ∞ M.Space :=
  isManifold_of_contDiffOn _ _ _ <| by
    rintro _ _ ⟨p, rfl⟩ ⟨p', rfl⟩
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
      Function.comp_id, preimage_id_eq, id_eq, range_id, inter_univ]
    refine ((coordEquiv d).symm.contDiff.comp_contDiffOn
      ((M.coordChart p').contDiffOn_coord.comp
        ((M.coordChart p).contDiffOn_param.comp
          (s := ((M.spaceChart p).symm.trans (M.spaceChart p')).source)
          (coordEquiv d).contDiff.contDiffOn fun w hw ↦ hw.1) fun w hw ↦ ?_)).congr
      fun w hw ↦ ?_
    · rw [OpenPartialHomeomorph.trans_source] at hw
      have h : M.incl ((M.spaceChart p).symm w) ∈ (M.coordChart p').source := hw.2
      rwa [M.incl_spaceChart_symm p hw.1] at h
    · rw [OpenPartialHomeomorph.trans_source] at hw
      show M.spaceChart p' ((M.spaceChart p).symm w) = _
      rw [M.spaceChart_apply, M.incl_spaceChart_symm p hw.1]
      rfl

/-- The inclusion is smooth. -/
theorem contMDiff_incl : ContMDiff (𝓡 d) 𝓘(ℝ, V) ∞ M.incl := fun p ↦ by
  refine (contMDiffAt_iff_source (I := 𝓡 d) (x := p)).2 ?_
  simp only [extChartAt, modelWithCornersSelf_coe, range_id, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, M.chartAt_eq]
  refine ContMDiffAt.contMDiffWithinAt (contMDiffAt_iff_contDiffAt.2 ?_)
  refine ContDiffOn.contDiffAt (s := (M.spaceChart p).target) ?_
    ((M.spaceChart p).open_target.mem_nhds ((M.spaceChart p).map_source (M.incl_mem_source p)))
  exact ((M.coordChart p).contDiffOn_param.comp (coordEquiv d).contDiff.contDiffOn
    fun _ hw ↦ hw).congr fun w hw ↦ M.incl_spaceChart_symm p hw

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- A map into a signed submanifold is smooth where it is smooth into the ambient space. -/
theorem contMDiffAt_of_incl {g : N → M.Space} {x : N}
    (hg : ContMDiffAt I 𝓘(ℝ, V) ∞ (M.incl ∘ g) x) : ContMDiffAt I (𝓡 d) ∞ g x := by
  rw [contMDiffAt_iff_target]
  refine ⟨M.isEmbedding_incl.isInducing.continuousAt_iff.2 hg.continuousAt, ?_⟩
  have h : ContDiffAt ℝ ∞ ((coordEquiv d).symm ∘ (M.coordChart (g x)).coord) (M.incl (g x)) :=
    (coordEquiv d).symm.contDiff.contDiffAt.comp _
      (((M.coordChart (g x)).contDiffOn_coord _ (M.incl_mem_source _)).contDiffAt
        ((M.coordChart (g x)).isOpen_source.mem_nhds (M.incl_mem_source _)))
  exact (h.contMDiffAt.comp x hg).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)

/-- A map into a signed submanifold is smooth if it is smooth into the ambient space. -/
theorem contMDiff_of_incl {g : N → M.Space} (hg : ContMDiff I 𝓘(ℝ, V) ∞ (M.incl ∘ g)) :
    ContMDiff I (𝓡 d) ∞ g :=
  fun x ↦ M.contMDiffAt_of_incl (hg x)

/-- A map of the ambient space that is smooth within the carrier is smooth on the space. -/
theorem contMDiff_comp_incl {f : V → V'} (hf : ContDiffOn ℝ ∞ f M.carrier) :
    ContMDiff (𝓡 d) 𝓘(ℝ, V') ∞ (f ∘ M.incl) :=
  hf.contMDiffOn.comp_contMDiff M.contMDiff_incl M.incl_mem

/-- A map of the ambient space that is smooth on the space near a point is smooth within the
carrier there. -/
theorem contDiffWithinAt_of_comp_incl {f : V → V'} {p : M.Space}
    (hf : ContMDiffAt (𝓡 d) 𝓘(ℝ, V') ∞ (f ∘ M.incl) p) :
    ContDiffWithinAt ℝ ∞ f M.carrier (M.incl p) := by
  have hsrc := M.incl_mem_source p
  set c := M.coordChart p
  have hF : ContDiffAt ℝ ∞ (f ∘ c.param) (c.coord (M.incl p)) := by
    have h := (contMDiffAt_iff_source (I := 𝓡 d) (x := p)).1 hf
    simp only [extChartAt, modelWithCornersSelf_coe, range_id, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, M.chartAt_eq,
      contMDiffWithinAt_univ] at h
    have h1 : ContDiffAt ℝ ∞ ((f ∘ M.incl) ∘ (M.spaceChart p).symm) (M.spaceChart p p) :=
      contMDiffAt_iff_contDiffAt.1 h
    have h' : ContDiffAt ℝ ∞ (((f ∘ M.incl) ∘ (M.spaceChart p).symm) ∘ (coordEquiv d).symm)
        (c.coord (M.incl p)) :=
      ContDiffAt.comp (f := (coordEquiv d).symm) (c.coord (M.incl p)) h1
        (coordEquiv d).symm.contDiff.contDiffAt
    refine h'.congr_of_eventuallyEq ?_
    filter_upwards [c.isOpen_domain.mem_nhds (c.coord_mem _ hsrc)] with x hx
    have hx' : (coordEquiv d).symm x ∈ (M.spaceChart p).target := by
      simpa [spaceChart] using hx
    simp [Function.comp, M.incl_spaceChart_symm p hx', c]
  refine ContDiffWithinAt.congr_of_eventuallyEq
    (f := (f ∘ c.param) ∘ c.coord) ?_ ?_ ?_
  · exact hF.comp_contDiffWithinAt _ ((c.contDiffOn_coord _ hsrc).contDiffAt
      (c.isOpen_source.mem_nhds hsrc)).contDiffWithinAt
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (c.isOpen_source.mem_nhds hsrc),
      self_mem_nhdsWithin] with q hq hqM
    simp [Function.comp, c.param_coord q ⟨hqM, hq⟩]
  · simp [Function.comp, c.param_coord _ ⟨M.incl_mem p, hsrc⟩]

/-- A map of the ambient space is smooth within the carrier if it is smooth on the space. -/
theorem contDiffOn_of_comp_incl {f : V → V'} (hf : ContMDiff (𝓡 d) 𝓘(ℝ, V') ∞ (f ∘ M.incl)) :
    ContDiffOn ℝ ∞ f M.carrier :=
  fun q hq ↦ M.contDiffWithinAt_of_comp_incl (p := ⟨q, hq⟩) (hf _)

/-! ### Tangent spaces -/

/-- The differential of the inclusion. -/
abbrev tangentMap (p : M.Space) : EuclideanSpace ℝ (Fin d) →L[ℝ] V :=
  differential (𝓡 d) 𝓘(ℝ, V) M.incl p

/-- The differential of the inclusion at a point, read in the chart at another point. -/
theorem tangentMap_eq {x y : M.Space} (hy : y ∈ (M.spaceChart x).source)
    (v : EuclideanSpace ℝ (Fin d)) :
    M.tangentMap y v = fderiv ℝ (M.coordChart x).param ((M.coordChart x).coord (M.incl y))
      (coordEquiv d (tangentCoordChange (𝓡 d) y x y v)) := by
  set c := M.coordChart x
  have hd : HasMFDerivAt (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (M.spaceChart x) y
      (tangentCoordChange (𝓡 d) y x y) := by
    have h := (mdifferentiableAt_atlas (I := 𝓡 d) (chart_mem_atlas _ x) hy).hasMFDerivAt
    rwa [mfderiv_chartAt_eq_tangentCoordChange (I := 𝓡 d) hy] at h
  have hp : HasFDerivAt c.param (fderiv ℝ c.param (c.coord (M.incl y)))
      (coordEquiv d (M.spaceChart x y)) := by
    rw [M.spaceChart_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact (c.differentiableAt_param (c.coord_mem _ hy)).hasFDerivAt
  have h := (hp.comp _ (coordEquiv d).hasFDerivAt).hasMFDerivAt.comp y hd
  have he : M.incl =ᶠ[𝓝 y] (c.param ∘ coordEquiv d) ∘ M.spaceChart x := by
    filter_upwards [(M.spaceChart x).open_source.mem_nhds hy] with z hz
    simp [Function.comp, M.spaceChart_apply, c, c.param_coord _ ⟨M.incl_mem z, hz⟩]
  exact DFunLike.congr_fun (h.congr_of_eventuallyEq he).mfderiv v

/-- The differential of the inclusion in the chart at the point itself. -/
theorem tangentMap_self (p : M.Space) (v : EuclideanSpace ℝ (Fin d)) :
    M.tangentMap p v =
      fderiv ℝ (M.coordChart p).param ((M.coordChart p).coord (M.incl p)) (coordEquiv d v) := by
  rw [M.tangentMap_eq (M.incl_mem_source p),
    tangentCoordChange_self (mem_extChartAt_source p)]

theorem tangentMap_mem_span (p : M.Space) (v : EuclideanSpace ℝ (Fin d)) :
    M.tangentMap p v ∈ Submodule.span ℝ (tangentConeAt ℝ M.carrier (M.incl p)) := by
  rw [M.tangentMap_self]
  exact (M.coordChart p).fderiv_param_mem_span ⟨M.incl_mem p, M.incl_mem_source p⟩ _

/-- The inclusion is an immersion. -/
theorem injective_tangentMap (p : M.Space) : Injective (M.tangentMap p) := fun v w h ↦ by
  rw [M.tangentMap_self, M.tangentMap_self] at h
  have := congrArg (fderiv ℝ (M.coordChart p).coord
    ((M.coordChart p).param ((M.coordChart p).coord (M.incl p)))) h
  rw [(M.coordChart p).fderiv_coord_param ((M.coordChart p).coord_mem _ (M.incl_mem_source p)),
    (M.coordChart p).fderiv_coord_param ((M.coordChart p).coord_mem _
      (M.incl_mem_source p))] at this
  exact (coordEquiv d).injective this

/-- The tangent vectors are the values of the differential of the inclusion. -/
theorem exists_tangentMap_eq {p : M.Space} {w : V}
    (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ M.carrier (M.incl p))) :
    ∃ v, M.tangentMap p v = w := by
  refine ⟨(coordEquiv d).symm (fderiv ℝ (M.coordChart p).coord (M.incl p) w), ?_⟩
  rw [M.tangentMap_self, ContinuousLinearEquiv.apply_symm_apply]
  exact (M.coordChart p).fderiv_param_coord ⟨M.incl_mem p, M.incl_mem_source p⟩ hw

/-- The coordinate frame at a point. -/
def stdFrame (p : M.Space) : Fin d → V :=
  fun i ↦ M.tangentMap p (EuclideanSpace.basisFun (Fin d) ℝ i)

theorem isTangentFrame_stdFrame (p : M.Space) :
    IsTangentFrame M.carrier (M.incl p) (M.stdFrame p) :=
  ⟨M.incl_mem p, (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.linearIndependent.map'
    (M.tangentMap p).toLinearMap (LinearMap.ker_eq_bot.2 (M.injective_tangentMap p)),
    fun _ ↦ M.tangentMap_mem_span p _⟩

theorem stdFrame_eq (p : M.Space) : M.stdFrame p = (M.coordChart p).frame (M.incl p) := by
  funext i
  rw [stdFrame, M.tangentMap_self, SubmanifoldChart.frame, coordEquiv_basisFun]

/-- The sign of the coordinate frame at a point. -/
def frameSign (p : M.Space) : ε :=
  (M.existsUnique_hasSign (M.isTangentFrame_stdFrame p)).choose

theorem hasSign_stdFrame (p : M.Space) : M.HasSign (M.incl p) (M.stdFrame p) (M.frameSign p) :=
  (M.existsUnique_hasSign (M.isTangentFrame_stdFrame p)).choose_spec.1

/-- The sign of the image of the coordinate basis under a linear map of nonzero determinant. -/
theorem hasSign_tangentMap_comp (p : M.Space)
    (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (hA : LinearMap.det A ≠ 0) :
    M.HasSign (M.incl p) (fun i ↦ M.tangentMap p (A (EuclideanSpace.basisFun (Fin d) ℝ i)))
      (if 0 < LinearMap.det A then M.frameSign p else -M.frameSign p) := by
  set b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hdet : (LinearMap.toMatrix b b A).transpose.det = LinearMap.det A := by
    rw [Matrix.det_transpose, LinearMap.det_toMatrix]
  have he : (fun i ↦ M.tangentMap p (A (EuclideanSpace.basisFun (Fin d) ℝ i))) =
      frameComb (LinearMap.toMatrix b b A).transpose (M.stdFrame p) := by
    funext i
    simp only [frameComb, Matrix.transpose_apply, LinearMap.toMatrix_apply, stdFrame, ← map_smul,
      ← map_sum]
    congr 1
    exact (b.sum_repr (A (b i))).symm
  rw [he]
  split_ifs with h
  · exact M.hasSign_of_det_pos (M.hasSign_stdFrame p) (hdet.symm ▸ h)
  · exact M.hasSign_of_det_neg (M.hasSign_stdFrame p)
      (hdet.symm ▸ (lt_of_le_of_ne (not_lt.1 h) hA))

/-- Near a point the coordinate frames of the nearby charts have signs which differ from that of
the point by the sign of the change of coordinates. -/
theorem eventually_frameSign (x : M.Space) : ∀ᶠ y in 𝓝 x, y ∈ (M.spaceChart x).source →
    LinearMap.det (tangentCoordChange (𝓡 d) x y y).toLinearMap ≠ 0 →
      M.frameSign x = if 0 < LinearMap.det (tangentCoordChange (𝓡 d) x y y).toLinearMap
        then M.frameSign y else -M.frameSign y := by
  set c := M.coordChart x
  have hcont : ContinuousOn (fun y : M.Space ↦ (M.incl y, c.frame (M.incl y)))
      (M.spaceChart x).source :=
    M.isEmbedding_incl.continuous.continuousOn.prodMk
      (c.continuousOn_frame.comp M.isEmbedding_incl.continuous.continuousOn
        fun z hz ↦ ⟨M.incl_mem z, hz⟩)
  have hev := M.eventually_hasSign (M.hasSign_stdFrame x)
  rw [M.stdFrame_eq x] at hev
  have hev' : ∀ᶠ y in 𝓝 x, M.HasSign (M.incl y) (c.frame (M.incl y)) (M.frameSign x) := by
    refine (tendsto_nhdsWithin_iff.2 ⟨(hcont.continuousAt
      ((M.spaceChart x).open_source.mem_nhds (M.incl_mem_source x))).tendsto, ?_⟩).eventually hev
    filter_upwards [(M.spaceChart x).open_source.mem_nhds (M.incl_mem_source x)] with y hy
    exact c.isTangentFrame_frame ⟨M.incl_mem y, hy⟩
  filter_upwards [hev'] with y hy hsrc hA
  refine hasSign_unique hy ?_
  convert M.hasSign_tangentMap_comp y _ hA using 1
  funext i
  rw [M.tangentMap_eq hsrc, ContinuousLinearMap.coe_coe,
    tangentCoordChange_symm (I := 𝓡 d) (mem_chart_source _ y) hsrc, SubmanifoldChart.frame,
    coordEquiv_basisFun]

variable {M}

/-- The differential within the carrier of a map is read on the space through the inclusion. -/
theorem fderivWithin_tangentMap {f : V → V'} (hf : ContDiffOn ℝ ∞ f M.carrier) (p : M.Space)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderivWithin ℝ f M.carrier (M.incl p) (M.tangentMap p v) =
      differential (𝓡 d) 𝓘(ℝ, V') (f ∘ M.incl) p v := by
  have h := ((hf.differentiableOn (by simp) _ (M.incl_mem p)).hasFDerivWithinAt
    |>.hasMFDerivWithinAt).comp (s := univ) p
      ((M.contMDiff_incl p).mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt
      fun z _ ↦ M.incl_mem z
  exact (DFunLike.congr_fun (hasMFDerivWithinAt_univ.1 h).mfderiv v).symm

/-- The differential within the carrier of a map into another signed submanifold is the
differential of the map of spaces. -/
theorem fderivWithin_comp_tangentMap {f : V → V'} (hf : ContDiffOn ℝ ∞ f M.carrier)
    {g : M.Space → M'.Space} (hfg : ∀ p, f (M.incl p) = M'.incl (g p)) (p : M.Space)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderivWithin ℝ f M.carrier (M.incl p) (M.tangentMap p v) =
      M'.tangentMap (g p) (differential (𝓡 d) (𝓡 d) g p v) := by
  have he : f ∘ M.incl = M'.incl ∘ g := funext hfg
  rw [fderivWithin_tangentMap hf, he]
  have hg : ContMDiff (𝓡 d) (𝓡 d) ∞ g := M'.contMDiff_of_incl (he ▸ M.contMDiff_comp_incl hf)
  exact DFunLike.congr_fun (mfderiv_comp p ((M'.contMDiff_incl _).mdifferentiableAt (by simp))
    ((hg p).mdifferentiableAt (by simp))) v

/-- With one sign a smooth map whose map of spaces is an immersion is a signed map. -/
theorem isSignedMap_of_subsingleton [Subsingleton ε] {f : V → V'}
    (hf : ContDiffOn ℝ ∞ f M.carrier) {g : M.Space → M'.Space}
    (hfg : ∀ p, f (M.incl p) = M'.incl (g p))
    (hg : ∀ p, Injective (differential (𝓡 d) (𝓡 d) g p)) : IsSignedMap f M M' := by
  refine ⟨fun q hq ↦ by rw [show f q = M'.incl (g ⟨q, hq⟩) from hfg ⟨q, hq⟩]; exact M'.incl_mem _,
    hf, fun q v a h ↦ ?_⟩
  obtain ⟨hq, hli, hspan⟩ := M.isTangentFrame h
  set p : M.Space := ⟨q, hq⟩
  choose u hu using fun i ↦ M.exists_tangentMap_eq (p := p) (hspan i)
  set A := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.constr ℝ u
  have hAb : ∀ i, A (EuclideanSpace.basisFun (Fin d) ℝ i) = u i := fun i ↦ by
    rw [← OrthonormalBasis.coe_toBasis, Basis.constr_basis]
  set B := (differential (𝓡 d) (𝓡 d) g p).toLinearMap
  have hA : Injective A := by
    rw [← LinearMap.ker_eq_bot]
    refine LinearMap.ker_eq_bot'.2 fun w hw ↦ ?_
    rw [Basis.constr_apply_fintype] at hw
    refine (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext_elem fun i ↦ ?_
    have hu' : LinearIndependent ℝ u := LinearIndependent.of_comp (M.tangentMap p).toLinearMap
      (by rwa [show ⇑(M.tangentMap p).toLinearMap ∘ u = v from funext hu])
    simpa using Fintype.linearIndependent_iff.1 hu' _ hw i
  have hBA : LinearMap.det (B ∘ₗ A) ≠ 0 := fun h0 ↦
    (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
      (LinearMap.ker_eq_bot.2 ((hg p).comp hA : Injective (B ∘ₗ A)))
  have he : fderivWithin ℝ f M.carrier q ∘ v =
      fun i ↦ M'.tangentMap (g p) ((B ∘ₗ A) (EuclideanSpace.basisFun (Fin d) ℝ i)) :=
    funext fun i ↦ by
    rw [comp_apply, ← hu i, LinearMap.comp_apply, hAb]
    exact fderivWithin_comp_tangentMap hf hfg p _
  rw [he, show f q = M'.incl (g p) from hfg p]
  convert M'.hasSign_tangentMap_comp (g p) _ hBA using 1

/-! ### The orientation by the signs -/

/-- The orientation of Euclidean space with a sign. -/
def signedOrientation (d : ℕ) (s : ℤˣ) :
    Orientation ℝ (EuclideanSpace ℝ (Fin d)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin d)))) :=
  if s = 1 then euclideanOrientation d else -euclideanOrientation d

theorem neg_signedOrientation (s : ℤˣ) : -signedOrientation d s = signedOrientation d (-s) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp [signedOrientation]
  · rw [signedOrientation, if_neg (by decide), signedOrientation, if_pos (by decide)]
    exact neg_neg (euclideanOrientation d)

theorem preservesOrientation_signedOrientation_iff {s t : ℤˣ}
    (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    PreservesOrientation A (signedOrientation d s) (signedOrientation d t) ↔
      (0 < LinearMap.det A ∧ s = t) ∨ (LinearMap.det A < 0 ∧ s = -t) := by
  have hpos := preservesOrientation_self_iff_det_pos A (signedOrientation d s)
  have hcases : t = s ∨ t = -s := (Int.units_eq_one_or s).elim
    (fun h ↦ by subst h; exact Int.units_eq_one_or t)
    (fun h ↦ by subst h; exact (Int.units_eq_one_or t).symm.imp_right (by simp))
  have hne : s ≠ -s := (Int.units_eq_one_or s).elim (fun h ↦ by subst h; decide)
    fun h ↦ by subst h; decide
  rcases hcases with rfl | rfl
  · simp [hpos, hne]
  · rw [← neg_signedOrientation, neg_neg]
    simp only [hne, and_false, false_or, and_true]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hb : LinearMap.det A ≠ 0 := (LinearEquiv.ofBijective A h.bijective).isUnit_det'.ne_zero
      exact hb.lt_or_gt.resolve_right fun hp ↦ (hpos.2 hp).not_neg h
    · exact (preservesOrientation_or_neg (LinearMap.equivOfDetNeZero A h.ne).bijective
      _ _).resolve_left
        fun h' ↦ (hpos.1 h').not_gt h

variable (P : SignedSubmanifold ℤˣ d V) {P' : SignedSubmanifold ℤˣ d V'}

/-- The orientation of a signed submanifold in which the frames of sign `1` are positive. -/
def orientation : ManifoldOrientation (𝓡 d) P.Space where
  orient p := signedOrientation d (P.frameSign p)
  eventually_preserves x := by
    filter_upwards [P.eventually_frameSign x,
      (P.spaceChart x).open_source.mem_nhds (P.incl_mem_source x)] with y hy hsrc
    have hinv : ∀ v, tangentCoordChange (𝓡 d) x y y (tangentCoordChange (𝓡 d) y x y v) = v :=
      tangentCoordChange_symm (I := 𝓡 d) hsrc (mem_chart_source _ y)
    set A := (tangentCoordChange (𝓡 d) x y y).toLinearMap
    set B := (tangentCoordChange (𝓡 d) y x y).toLinearMap
    have hAB : LinearMap.det A * LinearMap.det B = 1 := by
      rw [← LinearMap.det_comp, show A ∘ₗ B = LinearMap.id from LinearMap.ext hinv,
        LinearMap.det_id]
    have hA : LinearMap.det A ≠ 0 := left_ne_zero_of_mul_eq_one hAB
    rw [preservesOrientation_signedOrientation_iff]
    have h := hy hsrc hA
    rcases hA.lt_or_gt with hn | hp
    · rw [if_neg hn.not_gt] at h
      exact .inr ⟨by nlinarith, by rw [h, neg_neg]⟩
    · rw [if_pos hp] at h
      exact .inl ⟨by nlinarith, h.symm⟩

theorem orientation_orient (p : P.Space) :
    P.orientation.orient p = signedOrientation d (P.frameSign p) :=
  rfl

variable {P}

/-- The map of spaces of a signed map preserves orientation. -/
theorem IsSignedMap.isOrientationPreserving {f : V → V'} (hf : IsSignedMap f P P')
    {g : P.Space → P'.Space} (hfg : ∀ p, f (P.incl p) = P'.incl (g p)) :
    IsOrientationPreserving P.orientation P'.orientation g := fun p ↦ by
  show PreservesOrientation _ (signedOrientation d _) (signedOrientation d _)
  rw [preservesOrientation_signedOrientation_iff]
  set A := (differential (𝓡 d) (𝓡 d) g p).toLinearMap
  have h := hf.2.2 _ _ _ (P.hasSign_stdFrame p)
  rw [hfg p] at h
  have hfr : fderivWithin ℝ f P.carrier (P.incl p) ∘ P.stdFrame p =
      fun i ↦ P'.tangentMap (g p) (A (EuclideanSpace.basisFun (Fin d) ℝ i)) :=
    funext fun i ↦ fderivWithin_comp_tangentMap hf.2.1 hfg p _
  rw [hfr] at h
  have hA : LinearMap.det A ≠ 0 := by
    refine fun h0 ↦ ?_
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    refine hv0 ((P.injective_tangentMap p) ?_)
    rw [map_zero]
    refine hf.eq_zero_of_fderivWithin_eq_zero (P.incl_mem p) (P.tangentMap_mem_span p v) ?_
    rw [fderivWithin_comp_tangentMap hf.2.1 hfg, show differential (𝓡 d) (𝓡 d) g p v = 0 from hv,
      map_zero]
  have h' := hasSign_unique h (P'.hasSign_tangentMap_comp (g p) A hA)
  rcases hA.lt_or_gt with hn | hp
  · exact .inr ⟨hn, by rwa [if_neg hn.not_gt] at h'⟩
  · exact .inl ⟨hp, by rwa [if_pos hp] at h'⟩

/-- A map smooth within the carrier whose map of spaces preserves orientation is a signed map. -/
theorem isSignedMap_of_isOrientationPreserving {f : V → V'} (hf : ContDiffOn ℝ ∞ f P.carrier)
    {g : P.Space → P'.Space} (hfg : ∀ p, f (P.incl p) = P'.incl (g p))
    (hg : IsOrientationPreserving P.orientation P'.orientation g) : IsSignedMap f P P' := by
  refine ⟨fun q hq ↦ by rw [show f q = P'.incl (g ⟨q, hq⟩) from hfg ⟨q, hq⟩]; exact P'.incl_mem _,
    hf, fun q v a h ↦ ?_⟩
  obtain ⟨hq, hli, hspan⟩ := P.isTangentFrame h
  set p : P.Space := ⟨q, hq⟩
  set A := (differential (𝓡 d) (𝓡 d) g p).toLinearMap
  have hsign : (0 < LinearMap.det A ∧ P.frameSign p = P'.frameSign (g p)) ∨
      (LinearMap.det A < 0 ∧ P.frameSign p = -P'.frameSign (g p)) :=
    (preservesOrientation_signedOrientation_iff _).1 (hg p)
  have hA : LinearMap.det A ≠ 0 := hsign.elim (fun h ↦ h.1.ne') fun h ↦ h.1.ne
  have hbase : P'.HasSign (f q) (fderivWithin ℝ f P.carrier q ∘ P.stdFrame p) (P.frameSign p) := by
    rw [show fderivWithin ℝ f P.carrier q ∘ P.stdFrame p =
      fun i ↦ P'.tangentMap (g p) (A (EuclideanSpace.basisFun (Fin d) ℝ i)) from
        funext fun i ↦ fderivWithin_comp_tangentMap hf hfg p _,
      show f q = P'.incl (g p) from hfg p]
    convert P'.hasSign_tangentMap_comp (g p) A hA using 1
    rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_pos h1, h2]
    · rw [if_neg h1.not_gt, h2]
  obtain ⟨B, hB, rfl⟩ := P.isSubmanifold.exists_frameComb (P.isTangentFrame_stdFrame p)
    (P.isTangentFrame h)
  rw [show fderivWithin ℝ f P.carrier q ∘ frameComb B (P.stdFrame p) =
    frameComb B (fderivWithin ℝ f P.carrier q ∘ P.stdFrame p) from
      map_frameComb (fderivWithin ℝ f P.carrier q).toLinearMap B _]
  rcases hB.lt_or_gt with hB | hB
  · rw [hasSign_unique h (P.hasSign_of_det_neg (P.hasSign_stdFrame p) hB)]
    exact P'.hasSign_of_det_neg hbase hB
  · rw [hasSign_unique h (P.hasSign_of_det_pos (P.hasSign_stdFrame p) hB)]
    exact P'.hasSign_of_det_pos hbase hB

end Canon.SignedSubmanifold
