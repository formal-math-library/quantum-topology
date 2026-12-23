/-
The standard four-holed sphere as an oriented surface with a marked point on each circle.
-/
import Canon.Surface.LegoGraph
import Canon.Lemmas.Surface.PantsModel
import Canon.Lemmas.Surface.HalfTwistModel

/-!
# The standard four-holed sphere

The disc of radius `4` with holes of radius `1/2` about `-2`, `0` and `2` is a circle domain.
With the lowest point of each circle marked it is an e-surface, and at interior points the lift
of the plane to it preserves orientation.
-/

open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace Surface.FusionWitness

/-- The circles of the standard four-holed sphere. -/
def sphere4 : CircleDomain 4 where
  centre := ![0, -2, 0, 2]
  radius := ![4, 1 / 2, 1 / 2, 1 / 2]
  side := ![1, -1, -1, -1]
  radius_pos k := by fin_cases k <;> simp
  side_eq k := by fin_cases k <;> simp
  separated k j hkj z hz := by
    have h1 := norm_add_le (z - 2) (2 : ℂ)
    have h2 := norm_add_le (z + 2) (-2 : ℂ)
    have h3 := norm_sub_norm_le z (2 : ℂ)
    have h4 := norm_sub_norm_le z (-2 : ℂ)
    have h5 : ‖(4 : ℂ)‖ ≤ ‖z + 2‖ + ‖z - 2‖ := by
      have h := norm_sub_le (z + 2) (z - 2)
      rwa [show z + 2 - (z - 2) = (4 : ℂ) by ring] at h
    have h6 := norm_sub_norm_le (2 : ℂ) z
    have h7 := norm_sub_norm_le (-2 : ℂ) z
    rw [norm_sub_rev] at h6
    rw [norm_sub_rev] at h7
    simp only [sub_neg_eq_add, norm_neg, sub_add_cancel, add_neg_cancel_right,
      Complex.norm_ofNat] at h1 h2 h3 h4 h5 h6 h7
    fin_cases k <;> fin_cases j <;> (try exact absurd rfl hkj) <;>
      simp at hz ⊢ <;> nlinarith [norm_nonneg z, norm_nonneg (z - 2), norm_nonneg (z + 2)]

/-- The four-holed sphere. -/
abbrev Sphere4 : Type := sphere4.carrier

/-- The interior in terms of the three distances. -/
theorem mem_openHoledDisc_iff {z : ℂ} :
    z ∈ Planar.openHoledDisc 4 Planar.fourHoles ↔
      ‖z‖ < 4 ∧ 1 / 2 < ‖z + 2‖ ∧ 1 / 2 < ‖z‖ ∧ 1 / 2 < ‖z - 2‖ := by
  simp [Planar.openHoledDisc, Planar.fourHoles, dist_eq_norm]

theorem carrier_eq : sphere4.carrier = Planar.holedDisc 4 Planar.fourHoles := by
  ext z
  simp only [CircleDomain.carrier, CircleDomain.defining, sphere4, Planar.holedDisc,
    Planar.fourHoles, mem_ofPred_eq, Fin.forall_fin_succ, Finset.mem_insert,
    Finset.mem_singleton, mem_sdiff, mem_closedBall, mem_iUnion, exists_prop,
    mem_ball, dist_eq_norm]
  simp [sq_le_sq₀, norm_nonneg]
  intro _
  rw [← inv_pow, sq_le_sq₀ (by norm_num) (norm_nonneg _), sq_le_sq₀ (by norm_num) (norm_nonneg _),
    sq_le_sq₀ (by norm_num) (norm_nonneg _)]

theorem inner_eq : sphere4.inner = Planar.openHoledDisc 4 Planar.fourHoles := by
  ext z
  simp only [CircleDomain.inner, CircleDomain.defining, sphere4, Planar.openHoledDisc,
    Planar.fourHoles, mem_ofPred_eq, Fin.forall_fin_succ, Finset.mem_insert,
    Finset.mem_singleton, mem_sdiff, mem_ball, mem_iUnion, exists_prop,
    mem_closedBall, dist_eq_norm]
  simp [sq_lt_sq₀, norm_nonneg]
  intro _
  rw [← inv_pow, sq_lt_sq₀ (by norm_num) (norm_nonneg _), sq_lt_sq₀ (by norm_num) (norm_nonneg _),
    sq_lt_sq₀ (by norm_num) (norm_nonneg _)]

theorem circles_eq : Planar.circles 4 Planar.fourHoles =
    range fun k => sphere (sphere4.centre k) (sphere4.radius k) := by
  ext C
  simp [Planar.circles, Planar.fourHoles, sphere4, Fin.exists_fin_succ, eq_comm]

/-- The lowest points of the circles, in the order of the circles. -/
def vertex : Fin 4 → ℂ :=
  ![-4 * Complex.I, -2 - Complex.I / 2, -Complex.I / 2, 2 - Complex.I / 2]

theorem vertices_eq : Planar.vertices 4 Planar.fourHoles = range vertex := by
  ext z
  simp [Planar.vertices, Planar.fourHoles, vertex, eq_comm, neg_div]
  tauto

theorem vertex_mem_sphere (k : Fin 4) :
    vertex k ∈ sphere (sphere4.centre k) (sphere4.radius k) := by
  fin_cases k <;> simp [vertex, sphere4, mem_sphere_iff_norm, neg_div]
  rw [show (-2 - Complex.I / 2 + 2 : ℂ) = -(Complex.I / 2) by ring]
  simp

theorem vertex_mem_carrier (k : Fin 4) : vertex k ∈ sphere4.carrier :=
  sphere4.sphere_subset_carrier k (vertex_mem_sphere k)

/-- A map of the plane onto the four-holed sphere which is the identity on it. -/
def lift (z : ℂ) : Sphere4 :=
  open Classical in
  if h : z ∈ sphere4.carrier then ⟨z, h⟩ else ⟨vertex 0, vertex_mem_carrier 0⟩

theorem val_lift {z : ℂ} (hz : z ∈ sphere4.carrier) : (lift z : ℂ) = z := by
  simp [lift, hz]

theorem lift_val (p : Sphere4) : lift p = p :=
  Subtype.ext (val_lift p.2)

theorem lift_image {A : Set ℂ} (hA : A ⊆ sphere4.carrier) :
    lift '' A = Subtype.val ⁻¹' A := by
  ext p
  refine ⟨?_, fun hp => ⟨p, hp, lift_val p⟩⟩
  rintro ⟨z, hz, rfl⟩
  rwa [mem_preimage, val_lift (hA hz)]

theorem injOn_lift : InjOn lift sphere4.carrier := fun z hz w hw h => by
  rw [← val_lift hz, ← val_lift hw, h]

theorem continuousOn_lift : ContinuousOn lift sphere4.carrier :=
  Topology.IsInducing.subtypeVal.continuousOn_iff.2
    (continuousOn_id.congr fun _ hz => val_lift hz)

theorem boundary_eq :
    (𝓡∂ 2).boundary Sphere4 = Subtype.val ⁻¹' (sphere4.carrier \ sphere4.inner) :=
  sphere4.boundary_eq

theorem existsUnique_vertex (p : Sphere4) (hp : p ∈ (𝓡∂ 2).boundary Sphere4) :
    ∃! q : Sphere4, q ∈ Subtype.val ⁻¹' Planar.vertices 4 Planar.fourHoles ∧
      q ∈ connectedComponentIn ((𝓡∂ 2).boundary Sphere4) p := by
  obtain ⟨k, hk⟩ := sphere4.mem_boundary.1 hp
  rw [sphere4.connectedComponentIn_boundary hk]
  refine ⟨⟨vertex k, vertex_mem_carrier k⟩,
    ⟨by rw [mem_preimage, vertices_eq]; exact mem_range_self k, vertex_mem_sphere k⟩, ?_⟩
  rintro ⟨q, _⟩ ⟨hq, hs⟩
  rw [mem_preimage, vertices_eq] at hq
  obtain ⟨j, rfl : vertex j = q⟩ := hq
  refine Subtype.ext (congrArg vertex ?_)
  by_contra hjk
  exact (sphere4.defining_pos_of_ne (Ne.symm hjk) (mem_sphere_iff_norm.1 hs)).ne'
    (sphere4.defining_eq_zero_iff.2 (mem_sphere_iff_norm.1 (vertex_mem_sphere j)))

/-- The four-holed sphere with the lowest point of each circle marked. -/
def eSurface : ESurface (𝓡∂ 2) Sphere4 where
  orientation := sphere4.orientation
  finrank_eq_two := finrank_euclideanSpace_fin
  t2Space := inferInstance
  compactSpace := sphere4.compactSpace (by simp [sphere4])
  markedPoints := Subtype.val ⁻¹' Planar.vertices 4 Planar.fourHoles
  markedPoints_subset p hp := by
    rw [mem_preimage, vertices_eq] at hp
    obtain ⟨k, hk⟩ := hp
    exact sphere4.mem_boundary.2 ⟨k, hk ▸ vertex_mem_sphere k⟩
  existsUnique_markedPoint := existsUnique_vertex

/-- The lift preserves orientation at interior points. -/
theorem preservesOrientationAt_lift {z : ℂ} (hz : z ∈ sphere4.inner) :
    PreservesOrientationAt eSurface.orientation lift z := by
  set p := lift z with hp
  have hpz : (p : ℂ) = z := val_lift (sphere4.inner_subset_carrier hz)
  have hpi : (p : ℂ) ∈ sphere4.inner := hpz ▸ hz
  let L : TangentSpace (𝓡∂ 2) p ≃ₗ[ℝ] ℂ := LinearEquiv.ofBijective
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (Subtype.val : Sphere4 → ℂ) p).toLinearMap
    (sphere4.bijective_mfderiv_val p)
  refine ⟨L.symm, ?_, ?_⟩
  · change _ = sphere4.orientation.toFun p
    rw [CircleDomain.orientation, Manifold.Orientation.comap_toFun]
    simp only [CircleDomain.planeOrientation, Manifold.Orientation.ofModel, L,
      _root_.Orientation.map, _root_.Orientation.reindex]
    rfl
  · have hU : sphere4.inner ∩ ball z 1 ∈ 𝓝 z :=
      (sphere4.isOpen_inner.inter isOpen_ball).mem_nhds ⟨hz, mem_ball_self one_pos⟩
    have hchart : ∀ w ∈ sphere4.inner ∩ ball z 1, extChartAt (𝓡∂ 2) p (lift w) =
        CircleDomain.planeEquiv (w + (1 - z)) := by
      intro w hw
      have hwv := val_lift (sphere4.inner_subset_carrier hw.1)
      rw [sphere4.interior_chart p hpi (lift w) (by rw [hwv, hpz]; exact hw.2)
        (by rw [hwv]; exact hw.1), hwv, hpz]
    have hL : ∀ u, L u = CircleDomain.planeEquiv.symm u := by
      intro u
      have hval := (sphere4.contMDiff_val.mdifferentiable (by simp)) p
      have hd : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (Subtype.val : Sphere4 → ℂ) p =
          (CircleDomain.planeEquiv.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) := by
        rw [hval.mfderiv]
        have hc : extChartAt (𝓡∂ 2) p p = CircleDomain.planeEquiv (1 : ℂ) := by
          have h := hchart z ⟨hz, mem_ball_self one_pos⟩
          rwa [add_sub_cancel, ← hp] at h
        have hnhds : {v : EuclideanSpace ℝ (Fin 2) |
            CircleDomain.planeEquiv.symm v - (1 - z) ∈ sphere4.inner ∩ ball z 1} ∈
              𝓝 (extChartAt (𝓡∂ 2) p p) := by
          refine (CircleDomain.planeEquiv.symm.continuous.sub continuous_const).continuousAt ?_
          rw [hc]; simpa using hU
        have hev : writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, ℂ) p (Subtype.val : Sphere4 → ℂ)
            =ᶠ[𝓝 (extChartAt (𝓡∂ 2) p p)] fun v => CircleDomain.planeEquiv.symm v - (1 - z) := by
          filter_upwards [hnhds] with v hv
          set w := CircleDomain.planeEquiv.symm v - (1 - z) with hw
          have hwv := val_lift (sphere4.inner_subset_carrier hv.1)
          have hsrc : lift w ∈ (extChartAt (𝓡∂ 2) p).source := by
            rw [extChartAt_source]
            change (lift w : ℂ) ∈ (sphere4.charts p).toFlat.source
            rw [CircleDomain.charts, dif_pos hpi]
            exact ⟨trivial, by rw [hwv]; exact hv.1, by rw [hwv, hpz]; exact hv.2⟩
          have hv' : extChartAt (𝓡∂ 2) p (lift w) = v := by
            rw [hchart w hv, hw, sub_add_cancel, ContinuousLinearEquiv.apply_symm_apply]
          have := (extChartAt (𝓡∂ 2) p).left_inv hsrc
          rw [hv'] at this
          simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
            PartialEquiv.refl_coe, id_eq, this]
          exact hwv
        have hint : range (𝓡∂ 2) ∈ 𝓝 (extChartAt (𝓡∂ 2) p p) := by
          rw [range_modelWithCornersEuclideanHalfSpace]
          refine Filter.mem_of_superset ((isOpen_lt continuous_const
            (PiLp.continuous_apply 2 _ 0)).mem_nhds ?_) fun v (hv : 0 < v 0) => hv.le
          rw [mem_ofPred_eq, hc, CircleDomain.planeEquiv_zero, Complex.one_re]
          exact one_pos
        rw [fderivWithin_of_mem_nhds hint, hev.fderiv_eq]
        exact ((CircleDomain.planeEquiv.symm.hasFDerivAt).sub_const (1 - z)).fderiv
      exact congrArg (fun f => f u) hd
    refine (isOrientationPreservingAt_add_right (1 - z) z).congr ?_
    filter_upwards [hU] with w hw
    change w + (1 - z) = L (extChartAt (𝓡∂ 2) p (lift w))
    rw [hchart w hw]
    exact ((hL _).trans (ContinuousLinearEquiv.symm_apply_apply _ _)).symm

/-- Each circle lifts to a boundary circle. -/
theorem isBoundaryCircle_lift {C : Set ℂ} (hC : C ∈ Planar.circles 4 Planar.fourHoles) :
    IsBoundaryCircle (𝓡∂ 2) (lift '' C : Set Sphere4) := by
  rw [circles_eq] at hC
  obtain ⟨k, rfl⟩ := hC
  rw [lift_image (sphere4.sphere_subset_carrier k)]
  let p : Sphere4 := ⟨vertex k, vertex_mem_carrier k⟩
  refine ⟨p, sphere4.mem_boundary.2 ⟨k, vertex_mem_sphere k⟩, ?_⟩
  exact (sphere4.connectedComponentIn_boundary (x := p) (vertex_mem_sphere k)).symm

end Surface.FusionWitness
