/-
Tests for the volume form of the boundary.
-/
import Canon.Published.Manifold.BoundaryForm
import Canon.Geometry.Manifold.Euclidean.Boundary.Induced
import Canon.Lemmas.Manifold.HalfPlaneEdge
import Canon.Lemmas.Manifold.PointsInto
import Canon.Manifold.Models.ClosedBallOutward
import Canon.Manifold.Models.SphereInclusion
import Canon.Manifold.Orientation.Sphere
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Tests for the volume form of the boundary

Properties, for a manifold `W` modelled on a closed half-space:

* the contraction with a vector tangent to the boundary vanishes on the boundary, and two outward
  fields give volume forms that differ by a positive function;
* the orientation of the boundary form is the boundary orientation, outward normal first, in the
  sense of `Manifold.FormOrientation.IsInducedOnBoundary`.

Examples:

* the edge `t ↦ (0, t)` of the half-plane `{x₁ ≥ 0}`: for `dx₁ ∧ dx₂` and the field `(a, b)` with
  `a < 0` the form of the edge is `a dx₂`, so the edge is oriented downwards; fields `(a, b)` with
  `a ≥ 0` are not outward;
* the end point `0` of the half-line `[0, ∞)`, of sign `-1`; an interior point of the half-line is
  not its boundary;
* the unit sphere in the closed unit ball: the standard volume form of the ball and the radial
  field give the volume form `Manifold.sphereForm` of the sphere.
-/

namespace Published.Manifold

open _root_.Manifold Module Set
open scoped _root_.Manifold ContDiff Topology

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] {n : ℕ}

/-- The contraction with a vector tangent to the boundary vanishes on the boundary. -/
theorem boundaryFormAt_mfderiv (hE : finrank ℝ E = n) (j : M → W) (x : M)
    (a : TangentSpace J (j x) [⋀^Fin (n + 1)]→ₗ[ℝ] ℝ) (u : TangentSpace I x) :
    boundaryFormAt I j x a (mfderiv I J j x u) = 0 := by
  ext w
  let b : E [⋀^Fin (n + 1)]→ₗ[ℝ] ℝ := AlternatingMap.compLinearMap a (mfderiv I J j x).toLinearMap
  have hb : b (Matrix.vecCons u w) = 0 := by
    refine b.map_linearDependent _ fun h => ?_
    have := h.fintype_card_le_finrank
    simp [hE] at this
  refine Eq.trans ?_ hb
  exact congrArg a (funext (Fin.cases rfl fun _ => rfl))

end General

section HalfSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] {j : M → W}

/-- In the chart at a boundary point, an outward field has negative coordinate `0`. -/
theorem IsOutwardField.apply_zero_neg {ν : ∀ x, TangentSpace (𝓡∂ (n + 1)) (j x)}
    (hν : IsOutwardField I (𝓡∂ (n + 1)) j ν) (x : M) :
    @id (EuclideanSpace ℝ (Fin (n + 1))) (ν x) 0 < 0 :=
  ((pointsOutOf_halfSpace_iff (j x) _).1 (hν.2 x)).2

variable [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- In the chart at a boundary point, the vectors with vanishing coordinate `0` are the images of
the tangent vectors of the boundary. -/
theorem exists_mfderiv_eq (hj : IsBoundaryInclusion I (𝓡∂ (n + 1)) j) (x : M)
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v 0 = 0) :
    ∃ u : TangentSpace I x, mfderiv I (𝓡∂ (n + 1)) j x u = v := by
  let L : E →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := (mfderiv I (𝓡∂ (n + 1)) j x).toLinearMap
  let p : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).toLinearMap
  have hx : (𝓡∂ (n + 1)).IsBoundaryPoint (j x) := hj.2.2.2.1.le (mem_range_self x)
  have hle : LinearMap.range L ≤ LinearMap.ker p := by
    rintro _ ⟨u, rfl⟩
    exact (mem_boundaryTangentSpace_iff hx _).1 (hj.mfderiv_mem_boundaryTangentSpace x u)
  have hE : finrank ℝ E = n := Nat.succ_injective (hj.2.2.2.2.trans (by simp))
  have hp : Function.Surjective p := fun c => ⟨EuclideanSpace.single 0 c, by simp [p]⟩
  have hker : finrank ℝ (LinearMap.ker p) = n := by
    have h := p.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hp, finrank_top, finrank_self, finrank_euclideanSpace_fin] at h
    omega
  have heq : LinearMap.range L = LinearMap.ker p :=
    Submodule.eq_of_le_of_finrank_eq hle ((LinearMap.finrank_range_of_inj (f := L)
      (hj.2.2.1 x)).trans (hE.trans hker.symm))
  have hmem : v ∈ LinearMap.range L := heq ▸ hv
  exact hmem

variable [FiniteDimensional ℝ E]

/-- Another outward vector multiplies the form of the boundary by a number, the quotient of the
coordinates transverse to the boundary. -/
theorem boundaryFormAt_eq_smul (hj : IsBoundaryInclusion I (𝓡∂ (n + 1)) j) (x : M)
    (a : TangentSpace (𝓡∂ (n + 1)) (j x) [⋀^Fin (n + 1)]→ₗ[ℝ] ℝ)
    {v v' : EuclideanSpace ℝ (Fin (n + 1))} (hv : v 0 ≠ 0) :
    boundaryFormAt I j x a v' = (v' 0 / v 0) • boundaryFormAt I j x a v := by
  have hE : finrank ℝ E = n := Nat.succ_injective (hj.2.2.2.2.trans (by simp))
  obtain ⟨u, hu⟩ := exists_mfderiv_eq hj x (v := v' - (v' 0 / v 0) • v) (by simp [hv])
  have h := boundaryFormAt_mfderiv hE j x a u
  rw [hu] at h
  ext w
  have hw := DFunLike.congr_fun h w
  let b : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1)]→ₗ[ℝ] ℝ := a
  let t : Fin n → EuclideanSpace ℝ (Fin (n + 1)) := fun i => mfderiv I (𝓡∂ (n + 1)) j x (w i)
  change b (Matrix.vecCons (v' - (v' 0 / v 0) • v) t) = 0 at hw
  change b (Matrix.vecCons v' t) = (v' 0 / v 0) * b (Matrix.vecCons v t)
  rw [← sub_add_cancel v' ((v' 0 / v 0) • v), AlternatingMap.map_vecCons_add, hw, zero_add,
    AlternatingMap.map_vecCons_smul]
  simp

/-- Two outward fields give volume forms of the boundary that define the same orientation. -/
theorem sameRay_boundaryForm (hj : IsBoundaryInclusion I (𝓡∂ (n + 1)) j)
    (α : VolumeForm (𝓡∂ (n + 1)) W (n + 1)) {ν ν' : ∀ x, TangentSpace (𝓡∂ (n + 1)) (j x)}
    (hν : IsOutwardField I (𝓡∂ (n + 1)) j ν) (hν' : IsOutwardField I (𝓡∂ (n + 1)) j ν') (x : M) :
    SameRay ℝ ((boundaryForm hj α hν).toFun x) ((boundaryForm hj α hν').toFun x) := by
  have h := boundaryFormAt_eq_smul hj x (α.toFun (j x)) (v := ν x) (v' := ν' x)
    (hν.apply_zero_neg x).ne
  change SameRay ℝ (boundaryFormAt I j x (α.toFun (j x)) (ν x))
    (boundaryFormAt I j x (α.toFun (j x)) (ν' x))
  rw [h]
  exact SameRay.sameRay_pos_smul_right _
    (div_pos_of_neg_of_neg (hν'.apply_zero_neg x) (hν.apply_zero_neg x))

/-- The orientation defined by the volume form of the boundary is the boundary orientation,
outward normal first. -/
theorem isInducedOnBoundary_boundaryForm (hj : IsBoundaryInclusion I (𝓡∂ (n + 1)) j)
    (α : VolumeForm (𝓡∂ (n + 1)) W (n + 1)) {ν : ∀ x, TangentSpace (𝓡∂ (n + 1)) (j x)}
    (hν : IsOutwardField I (𝓡∂ (n + 1)) j ν) :
    FormOrientation.IsInducedOnBoundary (n := n + 1) (I := I) j (Quotient.mk _ α)
      (Quotient.mk _ (boundaryForm hj α hν) : FormOrientation I M n) := by
  refine ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, α, boundaryForm hj α hν, rfl, rfl, fun x => ?_⟩
  refine ⟨(-EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 1))) 0 /
    @id (EuclideanSpace ℝ (Fin (n + 1))) (ν x) 0,
    div_pos_of_neg_of_neg (by simp) (hν.apply_zero_neg x), fun w => ?_⟩
  have h := DFunLike.congr_fun (boundaryFormAt_eq_smul hj x (α.toFun (j x)) (v := ν x)
    (v' := -EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) (hν.apply_zero_neg x).ne) w
  refine Eq.trans ?_ h
  exact congrArg (α.toFun (j x)) (funext (Fin.cases rfl fun _ => rfl))

end HalfSpace

section Edge

open _root_.Manifold.HalfPlaneEdge

/-- The line `t ↦ (0, t)` is the boundary of the half-plane `{x₁ ≥ 0}`. -/
theorem isBoundaryInclusion_edge : IsBoundaryInclusion (𝓡 1) (𝓡∂ 2) edge :=
  ⟨contMDiff_edge, isEmbedding_edge, fun t => by rw [mfderiv_edge]; exact injective_edgeLinear,
    range_edge, by simp⟩

/-- The constant field `(a, b)` along the edge of the half-plane `{x₁ ≥ 0}` is outward exactly when
`a < 0`. -/
theorem isOutwardField_edge_iff (a b : ℝ) :
    IsOutwardField (𝓡 1) (𝓡∂ 2) edge (fun _ => (!₂[a, b] : EuclideanSpace ℝ (Fin 2))) ↔ a < 0 := by
  refine ⟨fun h => h.apply_zero_neg 0, fun ha => ⟨fun t => ?_, fun t => ?_⟩⟩
  · refine Bundle.contMDiffAt_totalSpace.2 ⟨contMDiff_edge t, ?_⟩
    refine (contMDiffAt_const (c := (!₂[a, b] : EuclideanSpace ℝ (Fin 2)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)
    exact tangentCoordChange_model (𝓡∂ 2) (edge s) (edge s) _
  · exact (pointsOutOf_halfSpace_iff (edge t) _).2
      ⟨range_edge.le (mem_range_self t), by simpa using ha⟩

/-- The contraction of the area form `dx₁ ∧ dx₂` of the half-plane `{x₁ ≥ 0}` with a vector `v` is
`v₁ dx₂` on the edge. -/
theorem boundaryFormAt_edge_apply (t : EuclideanSpace ℝ (Fin 1)) (v : EuclideanSpace ℝ (Fin 2))
    (w : Fin 1 → EuclideanSpace ℝ (Fin 1)) :
    boundaryFormAt (J := 𝓡∂ 2) (𝓡 1) edge t planeForm v w = v 0 * w 0 0 := by
  refine (planeForm_apply _).trans ?_
  have h : (mfderiv (𝓡 1) (𝓡∂ 2) edge t (w 0) : EuclideanSpace ℝ (Fin 2)) = edgeLinear (w 0) :=
    DFunLike.congr_fun (mfderiv_edge t) (w 0)
  change v 0 * @id (EuclideanSpace ℝ (Fin 2)) (mfderiv (𝓡 1) (𝓡∂ 2) edge t (w 0)) 1 -
    @id (EuclideanSpace ℝ (Fin 2)) (mfderiv (𝓡 1) (𝓡∂ 2) edge t (w 0)) 0 * v 1 = v 0 * w 0 0
  rw [h]
  simp [edgeLinear_apply_zero, edgeLinear_apply_one]

/-- For the area form `dx₁ ∧ dx₂` of the half-plane `{x₁ ≥ 0}` and the outward field `(a, b)`, the
volume form of the edge is `a dx₂`. -/
theorem boundaryForm_edge_apply (a b : ℝ) (ha : a < 0) (t : EuclideanSpace ℝ (Fin 1))
    (w : Fin 1 → EuclideanSpace ℝ (Fin 1)) :
    (boundaryForm isBoundaryInclusion_edge (halfPlaneForm 1 one_ne_zero)
      ((isOutwardField_edge_iff a b).2 ha)).toFun t w = a * w 0 0 :=
  (one_mul _).trans (boundaryFormAt_edge_apply t !₂[a, b] w)

/-- A point `p` of the half-line `[0, ∞)` is its boundary exactly when it is the end point `0`. -/
theorem isBoundaryInclusion_point_iff (p : EuclideanHalfSpace 1) :
    IsBoundaryInclusion (𝓡 0) (𝓡∂ 1) (fun _ : EuclideanSpace ℝ (Fin 0) => p) ↔ p = 0 := by
  have hr : range (fun _ : EuclideanSpace ℝ (Fin 0) => p) = {p} := range_const
  constructor
  · intro h
    have h' := h.2.2.2.1
    rw [boundary_halfLine, hr] at h'
    exact singleton_eq_singleton_iff.1 h'
  · rintro rfl
    exact ⟨contMDiff_const, Function.LeftInverse.isEmbedding (f := fun _ => 0)
      (fun _ => Subsingleton.elim _ _) continuous_const continuous_const,
      fun _ _ _ _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _,
      by rw [boundary_halfLine, hr], by simp⟩

/-- One end point of the interval `[0, 1]` is not its boundary. -/
theorem not_isBoundaryInclusion_zero_Icc :
    ¬ IsBoundaryInclusion (𝓡 0) (𝓡∂ 1) fun _ : EuclideanSpace ℝ (Fin 0) => (0 : Icc (0 : ℝ) 1) := by
  intro h
  have h' := h.2.2.2.1
  rw [boundary_Icc, range_const] at h'
  have h1 : (⊤ : Icc (0 : ℝ) 1) ∈ ({0} : Set (Icc (0 : ℝ) 1)) := h'.ge (by simp)
  exact one_ne_zero (congrArg Subtype.val h1)

/-- The constant field `c`, `c < 0`, at the end point of the half-line `[0, ∞)` is outward. -/
theorem isOutwardField_endPoint {c : ℝ} (hc : c < 0) :
    IsOutwardField (𝓡 0) (𝓡∂ 1) (fun _ : EuclideanSpace ℝ (Fin 0) => (0 : EuclideanHalfSpace 1))
      fun _ => (!₂[c] : EuclideanSpace ℝ (Fin 1)) :=
  ⟨contMDiff_const, fun _ => (pointsOutOf_halfSpace_iff (0 : EuclideanHalfSpace 1) _).2
    ⟨boundary_halfLine.ge rfl, by simpa using hc⟩⟩

/-- For the length form `dx` of the half-line `[0, ∞)` the volume form of the end point `0` is a
negative number: the end point has the sign `-1`. -/
theorem boundaryForm_endPoint_apply {c : ℝ} (hc : c < 0) (t : EuclideanSpace ℝ (Fin 0))
    (w : Fin 0 → EuclideanSpace ℝ (Fin 0)) :
    (boundaryForm ((isBoundaryInclusion_point_iff 0).2 rfl) (halfLineForm 1 one_ne_zero)
      (isOutwardField_endPoint hc)).toFun t w = c :=
  (halfLineForm_apply 1 one_ne_zero 0 _).trans (one_mul c)

end Edge

section Ball

variable (n : ℕ)

/-- The standard volume form of `ℝⁿ`, the determinant in the standard basis. -/
noncomputable def standardForm : VolumeForm (𝓡 n) (EuclideanSpace ℝ (Fin n)) n where
  toFun _ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
  finrank_eq := finrank_euclideanSpace_fin
  ne_zero _ := Basis.det_ne_zero _
  contMDiffOn_coord x₀ v := by
    refine (contMDiffOn_const (c := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det v)).congr
      fun x _ => ?_
    simp only [HalfPlaneEdge.tangentCoordChange_model]
    rfl

/-- The standard volume form of the closed unit ball of `ℝⁿ⁺¹`. -/
noncomputable def ballForm : VolumeForm (𝓡∂ (n + 1)) (ClosedBall (n + 1)) (n + 1) where
  toFun p := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det.compLinearMap
    (mvfderiv (𝓡∂ (n + 1)) ClosedBall.val p).toLinearMap
  finrank_eq := finrank_euclideanSpace_fin
  ne_zero p h := Basis.det_ne_zero (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
    (AlternatingMap.compLinearMap_injective _ (ClosedBall.bijective_mfderiv_val p).2
      (h.trans (AlternatingMap.zero_compLinearMap _).symm))
  contMDiffOn_coord x₀ v x hx := by
    have h := contMDiffAt_volumeForm_apply (standardForm (n + 1))
      (ClosedBall.contMDiff_val (n := n + 1)).contMDiffAt (x₁ := x)
      (U := fun i x => mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) ClosedBall.val x
        (tangentCoordChange (𝓡∂ (n + 1)) x₀ x x (v i))) fun i =>
        ((ClosedBall.contMDiff_val.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt.comp x
          ((contMDiffOn_tangentCoordChange_const x₀ (v i)).contMDiffAt
            ((chartAt _ x₀).open_source.mem_nhds hx)))
    exact h.contMDiffWithinAt

/-- The differential of the inclusion of the closed ball into `ℝⁿ⁺¹` is invertible. -/
theorem isInvertible_mfderiv_val (p : ClosedBall (n + 1)) :
    (mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) ClosedBall.val p).IsInvertible := by
  let L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) ClosedBall.val p
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap
    (ClosedBall.bijective_mfderiv_val p)).toContinuousLinearEquiv, by ext; rfl⟩

/-- The radial vector field of the closed ball is smooth. -/
theorem contMDiff_outward : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
    fun p => (⟨p, ClosedBall.outward p⟩ : TangentBundle (𝓡∂ (n + 1)) (ClosedBall (n + 1))) := by
  have h := ContMDiff.mpullback_vectorField (I := 𝓡∂ (n + 1)) (I' := 𝓡 (n + 1)) (m := ∞) (n := ∞)
    (f := ClosedBall.val (n := n + 1)) (V := fun y => y)
    (contMDiff_vectorSpace_iff_contDiff.2 contDiff_id) ClosedBall.contMDiff_val
    (isInvertible_mfderiv_val n) (by simp)
  have hV : ∀ p : ClosedBall (n + 1), VectorField.mpullback (𝓡∂ (n + 1)) (𝓡 (n + 1))
      (ClosedBall.val (n := n + 1)) (fun y => y) p = ClosedBall.outward p := fun p =>
    ((isInvertible_mfderiv_val n p).inverse_apply_eq).2 (ClosedBall.mvfderiv_val_outward p).symm
  exact h.congr fun p => congrArg _ (hV p).symm

/-- The unit sphere is the boundary of the closed unit ball. -/
theorem isBoundaryInclusion_sphere :
    IsBoundaryInclusion (𝓡 n) (𝓡∂ (n + 1)) (ClosedBall.sphereInclusion n) := by
  refine ⟨ClosedBall.contMDiff_sphereInclusion n, ClosedBall.isEmbedding_sphereInclusion n,
    fun x u v h => ?_, ClosedBall.range_sphereInclusion n, by simp⟩
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  refine injective_mvfderiv_subtypeVal_sphere x ?_
  rw [← ClosedBall.mvfderiv_val_mfderiv_sphereInclusion, h,
    ClosedBall.mvfderiv_val_mfderiv_sphereInclusion]

/-- The radial field along the unit sphere points out of the closed unit ball. -/
theorem isOutwardField_radial :
    IsOutwardField (𝓡 n) (𝓡∂ (n + 1)) (ClosedBall.sphereInclusion n) fun x =>
      ClosedBall.outward (ClosedBall.sphereInclusion n x) := by
  refine ⟨(contMDiff_outward n).comp (ClosedBall.contMDiff_sphereInclusion n), fun x => ?_⟩
  have hx : ‖(ClosedBall.sphereInclusion n x).val‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  refine (pointsOutOf_halfSpace_iff _ _).2 ⟨(ClosedBall.isBoundaryPoint_iff _).2 hx, ?_⟩
  obtain ⟨c, hc, h⟩ := ClosedBall.exists_pos_mul_apply_zero_eq hx
  have h' := h (ClosedBall.outward (ClosedBall.sphereInclusion n x))
  rw [ClosedBall.mvfderiv_val_outward, real_inner_self_eq_norm_sq, hx] at h'
  exact neg_of_mul_neg_right (h'.trans_lt (by norm_num)) hc.le

/-- The standard volume form of the closed unit ball and the radial field give the standard volume
form of the unit sphere. -/
theorem boundaryForm_sphere_apply (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (w : Fin n → TangentSpace (𝓡 n) x) :
    (boundaryForm (isBoundaryInclusion_sphere n) (ballForm n) (isOutwardField_radial n)).toFun x w =
      sphereForm n x fun i => w (finCongr finrank_euclideanSpace_fin i) := by
  refine congrArg (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (funext fun k => ?_)
  refine Fin.cases (ClosedBall.mvfderiv_val_outward _) (fun i => ?_) k
  exact ClosedBall.mvfderiv_val_mfderiv_sphereInclusion n x (w i)

end Ball

end Published.Manifold
