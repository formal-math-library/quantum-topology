import Canon.Other.Proofs.Lemmas.Knot.IsotopyExtension
import Canon.Other.Proofs.Lemmas.Manifold.GreatCircle.Symmetry
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Sphere
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StarCube
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.PlaneMaps

/-!
# The unit ball turned to a half space

A rotation of the three-sphere takes the unit ball of space to the half space `x₁ < 0`, the origin
to `(0, -1, 0)` and the plane `x₂ = 0` to itself. A compact set of graphs off the point that goes
to infinity is moved so by an ambient isotopy. Straightened near the origin by a small motion, the
map doubles vectors there, and it takes vertical segments of the plane to curves in the plane.

## Main definitions

* `Canon.Skein.BallHalfSpace.halfSpaceMap`: the rotation in the coordinates of space.

## Main results

* `Canon.Skein.BallHalfSpace.exists_ambientIsotopy_halfSpaceMap`
* `Canon.Skein.BallHalfSpace.exists_straightening`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace Canon.Skein.BallHalfSpace

open StarCube (inversionBall denom turn)
open RibbonTangle (planeCross)

/-- The space of the coordinates. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The rotation of the sphere that takes the unit ball to the half space `x₁ < 0`, in the
coordinates of space. -/
def halfSpaceMap (u : Space) : Space := turn (Real.pi / 2) (inversionBall u)

/-- The coordinates of the rotated point. -/
lemma halfSpaceMap_apply (u : Space) :
    halfSpaceMap u 0 = 2 * u 0 / denom u ∧
      halfSpaceMap u 1 = (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - 1) / denom u ∧
        halfSpaceMap u 2 = 2 * u 2 / denom u := by
  obtain ⟨h0, h1, h2⟩ := StarCube.inversionBall_apply u
  refine ⟨?_, ?_, ?_⟩ <;> simp [halfSpaceMap, StarCube.turn_apply, h0, h1, h2] <;> ring

/-- The map is smooth off its pole. -/
lemma contDiffAt_halfSpaceMap {u : Space} (h : denom u ≠ 0) : ContDiffAt ℝ ∞ halfSpaceMap u :=
  (turn _).contDiff.contDiffAt.comp u (StarCube.contDiffAt_inversionBall h)

/-- Where the denominator vanishes is the pole. -/
lemma denom_eq_zero_iff {u : Space} : denom u = 0 ↔ u = !₂[0, -1, 0] := by
  refine ⟨fun h => ?_, fun h => by simp [h, denom]⟩
  simp only [denom] at h
  ext i
  fin_cases i
  · simpa using show u 0 = 0 by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1 + 1), sq_nonneg (u 2)]
  · simpa using show u 1 = -1 by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1 + 1), sq_nonneg (u 2)]
  · simpa using show u 2 = 0 by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1 + 1), sq_nonneg (u 2)]

/-- The denominator is nowhere negative. -/
lemma denom_nonneg (u : Space) : 0 ≤ denom u := by
  simp only [denom]; positivity

/-- The rotation as an isometry. -/
def halfTurnIsometry : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (1 : Fin 4) 3)).trans
    (LinearIsometryEquiv.piLpCongrRight 2 fun i =>
      if i = 3 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

/-- The coordinates of a rotated vector. -/
lemma halfTurnIsometry_apply (v : EuclideanSpace ℝ (Fin 4)) :
    halfTurnIsometry v = !₂[v 0, v 3, v 2, -v 1] := by
  ext i
  fin_cases i <;> simp [halfTurnIsometry, Equiv.swap_apply_def]

/-- The rotation preserves orientation. -/
lemma isOrientationPreserving_halfTurn : IsOrientationPreserving (ManifoldOrientation.sphere 3)
    (ManifoldOrientation.sphere 3) (GreatCircle.sphereDiffeo halfTurnIsometry) := by
  intro x
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set Φ := GreatCircle.sphereDiffeo halfTurnIsometry
  refine preservesOrientationAt_sphere_of_linear
    (Φ.mfderivToContinuousLinearEquiv (by simp) x).bijective
    halfTurnIsometry.toLinearEquiv.toLinearMap ?_ rfl fun v => ?_
  · rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
      show LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          halfTurnIsometry.toLinearEquiv.toLinearMap =
        !![1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0] by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [LinearMap.toMatrix_apply, halfTurnIsometry_apply]]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  · have hι : ContMDiff (𝓡 3) (𝓡 4) 1
        (Subtype.val : SphereThree → EuclideanSpace ℝ (Fin 4)) := contMDiff_coe_sphere
    have h := mfderiv_comp x ((hι (Φ x)).mdifferentiableAt one_ne_zero)
      (Φ.mdifferentiable (by simp) x)
    have h' := mfderiv_comp x
      halfTurnIsometry.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
      ((hι x).mdifferentiableAt one_ne_zero)
    rw [(halfTurnIsometry.toContinuousLinearEquiv.hasFDerivAt
      (x := x.1)).hasMFDerivAt.mfderiv] at h'
    exact (DFunLike.congr_fun h v).symm.trans (DFunLike.congr_fun h' v)

/-- In space the rotation of the sphere is the map. -/
lemma ofSphereThree_halfTurn (p : Space) :
    ofSphereThree (GreatCircle.sphereDiffeo halfTurnIsometry (toSphereThree p)) =
      halfSpaceMap p := by
  have hL := (sqLength_add_one_pos p).ne'
  have hd : 1 + 2 * p 1 / (sqLength p + 1) = denom p / (sqLength p + 1) := by
    simp only [denom, sqLength] at hL ⊢
    field_simp
    ring
  obtain ⟨h0, h1, h2⟩ := halfSpaceMap_apply p
  ext i
  fin_cases i <;>
    simp [ofSphereThree, GreatCircle.coe_sphereDiffeo, halfTurnIsometry_apply, toSphereThree,
      SphereThree.mk', h0, h1, h2] <;>
    (rw [hd]; rcases eq_or_ne (denom p) 0 with h | h) <;>
    simp [h, sqLength] <;> field_simp

/-- A graph off the pole is moved by the rotation as by an ambient isotopy. -/
theorem exists_ambientIsotopy_halfSpaceMap {κ : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) Space) (hT : ∀ x ∈ T.image, denom x ≠ 0) :
    ∃ ψ : AmbientIsotopy, ∀ x ∈ T.image, ψ.toFun 1 =ᶠ[𝓝 x] halfSpaceMap := by
  set Φ := GreatCircle.sphereDiffeo halfTurnIsometry
  have hKc : IsPreconnected (toSphereThree '' T.image)ᶜ := by
    simpa using T.isPreconnected_compl_image_toSphereThree (ι := Fin 0) (k := Fin.elim0)
      (fun j => j.elim0) isCompact_empty (empty_subset _)
  have hN : ∀ x ∈ T.image, Φ (toSphereThree x) ≠ SphereThree.northPole := fun x hx e => by
    refine hT x hx ?_
    have h3 := congrArg (fun q : SphereThree => q.1 3) e
    have hL := (sqLength_add_one_pos x).ne'
    simp [Φ, GreatCircle.coe_sphereDiffeo, halfTurnIsometry_apply, toSphereThree,
      SphereThree.mk', SphereThree.northPole] at h3
    field_simp at h3
    simp only [denom, sqLength] at h3 ⊢
    linarith
  obtain ⟨ψ, hψ⟩ := AmbientIsotopy.exists_eventuallyEq_sphereHomeomorph Φ.toHomeomorph finite_empty
    T.isCompact_image hKc (empty_disjoint _) hN
    fun x _ => ⟨Φ.isLocalDiffeomorph x, isOrientationPreserving_halfTurn x⟩
  exact ⟨ψ, fun x hx => (hψ x hx).trans (Eventually.of_forall ofSphereThree_halfTurn)⟩

/-- The differential of the map along a vector of the plane at a point of the plane. -/
lemma fderiv_halfSpaceMap_apply {u : Space} (hu : u 2 = 0) (hd : denom u ≠ 0) {v : Space}
    (hv : v 2 = 0) :
    fderiv ℝ halfSpaceMap u v 0 =
        (2 * ((u 1 + 1) ^ 2 - u 0 ^ 2) * v 0 - 4 * u 0 * (u 1 + 1) * v 1) / denom u ^ 2 ∧
      fderiv ℝ halfSpaceMap u v 1 =
        (4 * u 0 * (u 1 + 1) * v 0 + 2 * ((u 1 + 1) ^ 2 - u 0 ^ 2) * v 1) / denom u ^ 2 ∧
      fderiv ℝ halfSpaceMap u v 2 = 0 := by
  have hl : HasDerivAt (fun r : ℝ => u + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have hf : HasDerivAt (fun r : ℝ => halfSpaceMap (u + r • v)) (fderiv ℝ halfSpaceMap u v) 0 :=
    ((contDiffAt_halfSpaceMap hd).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      hl (by simp)
  have hc : ∀ i : Fin 3, HasDerivAt (fun r : ℝ => u i + r * v i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (u i)
  have hD : HasDerivAt (fun r : ℝ => denom (u + r • v))
      (2 * u 0 * v 0 + 2 * (u 1 + 1) * v 1) 0 := by
    simpa [denom, hu, hv] using
      ((hc 0).fun_pow 2).fun_add (((hc 1).add_const (1 : ℝ)).fun_pow 2)
  have hne : denom (u + (0 : ℝ) • v) ≠ 0 := by simpa using hd
  have hS : HasDerivAt (fun r : ℝ => (u + r • v) 0 ^ 2 + (u + r • v) 1 ^ 2 + (u + r • v) 2 ^ 2 - 1)
      (2 * u 0 * v 0 + 2 * u 1 * v 1) 0 := by
    simpa [hu, hv] using (((hc 0).fun_pow 2).fun_add ((hc 1).fun_pow 2)).sub_const (1 : ℝ)
  have key : ∀ i : Fin 3, HasDerivAt (fun r : ℝ => halfSpaceMap (u + r • v) i)
      (fderiv ℝ halfSpaceMap u v i) 0 := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  simp only [fun r : ℝ => (halfSpaceMap_apply (u + r • v)).1] at k0
  simp only [fun r : ℝ => (halfSpaceMap_apply (u + r • v)).2.1] at k1
  simp only [fun r : ℝ => (halfSpaceMap_apply (u + r • v)).2.2] at k2
  refine ⟨?_, ?_, ?_⟩
  · rw [k0.unique ((((hc 0).const_mul 2).fun_div hD hne).congr_of_eventuallyEq
      (Eventually.of_forall fun r => by simp))]
    simp [denom, hu]
    ring
  · rw [k1.unique (hS.fun_div hD hne)]
    simp [denom, hu]
    ring
  · rw [k2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun r => by simp [hu, hv]))]

/-- On the plane the map keeps the plane and its orientation. -/
lemma halfSpaceMap_planar {u : Space} (hu : u 2 = 0) (hd : denom u ≠ 0) {v w : Space}
    (hv : v 2 = 0) (hw : w 2 = 0) :
    halfSpaceMap u 2 = 0 ∧ fderiv ℝ halfSpaceMap u v 2 = 0 ∧
      (0 < planeCross v w →
        0 < planeCross (fderiv ℝ halfSpaceMap u v) (fderiv ℝ halfSpaceMap u w)) := by
  obtain ⟨a0, a1, a2⟩ := fderiv_halfSpaceMap_apply hu hd hv
  obtain ⟨b0, b1, -⟩ := fderiv_halfSpaceMap_apply hu hd hw
  refine ⟨by rw [(halfSpaceMap_apply u).2.2, hu]; simp, a2, fun h => ?_⟩
  have hD : denom u ^ 2 = ((u 1 + 1) ^ 2 - u 0 ^ 2) ^ 2 + 4 * (u 0 * (u 1 + 1)) ^ 2 := by
    simp only [denom, hu]; ring
  have hpos : 0 < denom u := (denom_nonneg u).lt_of_ne' hd
  rw [planeCross, a0, a1, b0, b1, div_mul_div_comm, div_mul_div_comm, ← sub_div]
  refine div_pos ?_ (by positivity)
  have := mul_pos (mul_pos four_pos (pow_pos hpos 2)) h
  rw [planeCross, hD] at this
  linarith

/-- Linear maps near the doubling keep the orientation of the plane and raise upward vectors. -/
lemma planar_of_near_two {L : Space →L[ℝ] Space}
    (hL : ‖L - (2 : ℝ) • ContinuousLinearMap.id ℝ Space‖ ≤ 1 / 4)
    {v w : Space} (hv : v 2 = 0) (hw : w 2 = 0) :
    0 < L (EuclideanSpace.single 1 1) 1 ∧
      (0 < planeCross v w → 0 < planeCross (L v) (L w)) := by
  have he : ∀ (i j : Fin 3),
      |L (EuclideanSpace.single j 1) i - if i = j then 2 else 0| ≤ 1 / 4 := fun i j => by
    have h := (L - (2 : ℝ) • ContinuousLinearMap.id ℝ Space).le_opNorm (EuclideanSpace.single j 1)
    have h' := (PiLp.norm_apply_le ((L - (2 : ℝ) • ContinuousLinearMap.id ℝ Space)
      (EuclideanSpace.single j 1)) i).trans (h.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _)))
    simpa [Pi.single_apply] using h'
  have hlin : ∀ x : Space, x 2 = 0 → ∀ i, L x i =
      x 0 * L (EuclideanSpace.single 0 1) i + x 1 * L (EuclideanSpace.single 1 1) i := fun x hx i => by
    have : x = x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 := by
      ext k
      fin_cases k <;> simp [hx]
    conv_lhs => rw [this, map_add, map_smul, map_smul]
    simp
  have h00 := abs_le.1 (he 0 0)
  have h11 := abs_le.1 (he 1 1)
  have h01 := abs_le.1 (he 0 1)
  have h10 := abs_le.1 (he 1 0)
  simp only [↓reduceIte, sub_zero, one_ne_zero, zero_ne_one] at h00 h11 h01 h10
  refine ⟨by linarith [h11.1], fun h => ?_⟩
  unfold planeCross at h ⊢
  rw [hlin v hv, hlin v hv, hlin w hw, hlin w hw]
  have hdet : 0 < L (EuclideanSpace.single 0 1) 0 * L (EuclideanSpace.single 1 1) 1 -
      L (EuclideanSpace.single 1 1) 0 * L (EuclideanSpace.single 0 1) 1 := by nlinarith
  have := mul_pos hdet h
  linarith

/-- The image of the origin. -/
def centre : Space := !₂[0, -1, 0]

/-- The map at the origin: its value and the doubling. -/
lemma halfSpaceMap_origin :
    halfSpaceMap 0 = centre ∧ ∀ v : Space, fderiv ℝ halfSpaceMap 0 v = (2 : ℝ) • v := by
  have h0 : denom (0 : Space) ≠ 0 := by simp [denom]
  refine ⟨?_, fun v => ?_⟩
  · obtain ⟨a, b, c⟩ := halfSpaceMap_apply 0
    ext i
    fin_cases i <;> simp [centre, a, b, c, denom]
  have hz : fderiv ℝ halfSpaceMap 0 (EuclideanSpace.single 2 1) =
      (2 : ℝ) • EuclideanSpace.single 2 1 := by
    have hl : HasDerivAt (fun r : ℝ => r • (EuclideanSpace.single 2 1 : Space))
        (EuclideanSpace.single 2 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single 2 1 : Space)
    have hf := ((contDiffAt_halfSpaceMap h0).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    have hq : HasDerivAt (fun r : ℝ => 1 + r ^ 2) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_add (1 : ℝ)
    have hp : ∀ i : Fin 3, HasDerivAt
        (fun r : ℝ => halfSpaceMap (r • EuclideanSpace.single 2 1) i)
        (((2 : ℝ) • EuclideanSpace.single 2 (1 : ℝ) : Space) i) 0 := fun i => by
      obtain ⟨a, b, c⟩ := And.intro (fun r : ℝ => (halfSpaceMap_apply
        (r • EuclideanSpace.single 2 1)).1) (And.intro (fun r : ℝ => (halfSpaceMap_apply
        (r • EuclideanSpace.single 2 1)).2.1) fun r : ℝ => (halfSpaceMap_apply
        (r • EuclideanSpace.single 2 1)).2.2)
      fin_cases i
      · simp [a, denom]
        exact hasDerivAt_const _ _
      · simp [b, denom]
        simpa using (((hasDerivAt_id (0 : ℝ)).fun_pow 2).sub_const (1 : ℝ)).fun_div hq (by norm_num)
      · simp [c, denom]
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).fun_div hq (by norm_num)
    ext i
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf).unique (hp i)
  set v' : Space := v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1
  have hsplit : v = v' + v 2 • EuclideanSpace.single 2 1 := by
    ext k
    fin_cases k <;> simp [v']
  obtain ⟨a, b, c⟩ := fderiv_halfSpaceMap_apply (u := 0) rfl h0 (v := v') (by simp [v'])
  have hv' : fderiv ℝ halfSpaceMap 0 v' = (2 : ℝ) • v' := by
    ext i
    fin_cases i
    · simpa [denom, v'] using a
    · simpa [denom, v'] using b
    · simpa [denom, v'] using c
  conv_lhs => rw [hsplit]
  rw [map_add, map_smul, hz, hv', smul_comm (v 2), ← smul_add, ← hsplit]

/-- A small motion near the origin after which the map doubles vectors there and stays near the
doubling on a larger ball. -/
theorem exists_straightening :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 100 ∧ ∃ Ψ : AmbientIsotopy,
      (∀ u : Space, 2 * ρ ≤ ‖u‖ → Ψ.toFun 1 u = u) ∧
      (∀ u : Space, ‖u‖ ≤ ρ → halfSpaceMap (Ψ.toFun 1 u) = centre + (2 : ℝ) • u) ∧
      (∀ u : Space, u 2 = 0 → Ψ.toFun 1 u 2 = 0) ∧
      ∀ u : Space, ‖u‖ ≤ 3 * ρ → ‖Ψ.toFun 1 u‖ ≤ 5 * ρ ∧
        ‖fderiv ℝ (halfSpaceMap ∘ Ψ.toFun 1) u - (2 : ℝ) • ContinuousLinearMap.id ℝ Space‖ ≤
          1 / 4 := by
  obtain ⟨hM0, hM1⟩ := halfSpaceMap_origin
  -- the inverse of the map after the doubling
  set h : Space → Space := fun u =>
    inversionBall (StarCube.unturn (Real.pi / 2) (centre + (2 : ℝ) • u)) - u with h_def
  set A : Space → Space := fun u => StarCube.unturn (Real.pi / 2) (centre + (2 : ℝ) • u)
  have hA0 : A 0 = !₂[0, 1, 0] ∨ denom (A 0) ≠ 0 := .inr <| by
    simp [A, denom, centre, StarCube.unturn]
  have hA : ContDiff ℝ ∞ A := contDiff_piLp' 2 fun i => by
    fin_cases i <;> simp [A, StarCube.unturn] <;> fun_prop
  have hdA : ∀ᶠ u in 𝓝 (0 : Space), denom (A u) ≠ 0 := by
    have hc : Continuous fun u : Space => denom (A u) := by
      have : Continuous denom := by unfold denom; fun_prop
      exact this.comp hA.continuous
    exact hc.continuousAt.eventually_ne (by simp [A, denom, centre, StarCube.unturn])
  have hh : ∀ᶠ u in 𝓝 (0 : Space), ContDiffAt ℝ ∞ h u ∧
      halfSpaceMap (u + h u) = centre + (2 : ℝ) • u := by
    filter_upwards [hdA] with u hu
    have hu' : denom (StarCube.unturn (Real.pi / 2) (centre + (2 : ℝ) • u)) ≠ 0 := hu
    refine ⟨((StarCube.contDiffAt_inversionBall hu).comp u hA.contDiffAt).sub contDiffAt_id, ?_⟩
    simp only [h, add_sub_cancel, halfSpaceMap, StarCube.inversionBall_inversionBall hu',
      StarCube.turn_unturn]
  have hh0 : h 0 = 0 := by
    simp only [h, smul_zero, add_zero, sub_zero]
    rw [← hM0, halfSpaceMap, StarCube.unturn_turn, StarCube.inversionBall_inversionBall]
    simp [denom]
  have hd0 : denom (0 : Space) ≠ 0 := by simp [denom]
  have hh1 : fderiv ℝ h 0 = 0 := by
    have hd : HasFDerivAt h (fderiv ℝ h 0) 0 :=
      (hh.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
    have hM := ((contDiffAt_halfSpaceMap hd0).differentiableAt (by simp)).hasFDerivAt
    have hs : HasFDerivAt (fun u => u + h u)
        (ContinuousLinearMap.id ℝ Space + fderiv ℝ h 0) 0 := (hasFDerivAt_id 0).add hd
    have hc := HasFDerivAt.comp 0 (g := halfSpaceMap) (by simpa [hh0] using hM) hs
    have hA2 : HasFDerivAt (fun u : Space => centre + (2 : ℝ) • u)
        ((2 : ℝ) • ContinuousLinearMap.id ℝ Space) 0 :=
      ((hasFDerivAt_id (0 : Space)).const_smul (2 : ℝ)).const_add centre
    have he := hc.unique (hA2.congr_of_eventuallyEq (hh.mono fun u hu => hu.2))
    refine ContinuousLinearMap.ext fun v => ?_
    have := DFunLike.congr_fun he v
    simpa [hM1] using this
  -- the bump and the scale
  let χ : ContDiffBump (0 : Space) := ⟨1, 2, by norm_num, by norm_num⟩
  obtain ⟨C, hC⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((χ.contDiff (n := (1 : ℕ∞))).continuous_fderiv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set η : ℝ := 1 / (200 * (2 * C + 1)) with hη_def
  have hη : 0 < η := by positivity
  have hDM : ∀ᶠ u in 𝓝 (0 : Space), denom u ≠ 0 ∧
      ‖fderiv ℝ halfSpaceMap u - (2 : ℝ) • ContinuousLinearMap.id ℝ Space‖ ≤ 1 / 50 := by
    refine ((by unfold denom; fun_prop : Continuous denom).continuousAt.eventually_ne hd0).and ?_
    refine (((contDiffAt_halfSpaceMap hd0).fderiv_right (m := 0) (by simp)).continuousAt.sub
      continuousAt_const).norm.eventually (eventually_le_nhds ?_)
    simp only [Pi.sub_apply]
    rw [show fderiv ℝ halfSpaceMap 0 = (2 : ℝ) • ContinuousLinearMap.id ℝ Space from
      ContinuousLinearMap.ext fun v => by simp [hM1], sub_self, norm_zero]
    norm_num
  have hhb : ∀ᶠ u in 𝓝 (0 : Space), ‖fderiv ℝ h u‖ ≤ η := by
    refine (hh.self_of_nhds.1.fderiv_right (m := 0) (by simp)).continuousAt.norm.eventually
      (eventually_le_nhds ?_)
    simpa [hh1] using hη
  obtain ⟨U, hU, hUs⟩ := Metric.eventually_nhds_iff_ball.1 (hh.and (hhb.and hDM))
  set ρ : ℝ := min (U / 6) (1 / 100)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρU : 6 * ρ ≤ U := by linarith [min_le_left (U / 6) (1 / 100 : ℝ)]
  have hmem : ∀ x : Space, ‖x‖ ≤ 5 * ρ → x ∈ ball (0 : Space) U := fun x hx =>
    mem_ball_zero_iff.2 (by linarith)
  have hbound : ∀ x : Space, ‖x‖ ≤ 3 * ρ → ‖h x‖ ≤ η * (3 * ρ) := fun x hx => by
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := h)
      (fun y hy => (hUs y hy).1.1.differentiableAt (by simp)) (fun y hy => (hUs y hy).2.1)
      (convex_ball (0 : Space) U) (mem_ball_self hU) (hmem x (by linarith))
    simp only [hh0, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left hx hη.le)
  set X : Space → Space := fun x => χ (ρ⁻¹ • x) • h x with hX_def
  have hzero : ∀ x : Space, 2 * ρ ≤ ‖x‖ → χ (ρ⁻¹ • x) = 0 := fun x hx => χ.zero_of_le_dist (by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ), le_inv_mul_iff₀ hρ]
    linarith)
  have hXs : ContDiff ℝ ∞ X := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : ‖x‖ < 3 * ρ
    · exact ((χ.contDiff.comp (contDiff_const_smul _)).contDiffAt).smul
        (hUs x (hmem x (by linarith))).1.1
    · refine (contDiffAt_const (c := (0 : Space))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt (continuous_const (y := 2 * ρ)) continuous_norm).mem_nhds
        (show 2 * ρ < ‖x‖ by linarith [not_lt.1 hx])] with y hy
      simp [X, hzero y (le_of_lt hy)]
  have hsmall : ∀ x, ‖fderiv ℝ X x‖ ≤ 1 / 50 := fun x => by
    by_cases hx : ‖x‖ ≤ 2 * ρ
    · have hxU := hmem x (by linarith)
      have h₁ := ((χ.contDiff (n := 1)).differentiable one_ne_zero (ρ⁻¹ • x)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul ρ⁻¹)
      have h₂ := ((hUs x hxU).1.1.differentiableAt (by simp)).hasFDerivAt
      rw [show fderiv ℝ X x = _ from (h₁.fun_smul h₂).fderiv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs, comp_apply]
      have hchi : |χ (ρ⁻¹ • x)| ≤ 1 := abs_le.2 ⟨by linarith [χ.nonneg' (ρ⁻¹ • x)], χ.le_one⟩
      have hd : ‖(fderiv ℝ (χ : Space → ℝ) (ρ⁻¹ • x)).comp
          (ρ⁻¹ • ContinuousLinearMap.id ℝ Space)‖ ≤ C * ρ⁻¹ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hC _) ?_ (norm_nonneg _) hC0)
        refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hρ.le) fun v => ?_
        simp [norm_smul, abs_of_pos hρ]
      calc |χ (ρ⁻¹ • x)| * _ + _ * ‖h x‖ ≤ 1 * η + C * ρ⁻¹ * (η * (3 * ρ)) := by
            gcongr
            · exact (hUs x hxU).2.1
            · exact hbound x (by linarith)
        _ ≤ 1 / 50 := by rw [hη_def]; field_simp; linarith
    · rw [show fderiv ℝ X x = 0 from ?_, norm_zero]
      · norm_num
      rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : Space))]
      · simp
      filter_upwards [(isOpen_lt (continuous_const (y := 2 * ρ)) continuous_norm).mem_nhds
        (not_le.1 hx)] with y hy
      simp [X, hzero y (le_of_lt hy)]
  obtain ⟨Ψ, hΨ⟩ := exists_ambientIsotopy_of_small hXs fun x => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    linarith [hsmall x]
  have hone : ∀ x : Space, ‖x‖ ≤ ρ → χ (ρ⁻¹ • x) = 1 := fun x hx =>
    χ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ),
        inv_mul_le_iff₀ hρ]
      simpa [χ] using hx)
  refine ⟨ρ, hρ, min_le_right _ _, Ψ, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_,
    fun u hu => ?_⟩
  · simp [hΨ, X, hzero u hu]
  · rw [hΨ, hX_def]
    simp only [hone u hu, one_smul]
    exact (hUs u (hmem u (by linarith))).1.2
  · rw [hΨ]
    simp [X, h, hu, inversionBall, StarCube.unturn, centre]
  have hXb : ‖X u‖ ≤ η * (3 * ρ) := by
    simp only [X, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (abs_le.2 ⟨by linarith [χ.nonneg' (ρ⁻¹ • u)], χ.le_one⟩)).trans (hbound u hu)
  have hη1 : η ≤ 1 / 3 := by rw [hη_def, div_le_iff₀ (by positivity)]; linarith
  have hnorm : ‖Ψ.toFun 1 u‖ ≤ 5 * ρ := by
    rw [hΨ]
    exact (norm_add_le _ _).trans (by nlinarith)
  refine ⟨hnorm, ?_⟩
  obtain ⟨hdn, hM⟩ := (hUs _ (hmem _ hnorm)).2.2
  have hΨd : HasFDerivAt (Ψ.toFun 1) (ContinuousLinearMap.id ℝ Space + fderiv ℝ X u) u :=
    ((hasFDerivAt_id u).add (hXs.differentiable (by simp) u).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall hΨ)
  rw [(((contDiffAt_halfSpaceMap hdn).differentiableAt (by simp)).hasFDerivAt.comp u hΨd).fderiv]
  set D := fderiv ℝ halfSpaceMap (Ψ.toFun 1 u)
  calc ‖D.comp (ContinuousLinearMap.id ℝ Space + fderiv ℝ X u) -
        (2 : ℝ) • ContinuousLinearMap.id ℝ Space‖
      = ‖(D - (2 : ℝ) • ContinuousLinearMap.id ℝ Space) + D.comp (fderiv ℝ X u)‖ := by
        rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_id]; abel_nf
    _ ≤ 1 / 50 + 3 * (1 / 50) := by
        refine (norm_add_le _ _).trans (add_le_add hM ((D.opNorm_comp_le _).trans ?_))
        refine mul_le_mul ?_ (hsmall u) (norm_nonneg _) (by norm_num)
        have h2 : ‖(2 : ℝ) • ContinuousLinearMap.id ℝ Space‖ ≤ 2 := by
          rw [norm_smul, ContinuousLinearMap.norm_id]; norm_num
        have := norm_add_le (D - (2 : ℝ) • ContinuousLinearMap.id ℝ Space)
          ((2 : ℝ) • ContinuousLinearMap.id ℝ Space)
        rw [sub_add_cancel] at this
        linarith
    _ ≤ 1 / 4 := by norm_num

end Canon.Skein.BallHalfSpace

end
