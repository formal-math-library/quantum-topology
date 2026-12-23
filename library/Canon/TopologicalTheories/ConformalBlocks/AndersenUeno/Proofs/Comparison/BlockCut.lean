/-
Glueings of two standard spheres along the image of the standard seam.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.BlockSeam
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BlockFrames
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Data
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Glueings along the standard seam

Upright diffeomorphisms of the two spheres and of the glued one turn a standard seam into glueing
data of standard spheres round a block, as long as the points other than the two glued ones lie in
the caps which the seam keeps.

## Main results

* `FarTopology.ConformalBlocks.IsUpright.exists_mfderiv_standardVector`: upright diffeomorphisms
  carry the rays of standard points to those of standard points.
* `FarTopology.ConformalBlocks.exists_blockGlueing`: the glueing data.
-/

open BordismB BordismB.MarkedSurface AlgebraicTopology
open scoped Manifold ContDiff Topology
open Filter Set Metric
open Surface.CircleDomain (planeEquiv)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace FarTopology.ConformalBlocks

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The chart at a point of the equator followed by an upright map keeps upward at a standard
point. -/
theorem IsUpright.exists_mfderiv_chart_I
    {Ψ : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier} (h : IsUpright Ψ) {n : ℕ} {j : Fin n} {α x : ℝ}
    (hx : Ψ (equatorChart α (x : ℂ)) = standardPoint n j) :
    ∃ c : ℝ, 0 < c ∧ (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (fun z => Ψ (equatorChart α z)) (x : ℂ) Complex.I :
      EuclideanSpace ℝ (Fin 2)) = c • (standardVector n j : EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨β, y, c, g, D, hc, hD, hy, hg, -, he⟩ := h.chart α x
  have hy' : equatorChart β (y : ℂ) = standardPoint n j := by
    rw [← hx, ← hy]
    exact he.eq_of_nhds.symm
  obtain ⟨b, hb, hnb⟩ := exists_mfderiv_equatorChart_I j β y hy'
  refine ⟨c * b, mul_pos hc hb, ?_⟩
  rw [he.mfderiv_eq]
  refine (mfderiv_comp_apply (x : ℂ) ((contMDiff_equatorChart β).mdifferentiableAt (by simp))
    hg.hasMFDerivAt.mdifferentiableAt Complex.I).trans ?_
  have key : ∀ (G : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)),
      G Complex.I = b • v → G (D Complex.I) = (c * b) • v := fun G v hv => by
    rw [hD, G.map_smul, hv, mul_smul]
  have hat : ∀ z w : ℂ, z = y → w = D Complex.I →
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (equatorChart β) z w : EuclideanSpace ℝ (Fin 2)) =
        (c * b) • (standardVector n j : EuclideanSpace ℝ (Fin 2)) := by
    rintro z w rfl rfl
    exact key (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (equatorChart β) y) _ hnb
  exact hat _ _ hy (DFunLike.congr_fun hg.hasMFDerivAt.mfderiv Complex.I)

/-- **An upright diffeomorphism carries north at a standard point to north at a standard
point.** -/
theorem IsUpright.exists_mfderiv_standardVector
    {Ψ : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier} (h : IsUpright Ψ) {N n : ℕ} {i : Fin N} {j : Fin n}
    (hij : Ψ (standardPoint N i) = standardPoint n j) :
    ∃ c : ℝ, 0 < c ∧ (mfderiv (𝓡 2) (𝓡 2) Ψ (standardPoint N i) (standardVector N i) :
      EuclideanSpace ℝ (Fin 2)) = c • (standardVector n j : EuclideanSpace ℝ (Fin 2)) := by
  have hx : equatorChart (standardAngle N i) ((0 : ℝ) : ℂ) = standardPoint N i := Subtype.ext <| by
    rw [Complex.ofReal_zero, equatorChart_zero, standardPoint_val]
  obtain ⟨a, ha, hna⟩ := exists_mfderiv_equatorChart_I i _ 0 hx
  obtain ⟨c, hc, hnc⟩ :=
    h.exists_mfderiv_chart_I (α := standardAngle N i) (x := 0) ((congrArg Ψ hx).trans hij)
  refine ⟨a⁻¹ * c, mul_pos (inv_pos.2 ha) hc, ?_⟩
  let F : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) Ψ (standardPoint N i)
  have e : F (a • (standardVector N i : EuclideanSpace ℝ (Fin 2))) =
      c • (standardVector n j : EuclideanSpace ℝ (Fin 2)) := by
    refine Eq.trans ?_ hnc
    refine (Eq.trans ?_ (mfderiv_comp_apply ((0 : ℝ) : ℂ) (Ψ.contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_equatorChart _).mdifferentiableAt (by simp)) Complex.I).symm)
    rw [hx]
    exact congrArg F hna.symm
  have key : ∀ u v : EuclideanSpace ℝ (Fin 2), F (a • u) = c • v → F u = (a⁻¹ * c) • v :=
    fun u v huv => by rw [mul_smul, ← huv, map_smul, inv_smul_smul₀ ha.ne']
  exact key _ _ e

/-- A linear map carrying a vector to a positive multiple of another carries its ray to that
ray. -/
theorem map_rayOfNeZero {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (D : V ≃ₗ[ℝ] W) {v : V} {w : W} (hv : v ≠ 0) (hw : w ≠ 0) {c : ℝ} (hc : 0 < c)
    (h : D v = c • w) : Module.Ray.map D (rayOfNeZero ℝ v hv) = rayOfNeZero ℝ w hw := by
  rw [Module.Ray.map_apply, ray_eq_iff, h]
  exact SameRay.sameRay_pos_smul_left w hc

/-- The ray of a standard sphere at a standard point. -/
theorem standardSphere_ray (n : ℕ) (j : Fin n) :
    (standardSphere n).ray (standardNumbering n j) =
      rayOfNeZero ℝ (standardVector n j : EuclideanSpace ℝ (Fin 2))
        (standardVector_ne_zero n j) := by
  suffices key : ∀ p, (standardNumbering n).symm p = j → standardRay n p =
      rayOfNeZero ℝ (standardVector n j : EuclideanSpace ℝ (Fin 2))
        (standardVector_ne_zero n j) from key _ (_root_.Equiv.symm_apply_apply _ j)
  rintro p rfl
  rfl

/-- The plane turned by a quarter. -/
def quarterPlane : E2 → ℂ := fun x => Complex.I * planeEquiv.symm x

/-- The plane reflected in its first axis. -/
def reflectPlane : E2 ≃L[ℝ] E2 :=
  planeEquiv.symm.trans (Complex.conjCLE.trans planeEquiv)

/-- The polar coordinates in the complex plane. -/
theorem planeEquiv_symm_polar (r θ : ℝ) :
    planeEquiv.symm (polar r θ) = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  apply planeEquiv.injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  ext i
  fin_cases i
  · simp [polar, Surface.CircleDomain.planeEquiv_zero, Complex.exp_ofReal_mul_I_re]
  · simp [polar, planeEquiv_one, Complex.exp_ofReal_mul_I_im]

/-- The turned plane in polar coordinates. -/
theorem quarterPlane_polar (r θ : ℝ) :
    quarterPlane (polar r θ) = (r : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) := by
  rw [quarterPlane, planeEquiv_symm_polar]
  ring

/-- The reflection negates the angle. -/
theorem reflectPlane_polar (r θ : ℝ) : reflectPlane (polar r θ) = polar r (-θ) := by
  apply planeEquiv.symm.injective
  rw [planeEquiv_symm_polar, reflectPlane]
  simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply,
    planeEquiv_symm_polar, Complex.conjCLE_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_I, Complex.ofReal_neg, mul_neg, neg_mul]

/-- The reflection reverses the orientation. -/
theorem det_fderiv_reflectPlane (x : E2) : (fderiv ℝ reflectPlane x).det < 0 := by
  rw [reflectPlane.hasFDerivAt.fderiv]
  show LinearMap.det ((planeEquiv.toLinearEquiv : ℂ →ₗ[ℝ] E2) ∘ₗ
    ((Complex.conjCLE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ)) ∘ₗ
      (planeEquiv.toLinearEquiv.symm : E2 →ₗ[ℝ] ℂ)) < 0
  rw [LinearMap.det_conj, Complex.conjCLE_toLinearEquiv]
  exact Complex.det_conjAe.trans_lt (by norm_num)

/-- The turned plane read in the chart at the first standard point. -/
def seamChart (x : E2) : (ClosedOrientedManifold.sphere 2).carrier :=
  equatorChart 0 (quarterPlane x)

/-- The turned plane has the norms of the plane. -/
theorem norm_quarterPlane (x : E2) : ‖quarterPlane x‖ = ‖x‖ := by
  rw [quarterPlane, norm_mul, Complex.norm_I, one_mul]
  exact Complex.orthonormalBasisOneI.repr.symm.norm_map x

/-- The coordinates are a local diffeomorphism. -/
theorem isLocalDiffeomorph_seamChart : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ seamChart := by
  intro x
  have hq : IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ quarterPlane x :=
    (planeEquiv.symm.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 Complex.I Complex.I_ne_zero) :
      ℂ ≃L[ℝ] ℂ)).toDiffeomorph.isLocalDiffeomorph x
  exact hq.comp _ _ (isLocalDiffeomorph_equatorChart 0 _)

/-- The coordinates are injective. -/
theorem injective_seamChart : Function.Injective seamChart := fun _ _ h =>
  planeEquiv.symm.injective (mul_left_cancel₀ Complex.I_ne_zero (injective_equatorChart 0 h))

/-- The unit circle of the coordinates is that of the chart. -/
theorem image_seamChart_sphere :
    seamChart '' sphere 0 1 = equatorChart 0 '' sphere 0 1 := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, by rwa [mem_sphere_zero_iff_norm, norm_quarterPlane, ← mem_sphere_zero_iff_norm],
      rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have hq : quarterPlane (planeEquiv (-Complex.I * z)) = z := by
      rw [quarterPlane, ContinuousLinearEquiv.symm_apply_apply]
      ring_nf
      simp
    exact ⟨_, by rwa [mem_sphere_zero_iff_norm, ← norm_quarterPlane, hq,
      ← mem_sphere_zero_iff_norm], congrArg (equatorChart 0) hq⟩

/-- The first radius of the turned plane goes upwards in the chart. -/
theorem mfderiv_comp_seamChart (Ψ : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier) :
    @Eq E2 (mfderiv (𝓡 2) (𝓡 2) (Ψ ∘ seamChart) 0 (polar 1 0))
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (fun z => Ψ (equatorChart 0 z)) ((0 : ℝ) : ℂ) Complex.I) := by
  let Q : E2 →L[ℝ] ℂ := (Complex.I • ContinuousLinearMap.id ℝ ℂ).comp
    (planeEquiv.symm : E2 →L[ℝ] ℂ)
  have hQ : quarterPlane = Q := funext fun x => by simp [Q, quarterPlane]
  have hI : quarterPlane (polar 1 0) = Complex.I := by simp [quarterPlane_polar]
  refine Eq.trans (α := E2) (mfderiv_comp_apply (0 : E2) (g := fun z => Ψ (equatorChart 0 z))
    (f := quarterPlane) ((Ψ.contMDiff.comp (contMDiff_equatorChart 0)).mdifferentiableAt (by simp))
    (hQ ▸ Q.differentiableAt.mdifferentiableAt) (polar 1 0)) ?_
  have hat : ∀ z u : ℂ, z = ((0 : ℝ) : ℂ) → u = Complex.I →
      @Eq E2 (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (fun z => Ψ (equatorChart 0 z)) z u)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (fun z => Ψ (equatorChart 0 z)) ((0 : ℝ) : ℂ) Complex.I) := by
    rintro z u rfl rfl
    rfl
  refine hat (quarterPlane 0) _ (by simp [quarterPlane]) ?_
  have h : fderiv ℝ quarterPlane 0 (polar 1 0) = Complex.I := by
    rw [hQ, Q.fderiv, ← hQ]
    exact hI
  exact Eq.trans (α := ℂ) (DFunLike.congr_fun mfderiv_eq_fderiv (polar 1 0)) h

/-- The reflection fixes the first radius. -/
theorem mfderiv_comp_seamChart_reflectPlane (Ψ : (ClosedOrientedManifold.sphere 2).carrier
      ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (ClosedOrientedManifold.sphere 2).carrier) :
    @Eq E2 (mfderiv (𝓡 2) (𝓡 2) (Ψ ∘ (seamChart ∘ reflectPlane)) 0 (polar 1 0))
      (mfderiv (𝓡 2) (𝓡 2) (Ψ ∘ seamChart) 0 (polar 1 0)) := by
  refine Eq.trans (α := E2) (mfderiv_comp_apply (0 : E2) (g := Ψ ∘ seamChart) (f := reflectPlane)
    ((Ψ.contMDiff.mdifferentiableAt (by simp)).comp _
      ((isLocalDiffeomorph_seamChart _).mdifferentiableAt (by simp)))
    reflectPlane.differentiableAt.mdifferentiableAt (polar 1 0)) ?_
  have hat : ∀ z u : E2, z = 0 → u = polar 1 0 →
      @Eq E2 (mfderiv (𝓡 2) (𝓡 2) (Ψ ∘ seamChart) z u)
        (mfderiv (𝓡 2) (𝓡 2) (Ψ ∘ seamChart) 0 (polar 1 0)) := by
    rintro z u rfl rfl
    rfl
  refine hat (reflectPlane 0) _ (map_zero reflectPlane)
    (Eq.trans (α := E2) (DFunLike.congr_fun mfderiv_eq_fderiv (polar 1 0)) ?_)
  rw [reflectPlane.hasFDerivAt.fderiv]
  show reflectPlane (polar 1 0) = polar 1 0
  rw [reflectPlane_polar, neg_zero]

/-- **Glueing data along the standard seam.** -/
theorem exists_blockGlueing {κ : (ClosedOrientedManifold.sphere 2).carrier →
      (ClosedOrientedManifold.sphere 2).carrier ⊕ (ClosedOrientedManifold.sphere 2).carrier}
    (hκ : IsSeamMap κ) {m n : ℕ}
    {A B f : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier}
    (hA : IsUpright A) (hB : IsUpright B) (hf : IsUpright f.symm)
    (hAe : A (equatorChart 0 0) = standardPoint (m + 1) (Fin.last m))
    (hBe : B (equatorChart 0 0) = standardPoint (n + 1) 0)
    (hl : ∀ j : Fin m, ∃ q ∈ farCap (1 / 2), A q = standardPoint (m + 1) j.castSucc ∧
      f q = standardPoint (m + n) (Fin.castAdd n j))
    (hr : ∀ j : Fin n, ∃ q ∈ farCap (1 / 2), B q = standardPoint (n + 1) j.succ ∧
      f (polarTurn Real.pi q) = standardPoint (m + n) (Fin.natAdd m j)) :
    ∃ (c : BlockMap m n) (G : BlockGlueing m n c),
      G.collapse = (fun y => Sum.map A B (κ (f.symm y))) ∧
      range G.seam = f '' (equatorChart 0 '' sphere 0 1) ∧ IsBlockNumbered G := by
  classical
  set cl : (ClosedOrientedManifold.sphere 2).carrier →
      ((standardSphere (m + 1)).union (standardSphere (n + 1))).surface.carrier :=
    fun y => Sum.map A B (κ (f.symm y)) with hcl
  set i : Bool → E2 → ((standardSphere (m + 1)).union (standardSphere (n + 1))).surface.carrier :=
    fun k => match k with
      | true => Sum.inl ∘ (A ∘ seamChart)
      | false => Sum.inr ∘ (B ∘ (seamChart ∘ reflectPlane)) with hi
  set φ : E2 → (standardSphere (m + n)).surface.carrier := f ∘ seamChart with hφ
  have hcirc : φ '' sphere 0 1 = f '' (equatorChart 0 '' sphere 0 1) :=
    (image_comp f seamChart (sphere 0 1)).trans (congrArg (f '' ·) image_seamChart_sphere)
  have hoff : ∀ y ∉ φ '' sphere 0 1, f.symm y ∉ equatorChart 0 '' sphere 0 1 := fun y hy h =>
    hy (hcirc ▸ ⟨_, h, f.apply_symm_apply y⟩)
  have hq0 : seamChart 0 = equatorChart 0 0 := by
    rw [seamChart, quarterPlane, map_zero, mul_zero]
  have hit : i true 0 = Sum.inl (standardPoint (m + 1) (Fin.last m)) := by
    show Sum.inl (A (seamChart 0)) = _
    rw [hq0, hAe]
  have hif : i false 0 = Sum.inr (standardPoint (n + 1) 0) := by
    show Sum.inr (B (seamChart (reflectPlane 0))) = _
    rw [map_zero, hq0, hBe]
  have hloc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ := fun x =>
    (isLocalDiffeomorph_seamChart x).comp _ _ (f.isLocalDiffeomorph _)
  have hinj : Function.Injective φ := f.injective.comp injective_seamChart
  set o := (ClosedOrientedManifold.sphere 2).orientation with ho
  obtain ⟨w, hw⟩ : ∃ w : _root_.Orientation ℝ E2 (Fin (Module.finrank ℝ E2)),
      ∀ x, (Manifold.Orientation.ofModel (𝓡 2) w).PreservesAt o seamChart x := by
    obtain ⟨w₀⟩ : Nonempty (_root_.Orientation ℝ E2 (Fin (Module.finrank ℝ E2))) :=
      ⟨(Module.finBasis ℝ E2).orientation⟩
    have hb := ((isLocalDiffeomorph_seamChart 0).mfderivToContinuousLinearEquiv
      (by simp)).bijective
    have hall : ∀ w, (Manifold.Orientation.ofModel (𝓡 2) w).PreservesAt o seamChart 0 →
        ∀ x, (Manifold.Orientation.ofModel (𝓡 2) w).PreservesAt o seamChart x := fun w h x =>
      h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
        (fun z _ => isLocalDiffeomorph_seamChart z) (mem_univ _) (mem_univ x)
    rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.ofModel (𝓡 2) w₀) o hb
      with h | h
    · exact ⟨w₀, hall w₀ h⟩
    · refine ⟨-w₀, hall _ ?_⟩
      rw [← Manifold.Orientation.neg_ofModel]
      exact Manifold.Orientation.preservesAt_neg_left_iff.2 h
  have hdiscs : ∀ k x, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (i k) x := by
    rintro (_ | _) x
    · exact isLocalDiffeomorphAt_inr_comp_iff.2
        (((reflectPlane.toDiffeomorph.isLocalDiffeomorph x).comp _ _
          (isLocalDiffeomorph_seamChart _)).comp _ _ (B.isLocalDiffeomorph _))
    · exact isLocalDiffeomorphAt_inl_comp_iff.2
        ((isLocalDiffeomorph_seamChart x).comp _ _ (A.isLocalDiffeomorph _))
  have hc : CurveGlueing.IsCutAlong (standardSphere (m + n)).surface.orientation φ
      ((standardSphere (m + 1)).union (standardSphere (n + 1))).surface.orientation i 2
      (Real.log (3 / 2)) cl := by
    refine ⟨two_pos, Real.log_pos (by norm_num), fun k x _ => hdiscs k x, ?_, ⟨w, fun x _ => ?_⟩,
      ?_, ?_, fun y hy => ?_, fun y hy => ?_, fun r θ hr hr' => ?_, fun r θ hr hr' => ?_⟩
    · rintro ⟨_ | _, x⟩ - ⟨_ | _, y⟩ - h
      · exact Prod.ext rfl (reflectPlane.injective (injective_seamChart (B.injective
          (Sum.inr_injective h))))
      · exact absurd h Sum.inr_ne_inl
      · exact absurd h Sum.inl_ne_inr
      · exact Prod.ext rfl (injective_seamChart (A.injective (Sum.inl_injective h)))
    · refine ⟨(Manifold.Orientation.preservesAt_inl_comp_iff o o _ _ _).2
        ((hA.preserves _).comp (hw x) (A.contMDiff.mdifferentiableAt (by simp))
          ((isLocalDiffeomorph_seamChart x).mdifferentiableAt (by simp))), ?_⟩
      show (Manifold.Orientation.ofModel (𝓡 2) w).PreservesAt (-(o.sum o)) _ x
      rw [Manifold.Orientation.neg_sum]
      refine (Manifold.Orientation.preservesAt_inr_comp_iff (-o) (-o) _ _ _).2 ?_
      exact ((hB.preserves _).neg).comp ((hw (reflectPlane x)).neg.comp
          (Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl
            mfderiv_eq_fderiv (det_fderiv_reflectPlane x))
          ((isLocalDiffeomorph_seamChart _).mdifferentiableAt (by simp))
          (reflectPlane.toDiffeomorph.isLocalDiffeomorph x |>.mdifferentiableAt (by simp)))
        (B.contMDiff.mdifferentiableAt (by simp))
        (((reflectPlane.toDiffeomorph.isLocalDiffeomorph x).comp _ _
          (isLocalDiffeomorph_seamChart _)).mdifferentiableAt (by simp))
    · intro y hy
      rw [hcirc] at hy
      obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hy
      rw [hit]
      show Sum.map A B (κ (f.symm (f (equatorChart 0 z)))) = _
      rw [f.symm_apply_apply, hκ.circle z (mem_sphere_zero_iff_norm.1 hz)]
      exact congrArg Sum.inl hAe
    · rw [hit, hif, ← hAe, ← hBe]
      refine ⟨fun y hy => ?_, fun y hy y' hy' h => ?_, fun v hv => ?_⟩
      · have h := hκ.bijOn.mapsTo (hoff y hy)
        show Sum.map A B (κ (f.symm y)) ∉ _
        rcases hv : κ (f.symm y) with a | a <;> rw [hv] at h
        · rintro (he | he)
          · exact h (Or.inl (congrArg Sum.inl (A.injective (Sum.inl_injective he))))
          · exact Sum.inl_ne_inr he
        · rintro (he | he)
          · exact Sum.inr_ne_inl he
          · exact h (Or.inr (congrArg Sum.inr (B.injective (Sum.inr_injective he))))
      · exact f.symm.injective (hκ.bijOn.injOn (hoff y hy) (hoff y' hy')
          (Sum.map_injective.2 ⟨A.injective, B.injective⟩ h))
      · obtain ⟨p, hp, hpv⟩ : ∃ p ∈ (equatorChart 0 '' sphere 0 1)ᶜ,
            Sum.map A B (κ p) = v := by
          rcases v with a | a
          · obtain ⟨p, hp, he⟩ := hκ.bijOn.surjOn (show Sum.inl (A.symm a) ∈
              ({Sum.inl (equatorChart 0 0), Sum.inr (equatorChart 0 0)}ᶜ : Set _) from
              fun h => hv (by
                simp only [mem_insert_iff, Sum.inl.injEq, mem_singleton_iff, reduceCtorEq,
                  or_false] at h
                exact Or.inl (congrArg Sum.inl ((A.apply_symm_apply a).symm.trans (congrArg A h)))))
            exact ⟨p, hp, by rw [he]; exact congrArg Sum.inl (A.apply_symm_apply a)⟩
          · obtain ⟨p, hp, he⟩ := hκ.bijOn.surjOn (show Sum.inr (B.symm a) ∈
              ({Sum.inl (equatorChart 0 0), Sum.inr (equatorChart 0 0)}ᶜ : Set _) from
              fun h => hv (by
                simp only [mem_insert_iff, Sum.inr.injEq, mem_singleton_iff, reduceCtorEq,
                  false_or] at h
                exact Or.inr (congrArg Sum.inr ((B.apply_symm_apply a).symm.trans (congrArg B h)))))
            exact ⟨p, hp, by rw [he]; exact congrArg Sum.inr (B.apply_symm_apply a)⟩
        refine ⟨f p, fun h => hp ?_, ?_⟩
        · rw [hcirc] at h
          obtain ⟨p', hp', he⟩ := h
          rwa [← f.injective he]
        · show Sum.map A B (κ (f.symm (f p))) = v
          rw [f.symm_apply_apply]
          exact hpv
    · refine ((f.symm.isLocalDiffeomorph y).comp _ _
        (hκ.isLocalDiffeomorphAt _ (hoff y hy))).comp _ _ ?_
      exact (IsLocalDiffeomorph.sum_map A.isLocalDiffeomorph B.isLocalDiffeomorph) _
    · refine ((hA.preserves.sumMap hB.preserves) _).comp ((hκ.preservesAt _ (hoff y hy)).comp
        (hf.preserves y) ((hκ.isLocalDiffeomorphAt _ (hoff y hy)).mdifferentiableAt (by simp))
        (f.symm.contMDiff.mdifferentiableAt (by simp))) ?_ ?_
      · exact ((IsLocalDiffeomorph.sum_map A.isLocalDiffeomorph B.isLocalDiffeomorph) _
          ).mdifferentiableAt (by simp)
      · exact ((f.symm.isLocalDiffeomorph y).comp _ _
          (hκ.isLocalDiffeomorphAt _ (hoff y hy))).mdifferentiableAt (by simp)
    · show Sum.map A B (κ (f.symm (f (seamChart (polar (Real.exp r) θ))))) =
        Sum.inl (A (seamChart (polar r θ)))
      rw [f.symm_apply_apply, seamChart, quarterPlane_polar, hκ.outer r _ (by
        rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, one_mul]) hr hr']
      rw [seamChart, quarterPlane_polar]
      rfl
    · show Sum.map A B (κ (f.symm (f (seamChart (polar (Real.exp r) θ))))) =
        Sum.inr (B (seamChart (reflectPlane (polar (-r) θ))))
      rw [f.symm_apply_apply, seamChart, quarterPlane_polar, hκ.inner r _ (by
        rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, one_mul]) hr hr',
        reflectPlane_polar, seamChart, quarterPlane_polar]
      show Sum.inr (B _) = _
      congr 3
      rw [mul_inv, Complex.inv_I, ← Complex.exp_neg, Complex.ofReal_neg r, Complex.ofReal_neg θ,
        neg_mul (θ : ℂ)]
      ring
  -- the rays at the two centres
  have hray0 : ∀ (k : Bool) (p : ((standardSphere (m + 1)).union (standardSphere (n + 1))).points)
      (hp : i k 0 = p) (D : E2 ≃ₗ[ℝ] TangentSpace (𝓡 2)
        (p : ((standardSphere (m + 1)).union (standardSphere (n + 1))).surface.carrier))
      (hD : ∀ v, D v = mfderiv (𝓡 2) (𝓡 2) (i k) 0 v),
      p = (if k then cutLeft m n else cutRight m n) →
      Module.Ray.map D (planeRay 0) =
        ((standardSphere (m + 1)).union (standardSphere (n + 1))).ray p := by
    rintro k p hp D hD rfl
    rcases k with _ | _
    · obtain ⟨c, hc0, hcv⟩ := hB.exists_mfderiv_chart_I (α := 0) (x := 0)
        ((congrArg (fun z => B (equatorChart 0 z)) Complex.ofReal_zero).trans hBe)
      refine (map_rayOfNeZero D (polar_one_ne_zero 0) (standardVector_ne_zero (n + 1) 0) hc0
        ?_).trans (standardSphere_ray (n + 1) 0).symm
      refine (hD _).trans (Eq.trans ?_ hcv)
      exact (DFunLike.congr_fun
        (Manifold.mfderiv_inr_comp (B ∘ (seamChart ∘ reflectPlane)) (0 : E2)) (polar 1 0)).trans
          ((mfderiv_comp_seamChart_reflectPlane B).trans (mfderiv_comp_seamChart B))
    · obtain ⟨c, hc0, hcv⟩ := hA.exists_mfderiv_chart_I (α := 0) (x := 0)
        ((congrArg (fun z => A (equatorChart 0 z)) Complex.ofReal_zero).trans hAe)
      refine (map_rayOfNeZero D (polar_one_ne_zero 0) (standardVector_ne_zero (m + 1) _) hc0
        ?_).trans (standardSphere_ray (m + 1) (Fin.last m)).symm
      refine (hD _).trans (Eq.trans ?_ hcv)
      exact (DFunLike.congr_fun
        (Manifold.mfderiv_inl_comp (A ∘ seamChart) (0 : E2)) (polar 1 0)).trans
          (mfderiv_comp_seamChart A)
  -- the marked points
  have hkeepl : ∀ y, f.symm y ∈ farCap (1 / 2) → cl y = Sum.inl (A (f.symm y)) := fun y hy => by
    show Sum.map A B (κ (f.symm y)) = _
    rw [hκ.far_left _ hy]
    rfl
  have hkeepr : ∀ y, polarTurn Real.pi (f.symm y) ∈ farCap (1 / 2) →
      cl y = Sum.inr (B (polarTurn Real.pi (f.symm y))) := fun y hy => by
    show Sum.map A B (κ (f.symm y)) = _
    have h := hκ.far_right _ hy
    rw [polarTurn_pi_polarTurn_pi] at h
    rw [h]
    rfl
  have hnum_l : ∀ j : Fin m, cl (standardPoint (m + n) (Fin.castAdd n j)) =
      Sum.inl (standardPoint (m + 1) j.castSucc) := fun j => by
    obtain ⟨q, hq, hAq, hfq⟩ := hl j
    rw [hkeepl _ (by rwa [← hfq, f.symm_apply_apply]), ← hfq, f.symm_apply_apply, hAq]
  have hnum_r : ∀ j : Fin n, cl (standardPoint (m + n) (Fin.natAdd m j)) =
      Sum.inr (standardPoint (n + 1) j.succ) := fun j => by
    obtain ⟨q, hq, hBq, hfq⟩ := hr j
    rw [hkeepr _ (by rwa [← hfq, f.symm_apply_apply, polarTurn_pi_polarTurn_pi]), ← hfq,
      f.symm_apply_apply, polarTurn_pi_polarTurn_pi, hBq]
  have hne : ∀ j, cl (standardPoint (m + n) j) ≠ i true 0 ∧
      cl (standardPoint (m + n) j) ≠ i false 0 := by
    intro j
    rw [hit, hif]
    induction j using Fin.addCases with
    | left j =>
      rw [hnum_l]
      exact ⟨fun h => (Fin.castSucc_lt_last j).ne (standardPoint_injective _ (Sum.inl_injective h)),
        Sum.inl_ne_inr⟩
    | right j =>
      rw [hnum_r]
      exact ⟨Sum.inr_ne_inl,
        fun h => Fin.succ_ne_zero j (standardPoint_injective _ (Sum.inr_injective h))⟩
  have hmark : ∀ j, standardPoint (m + n) j ∉ φ '' sphere 0 1 := fun j h =>
    (hne j).1 (hc.collapse_circle _ h)
  have h0 : (0 : E2) ∈ ball (0 : E2) 2 := mem_ball_self two_pos
  have hk : Continuous fun y => pinchMap
      (cutLeft m n : ((standardSphere (m + 1)).union (standardSphere (n + 1))).surface.carrier)
      (cutRight m n) (cl y) := by
    rw [show (cutLeft m n : ((standardSphere (m + 1)).union
        (standardSphere (n + 1))).surface.carrier) = i true 0 from hit.symm,
      show (cutRight m n : ((standardSphere (m + 1)).union
        (standardSphere (n + 1))).surface.carrier) = i false 0 from hif.symm]
    exact hc.continuous_pinch fun x _ => hloc x
  have hpts : ∀ y, y ∈ (standardSphere (m + n)).points ↔ y ∉ φ '' sphere 0 1 ∧
      cl y ∈ ((standardSphere (m + 1)).union (standardSphere (n + 1))).points := by
    intro y
    refine ⟨fun hy => ?_, fun ⟨hy, hcy⟩ => ?_⟩
    · obtain ⟨j, hj⟩ := (standardNumbering (m + n)).surjective ⟨y, hy⟩
      obtain rfl : standardPoint (m + n) j = y := congrArg Subtype.val hj
      refine ⟨hmark j, ?_⟩
      induction j using Fin.addCases with
      | left j => rw [hnum_l]; exact Finset.inl_mem_disjSum.2 (standardNumbering _ _).2
      | right j => rw [hnum_r]; exact Finset.inr_mem_disjSum.2 (standardNumbering _ _).2
    · have hne' : cl y ≠ i true 0 ∧ cl y ≠ i false 0 :=
        ⟨fun h => hc.bijOn_collapse.mapsTo hy (Or.inl h),
          fun h => hc.bijOn_collapse.mapsTo hy (Or.inr h)⟩
      rw [hit, hif] at hne'
      rcases hv : cl y with a | b <;> rw [hv] at hcy hne'
      · obtain ⟨j, hj⟩ := (standardNumbering (m + 1)).surjective ⟨a, Finset.inl_mem_disjSum.1 hcy⟩
        obtain rfl : standardPoint (m + 1) j = a := congrArg Subtype.val hj
        induction j using Fin.lastCases with
        | last => exact absurd rfl hne'.1
        | cast j =>
          rw [hc.bijOn_collapse.injOn hy (hmark _) (hv.trans (hnum_l j).symm)]
          exact (standardNumbering _ _).2
      · obtain ⟨j, hj⟩ := (standardNumbering (n + 1)).surjective ⟨b, Finset.inr_mem_disjSum.1 hcy⟩
        obtain rfl : standardPoint (n + 1) j = b := congrArg Subtype.val hj
        induction j using Fin.cases with
        | zero => exact absurd rfl hne'.2
        | succ j =>
          rw [hc.bijOn_collapse.injOn hy (hmark _) (hv.trans (hnum_r j).symm)]
          exact (standardNumbering _ _).2
  have hray : ∀ (y : (standardSphere (m + n)).points)
      (x : ((standardSphere (m + 1)).union (standardSphere (n + 1))).points), cl y.1 = x.1 →
      ∃ D : TangentSpace (𝓡 2) (y : (standardSphere (m + n)).surface.carrier) ≃ₗ[ℝ]
          TangentSpace (𝓡 2)
            (x : ((standardSphere (m + 1)).union (standardSphere (n + 1))).surface.carrier),
        (∀ v, D v = mfderiv (𝓡 2) (𝓡 2) cl y.1 v) ∧
          Module.Ray.map D ((standardSphere (m + n)).ray y) =
            ((standardSphere (m + 1)).union (standardSphere (n + 1))).ray x := by
    rintro y x hyx
    obtain ⟨j, rfl⟩ := (standardNumbering (m + n)).surjective y
    let L : E2 ≃L[ℝ] E2 :=
      (hc.isLocalDiffeomorphAt_collapse _ (hmark j)).mfderivToContinuousLinearEquiv (by simp)
    refine ⟨L.toLinearEquiv, fun v => rfl, ?_⟩
    rw [standardSphere_ray]
    induction j using Fin.addCases with
    | left j =>
      obtain rfl : x = sumInl _ _ (standardNumbering (m + 1) j.castSucc) :=
        Subtype.ext (hyx.symm.trans (hnum_l j))
      obtain ⟨q, hq, hAq, hfq⟩ := hl j
      have hev : cl =ᶠ[𝓝 (standardPoint (m + n) (Fin.castAdd n j))]
          Sum.inl ∘ (f.symm.trans A) := by
        filter_upwards [((isOpen_farCap (1 / 2)).preimage f.symm.continuous).mem_nhds
          (show f.symm (standardPoint (m + n) (Fin.castAdd n j)) ∈ farCap (1 / 2) by
            rwa [← hfq, f.symm_apply_apply])] with z hz
        exact hkeepl z hz
      obtain ⟨c, hc0, hcv⟩ := (hf.trans hA).exists_mfderiv_standardVector
        (i := Fin.castAdd n j) (j := j.castSucc) (by
          show A (f.symm _) = _
          rw [← hfq, f.symm_apply_apply, hAq])
      refine (map_rayOfNeZero _ (standardVector_ne_zero _ _) (standardVector_ne_zero _ _) hc0
        ?_).trans (standardSphere_ray (m + 1) j.castSucc).symm
      refine Eq.trans ?_ hcv
      show (mfderiv (𝓡 2) (𝓡 2) cl _ _ : E2) = _
      rw [hev.mfderiv_eq]
      exact DFunLike.congr_fun (Manifold.mfderiv_inl_comp (f.symm.trans A) _) _
    | right j =>
      obtain rfl : x = sumInr _ _ (standardNumbering (n + 1) j.succ) :=
        Subtype.ext (hyx.symm.trans (hnum_r j))
      obtain ⟨q, hq, hBq, hfq⟩ := hr j
      have hev : cl =ᶠ[𝓝 (standardPoint (m + n) (Fin.natAdd m j))]
          Sum.inr ∘ (f.symm.trans ((polarTurn Real.pi).trans B)) := by
        filter_upwards [((isOpen_farCap (1 / 2)).preimage
          ((polarTurn Real.pi).continuous.comp f.symm.continuous)).mem_nhds
          (show polarTurn Real.pi (f.symm (standardPoint (m + n) (Fin.natAdd m j))) ∈
              farCap (1 / 2) by
            rwa [← hfq, f.symm_apply_apply, polarTurn_pi_polarTurn_pi])] with z hz
        exact hkeepr z hz
      obtain ⟨c, hc0, hcv⟩ := (hf.trans ((isUpright_polarTurn Real.pi).trans hB)
        ).exists_mfderiv_standardVector (i := Fin.natAdd m j) (j := j.succ) (by
          show B (polarTurn Real.pi (f.symm _)) = _
          rw [← hfq, f.symm_apply_apply, polarTurn_pi_polarTurn_pi, hBq])
      refine (map_rayOfNeZero _ (standardVector_ne_zero _ _) (standardVector_ne_zero _ _) hc0
        ?_).trans (standardSphere_ray (n + 1) j.succ).symm
      refine Eq.trans ?_ hcv
      show (mfderiv (𝓡 2) (𝓡 2) cl _ _ : E2) = _
      rw [hev.mfderiv_eq]
      exact DFunLike.congr_fun
        (Manifold.mfderiv_inr_comp (f.symm.trans ((polarTurn Real.pi).trans B)) _) _
  obtain ⟨G, hG, hGs⟩ := CurveGlueing.IsCutAlong.exists_glueing_of hc one_lt_two
    (fun x => hloc x) hinj.injOn (p := cutLeft m n) (q := cutRight m n) hit hif
    (Dp := ((hc.isLocalDiffeomorphAt_disc true 0 h0).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv) (fun v => rfl)
    (hray0 true _ hit _ (fun v => rfl) rfl)
    (Dq := ((hc.isLocalDiffeomorphAt_disc false 0 h0).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv) (fun v => rfl)
    (hray0 false _ hif _ (fun v => rfl) rfl)
    (S' := standardSphere (m + n)) hpts hray hk (Submodule.ext fun v => by
      rw [Subsingleton.elim
        (α := singularCohomologyB ℤ (standardSphere (m + n)).surface.carrier ℤ 1) v 0]
      simp)
  exact ⟨_, G, hG, hGs.trans hcirc, fun j => (congrFun hG _).trans (hnum_l j),
    fun j => (congrFun hG _).trans (hnum_r j)⟩

end FarTopology.ConformalBlocks

end
