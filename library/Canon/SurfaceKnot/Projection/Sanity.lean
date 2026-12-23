/-
Tests for the projection of a surface-knot, its normal and general position.
-/
import Canon.SurfaceKnot.Projection
import Canon.SurfaceKnot.Basic.Sanity
import Canon.Lemmas.SurfaceKnot.ThreeSpheres
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the projection of surface-knots

Round, twisted, folded and cubed spheres, sheets with three and with four points over one, and
three spheres through a point, whose projection is generic with transverse triple points.
-/

noncomputable section

namespace SurfaceKnot

namespace ProjectionSanity

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Manifold BasicSanity Module

attribute [local instance] fact_finrank_euclideanSpace_succ

/-- The differential of the inclusion of the sphere, on coordinate vectors. -/
abbrev dIncl (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mvfderiv (𝓡 2) Subtype.val a

/-- The projection keeps the first three coordinates. -/
theorem projection_apply (p : EuclideanSpace ℝ (Fin 4)) : projection p = !₂[p 0, p 1, p 2] := by
  ext i
  fin_cases i <;> rfl

/-- The differential of the inclusion, as the derivative in the chart. -/
theorem dIncl_eq (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    DifferentiableAt ℝ (Subtype.val ∘ (extChartAt (𝓡 2) a).symm) (extChartAt (𝓡 2) a a) ∧
      dIncl a =
        fderiv ℝ (Subtype.val ∘ (extChartAt (𝓡 2) a).symm) (extChartAt (𝓡 2) a a) := by
  have h := mdifferentiableAt_coe_sphere (n := 2) a
  refine ⟨?_, ?_⟩
  · have := h.differentiableWithinAt_writtenInExtChartAt
    simpa [writtenInExtChartAt, chartAt_self_eq, differentiableWithinAt_univ, Function.comp_def] using this
  · rw [show dIncl a = mvfderiv (𝓡 2) Subtype.val a from rfl, h.mvfderiv]
    simp [writtenInExtChartAt, chartAt_self_eq, fderivWithin_univ, Function.comp_def]

/-- The differential of the projection of a surface-knot of the sphere given by a map of `ℝ³`. -/
theorem shadowDeriv_eq (K : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hK : ∀ a, K.shadow a = g a.1)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hg : DifferentiableAt ℝ g a.1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    K.shadowDeriv a v = fderiv ℝ g a.1 (dIncl a v) := by
  obtain ⟨h1, h2⟩ := dIncl_eq a
  have h3 : (extChartAt (𝓡 2) a).symm (extChartAt (𝓡 2) a a) = a :=
    extChartAt_to_inv a
  have e : K.localShadow a = g ∘ (Subtype.val ∘ (extChartAt (𝓡 2) a).symm) :=
    funext fun z => hK _
  rw [shadowDeriv, e, fderiv_comp _ (by rwa [Function.comp_apply, h3]) h1, Function.comp_apply,
    h3, ← h2]
  rfl

/-- The inclusion of the sphere has an injective differential. -/
theorem dIncl_injective (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Function.Injective (dIncl a) :=
  injective_mvfderiv_subtypeVal_sphere a

/-- The projection of the round sphere is the round sphere. -/
theorem shadow_flatSphere (c : ℝ) (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (flatSphere c).shadow a = a.1 := by
  ext i
  rw [shadow, projection_apply, flatSphere_apply]
  fin_cases i <;> rfl

/-- The height of the round sphere. -/
theorem height_flatSphere (c : ℝ) (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (flatSphere c).height a = c := by
  rw [height, flatSphere_apply]
  rfl

/-- The differential of the projection of the round sphere is that of the inclusion. -/
theorem shadowDeriv_flatSphere (c : ℝ) (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v : EuclideanSpace ℝ (Fin 2)) : (flatSphere c).shadowDeriv a v = dIncl a v := by
  rw [shadowDeriv_eq _ _ (shadow_flatSphere c) a differentiableAt_id, fderiv_id]
  rfl

/-- The coordinate vectors at a point of the sphere, preceded by the point, are independent. -/
theorem det_ne_zero (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![a.1, dIncl a (EuclideanSpace.single 0 1), dIncl a (EuclideanSpace.single 1 1)] ≠ 0 := by
  intro h
  refine sphereForm_ne_zero 2 a ?_
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) a) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)
  have hb : ∀ j : Fin 2, b (finCongr finrank_euclideanSpace_fin.symm j) =
      EuclideanSpace.single j (1 : ℝ) := fun j =>
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex_apply _ _).trans
      ((congrArg _ (Equiv.symm_apply_apply _ _)).trans (by simp))
  rw [(sphereForm 2 a).eq_smul_basis_det b]
  suffices e : sphereForm 2 a b = 0 by rw [e, zero_smul]
  refine Eq.trans (congrArg (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (funext fun i => ?_)) h
  fin_cases i
  · rfl
  · exact congrArg (dIncl a) (hb 0)
  · exact congrArg (dIncl a) (hb 1)

open Classical in
/-- The normal at a point of the sphere, for either orientation of the coordinate vectors. -/
theorem normal_eq (K : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hK : K.orientation = sphereOrientation 2)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    K.normal a = (if 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![a.1, dIncl a (EuclideanSpace.single 0 1), dIncl a (EuclideanSpace.single 1 1)]
      then (1 : ℝ) else -1) •
      (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (crossProduct (⇑(K.shadowDeriv a (EuclideanSpace.single 0 1)))
          (⇑(K.shadowDeriv a (EuclideanSpace.single 1 1)))) := by
  unfold normal
  congr 1
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) a) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)
  have hb : ∀ j : Fin 2, b (finCongr finrank_euclideanSpace_fin.symm j) =
      EuclideanSpace.single j (1 : ℝ) := fun j =>
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex_apply _ _).trans
      ((congrArg _ (Equiv.symm_apply_apply _ _)).trans (by simp))
  refine if_congr ?_ rfl rfl
  rw [hK]
  refine Iff.trans ?_ ((sphereOrientation_positive_basis_iff 2 a b).trans (iff_of_eq ?_))
  · have e : b.orientation = (_root_.Orientation.reindex ℝ (TangentSpace (𝓡 2) a)
        (finCongr finrank_euclideanSpace_fin)).symm
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation) :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation_reindex _
    rw [e]
    exact (Equiv.eq_symm_apply _).symm.trans eq_comm
  · congr 2
    funext i
    fin_cases i
    · rfl
    · exact congrArg (dIncl a) (hb 0)
    · exact congrArg (dIncl a) (hb 1)

/-- The normal of the outwardly oriented round sphere points outwards. -/
theorem normal_flatSphere (c : ℝ) (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    0 < ⟪a.1, (flatSphere c).normal a⟫ := by
  rw [normal_eq _ rfl, shadowDeriv_flatSphere, shadowDeriv_flatSphere, real_inner_smul_right]
  have hd : ⟪a.1, (EuclideanSpace.equiv (Fin 3) ℝ).symm
      (crossProduct (⇑(dIncl a (EuclideanSpace.single 0 1)))
        (⇑(dIncl a (EuclideanSpace.single 1 1))))⟫ =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![a.1, dIncl a (EuclideanSpace.single 0 1), dIncl a (EuclideanSpace.single 1 1)] := by
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp [PiLp.inner_apply, Fin.sum_univ_three, cross_apply, Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    ring
  rw [hd]
  rcases lt_or_gt_of_ne (det_ne_zero a) with h | h
  · rw [if_neg (not_lt.2 h.le)]
    linarith
  · rw [if_pos h]
    linarith

/-- The projection of the round sphere is generic. -/
theorem hasGenericProjection_flatSphere (c : ℝ) : (flatSphere c).HasGenericProjection := by
  have hinj : Function.Injective (flatSphere c).shadow := fun a b h => Subtype.ext <| by
    rwa [shadow_flatSphere, shadow_flatSphere] at h
  intro x
  constructor
  · intro a _
    left
    intro v w h
    rw [shadowDeriv_flatSphere, shadowDeriv_flatSphere] at h
    exact dIncl_injective a h
  · exact fun a b ha hb _ => hinj (hb.trans ha.symm)
  · exact fun a b hab ha hb => absurd (hinj (ha.trans hb.symm)) hab
  · exact fun a b _ hab _ _ ha hb _ => absurd (hinj (ha.trans hb.symm)) hab
  · exact fun p hp h => absurd (hp (hinj ((h 0).trans (h 1).symm))) (by decide)

/-- The round sphere has no points over others. -/
theorem overPoints_flatSphere (c : ℝ) (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (flatSphere c).overPoints a = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun b h => ?_
  have := h.2
  rw [height_flatSphere, height_flatSphere] at this
  exact lt_irrefl c this

/-- The differential of the inclusion takes values orthogonal to the point. -/
theorem inner_dIncl (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v : EuclideanSpace ℝ (Fin 2)) : ⟪a.1, dIncl a v⟫ = 0 := by
  have h : dIncl a v ∈ (ℝ ∙ a.1)ᗮ := range_mvfderiv_subtypeVal (n := 2) a ▸ ⟨v, rfl⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h

/-- Every vector orthogonal to a point of the sphere is a value of the differential there. -/
theorem exists_dIncl_eq (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (u : EuclideanSpace ℝ (Fin 3)) (hu : ⟪a.1, u⟫ = 0) : ∃ v, dIncl a v = u :=
  exists_mfderiv_coe_sphere_eq (n := 2) a hu

/-! ### The normal -/

/-- The normal is orthogonal to the projected surface. -/
theorem inner_normal_shadowDeriv {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] [CompactSpace M]
    [T2Space M] (K : SurfaceKnot M) (a : M) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪K.normal a, K.shadowDeriv a v⟫ = 0 := by
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  rw [hv, map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, normal, real_inner_smul_left, real_inner_smul_left]
  generalize K.shadowDeriv a (EuclideanSpace.single 0 1) = p
  generalize K.shadowDeriv a (EuclideanSpace.single 1 1) = q
  split_ifs <;> simp [PiLp.inner_apply, Fin.sum_univ_three, cross_apply] <;> ring

/-- The normal is not zero where the projection is an immersion. -/
theorem normal_ne_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] [CompactSpace M]
    [T2Space M] (K : SurfaceKnot M) (a : M) (h : Function.Injective (K.shadowDeriv a)) :
    K.normal a ≠ 0 := by
  intro e
  rw [normal, smul_eq_zero, EmbeddingLike.map_eq_zero_iff] at e
  replace e := e.resolve_left (by split_ifs <;> norm_num)
  refine (crossProduct_ne_zero_iff_linearIndependent.2 ?_) e
  refine LinearIndependent.pair_iff.2 fun r t hrt => ?_
  have h0 : r • EuclideanSpace.single 0 (1 : ℝ) + t • EuclideanSpace.single 1 (1 : ℝ) =
      (0 : EuclideanSpace ℝ (Fin 2)) := h <| by
    rw [map_add, map_smul, map_smul, map_zero]
    ext i
    exact congrFun hrt i
  have h' := fun i => congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z i) h0
  exact ⟨by simpa using h' 0, by simpa using h' 1⟩

/-! ### A sphere with two branch points -/

/-- The map of `ℝ³` behind the twisted sphere. -/
def twistedMap (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[p 0, p 1, p 0 * p 2, p 2]

/-- The twisted sphere: its projection is the sphere squeezed by `(x, y, z) ↦ (x, y, xz)`, with a
double segment that ends in two branch points. -/
def twistedSphere : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  orientation := sphereOrientation 2
  toFun a := twistedMap a
  contMDiff := by
    have h : ContDiff ℝ ∞ twistedMap := by
      refine contDiff_euclidean.2 fun i => ?_
      fin_cases i <;> simp [twistedMap] <;> fun_prop
    exact h.contMDiff.comp contMDiff_coe_sphere
  injective a b h := by
    have h' := fun i => congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z i) h
    ext i
    fin_cases i
    · simpa [twistedMap] using h' 0
    · simpa [twistedMap] using h' 1
    · simpa [twistedMap] using h' 3
  mfderiv_injective a := by
    let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x => !₂[x 0, x 1, x 3]
          map_add' := fun x y => by ext i; fin_cases i <;> simp
          map_smul' := fun r x => by ext i; fin_cases i <;> simp }
    have hL : (L : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3)) ∘ twistedMap = id := by
      funext p
      ext i
      fin_cases i <;> simp [L, twistedMap]
    have hd : DifferentiableAt ℝ twistedMap a.1 := by
      refine differentiableAt_euclidean.2 fun i => ?_
      fin_cases i <;> simp [twistedMap] <;> fun_prop
    have e := fderiv_comp a.1 L.differentiableAt hd
    rw [hL, fderiv_id, L.fderiv] at e
    rw [mfderiv_comp_coe_sphere (n := 2) twistedMap a hd]
    refine Function.Injective.comp (g := ⇑(fderiv ℝ twistedMap a.1)) (fun u w huw => ?_)
      (injective_mvfderiv_subtypeVal_sphere a)
    exact (DFunLike.congr_fun e u).trans
      ((congrArg L huw).trans (DFunLike.congr_fun e w).symm)

/-- The projection of the twisted sphere. -/
theorem shadow_twistedSphere (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    twistedSphere.shadow a = !₂[a.1 0, a.1 1, a.1 0 * a.1 2] := by
  rw [shadow, projection_apply]
  ext i
  fin_cases i <;> rfl

/-- The height of the twisted sphere. -/
theorem height_twistedSphere (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    twistedSphere.height a = a.1 2 := rfl

/-- The differential of the projection of the twisted sphere. -/
theorem shadowDeriv_twistedSphere (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    twistedSphere.shadowDeriv a v = !₂[dIncl a v 0, dIncl a v 1,
      dIncl a v 0 * a.1 2 + a.1 0 * dIncl a v 2] := by
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p => !₂[p 0, p 1, p 0 * p 2]
  have hd : DifferentiableAt ℝ g a.1 := by
    refine differentiableAt_euclidean.2 fun i => ?_
    fin_cases i <;> simp [g] <;> fun_prop
  rw [shadowDeriv_eq _ g shadow_twistedSphere a hd, ← hd.lineDeriv_eq_fderiv, lineDeriv]
  generalize dIncl a v = u
  have hfun : (fun t : ℝ => g (a.1 + t • u)) = fun t =>
      g a.1 + t • (!₂[u 0, u 1, u 0 * a.1 2 + a.1 0 * u 2] : EuclideanSpace ℝ (Fin 3)) +
        t ^ 2 • (!₂[0, 0, u 0 * u 2] : EuclideanSpace ℝ (Fin 3)) := by
    funext t
    ext i
    fin_cases i <;> simp [g] <;> ring
  rw [hfun]
  refine HasDerivAt.deriv ?_
  simpa using (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add (g a.1)).fun_add
    ((hasDerivAt_pow 2 (0 : ℝ)).smul_const _)

/-- A point on the sphere has coordinates with squares that sum to one. -/
theorem sum_sq (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    a.1 0 * a.1 0 + a.1 1 * a.1 1 + a.1 2 * a.1 2 = 1 := by
  have := EuclideanSpace.norm_sq_eq a.1
  rw [norm_eq_of_mem_sphere] at this
  simp [Fin.sum_univ_three] at this
  nlinarith [this]

/-- The projection of the twisted sphere is an immersion away from `(0, ±1, 0)`. -/
theorem injective_shadowDeriv_twistedSphere
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (ha : a.1 0 ≠ 0 ∨ a.1 2 ≠ 0) :
    Function.Injective (twistedSphere.shadowDeriv a) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => dIncl_injective a (Eq.trans ?_ (map_zero _).symm)
  rw [shadowDeriv_twistedSphere] at hv
  have h' := fun i => congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z i) hv
  have h0 : dIncl a v 0 = 0 := by simpa using h' 0
  have h1 : dIncl a v 1 = 0 := by simpa using h' 1
  have h2 : a.1 0 * dIncl a v 2 = 0 := by simpa [h0] using h' 2
  have h3 : a.1 2 * dIncl a v 2 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_three, h0, h1, mul_comm] using inner_dIncl a v
  have h4 : dIncl a v 2 = 0 := by
    rcases ha with h | h
    · exact (mul_eq_zero.1 h2).resolve_left h
    · exact (mul_eq_zero.1 h3).resolve_left h
  ext i
  fin_cases i <;> simp [h0, h1, h4]

/-- A second derivative of a function of two variables. -/
def second (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (z v w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ φ y w) z v

/-- The derivative of a derivative exists for smooth functions. -/
theorem differentiableAt_fderiv_apply {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiffAt ℝ ∞ φ z) (w : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun y => fderiv ℝ φ y w) z :=
  ((hφ.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).clm_apply
    contDiffAt_const).differentiableAt one_ne_zero

/-- The product rule for second derivatives. -/
theorem second_mul {φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ ∞ φ z) (hψ : ContDiffAt ℝ ∞ ψ z) (v w : EuclideanSpace ℝ (Fin 2)) :
    second (fun y => φ y * ψ y) z v w = fderiv ℝ φ z v * fderiv ℝ ψ z w + φ z * second ψ z v w +
      (fderiv ℝ ψ z v * fderiv ℝ φ z w + ψ z * second φ z v w) := by
  have hφ' : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ φ y :=
    ((hφ.of_le (m := 1) (by simp)).eventually (by simp)).mono
      fun y h => h.differentiableAt one_ne_zero
  have hψ' : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ ψ y :=
    ((hψ.of_le (m := 1) (by simp)).eventually (by simp)).mono
      fun y h => h.differentiableAt one_ne_zero
  have he : (fun y => fderiv ℝ (fun y => φ y * ψ y) y w) =ᶠ[𝓝 z]
      fun y => φ y * fderiv ℝ ψ y w + ψ y * fderiv ℝ φ y w := by
    filter_upwards [hφ', hψ'] with y h1 h2
    simp [fderiv_fun_mul h1 h2]
  unfold second
  rw [he.fderiv_eq, fderiv_fun_add (hφ'.self_of_nhds.fun_mul (differentiableAt_fderiv_apply hψ w))
    (hψ'.self_of_nhds.fun_mul (differentiableAt_fderiv_apply hφ w)),
    fderiv_fun_mul hφ'.self_of_nhds (differentiableAt_fderiv_apply hψ w),
    fderiv_fun_mul hψ'.self_of_nhds (differentiableAt_fderiv_apply hφ w)]
  simp
  ring

/-- A coordinate of the second differential is a second derivative of that coordinate. -/
theorem shadowHessian_apply (K : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hK : ContDiffAt ℝ ∞ (K.localShadow a) (extChartAt (𝓡 2) a a))
    (v w : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    K.shadowHessian a v w i =
      second (fun y => K.localShadow a y i) (extChartAt (𝓡 2) a a) v w := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hd : ∀ᶠ y in 𝓝 (extChartAt (𝓡 2) a a), DifferentiableAt ℝ (K.localShadow a) y :=
    ((hK.of_le (m := 1) (by simp)).eventually (by simp)).mono
      fun y h => h.differentiableAt one_ne_zero
  have h2 : DifferentiableAt ℝ (fderiv ℝ (K.localShadow a)) (extChartAt (𝓡 2) a a) :=
    (hK.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero
  have he : (fun y => fderiv ℝ (fun y => K.localShadow a y i) y w) =ᶠ[𝓝 (extChartAt (𝓡 2) a a)]
      fun y => L (fderiv ℝ (K.localShadow a) y w) := by
    filter_upwards [hd] with y hy
    show fderiv ℝ (L ∘ K.localShadow a) y w = _
    rw [fderiv_comp y L.differentiableAt hy, L.fderiv]
    rfl
  unfold second
  rw [he.fderiv_eq]
  have h3 : HasFDerivAt (fun y => fderiv ℝ (K.localShadow a) y w)
      ((ContinuousLinearMap.apply ℝ _ w).comp (K.shadowHessian a)) (extChartAt (𝓡 2) a a) :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) w).hasFDerivAt.comp _ h2.hasFDerivAt
  rw [show fderiv ℝ (fun y => L (fderiv ℝ (K.localShadow a) y w)) (extChartAt (𝓡 2) a a) = _ from
    (L.hasFDerivAt.comp (extChartAt (𝓡 2) a a) h3).fderiv]
  rfl

/-- The twisted sphere has a Whitney umbrella at the points `(0, ±1, 0)`. -/
theorem isWhitneyUmbrella_twistedSphere (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (h0 : a.1 0 = 0) (h2 : a.1 2 = 0) : twistedSphere.IsWhitneyUmbrella a := by
  have h1 : a.1 1 * a.1 1 = 1 := by simpa [h0, h2] using sum_sq a
  obtain ⟨v, hv⟩ := exists_dIncl_eq a (EuclideanSpace.single 2 1)
    (by simp [EuclideanSpace.inner_single_right, h2])
  obtain ⟨w, hw⟩ := exists_dIncl_eq a (EuclideanSpace.single 0 1)
    (by simp [EuclideanSpace.inner_single_right, h0])
  obtain ⟨hσd, hσe⟩ := dIncl_eq a
  let φ : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i y => ((extChartAt (𝓡 2) a).symm y).1 i
  let z := extChartAt (𝓡 2) a a
  have hz : ∀ i, φ i z = a.1 i := fun i => by
    simp only [φ, z, extChartAt_to_inv]
  have hσ : ContDiffAt ℝ ∞
      (fun y => ((extChartAt (𝓡 2) a).symm y).1) z := by
    have := (contMDiffAt_iff.1 (contMDiff_coe_sphere (m := ∞) (n := 2) a)).2
    simpa [z, chartAt_self_eq, contDiffWithinAt_univ, Function.comp_def] using this
  have hφ : ∀ i, ContDiffAt ℝ ∞ (φ i) z := fun i => contDiffAt_euclidean.1 hσ i
  have hd : ∀ i u, fderiv ℝ (φ i) z u = dIncl a u i := fun i u => by
    rw [hσe]
    show fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) i ∘ (Subtype.val ∘ (extChartAt (𝓡 2) a).symm)) z u = _
    rw [fderiv_comp _ (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt hσd,
      ContinuousLinearMap.fderiv]
    rfl
  have hF : ∀ y, twistedSphere.localShadow a y = !₂[φ 0 y, φ 1 y, φ 0 y * φ 2 y] :=
    fun y => shadow_twistedSphere _
  have hK : ContDiffAt ℝ ∞ (twistedSphere.localShadow a) z := by
    refine contDiffAt_euclidean.2 fun i => ?_
    fin_cases i <;> simp only [hF]
    · exact hφ 0
    · exact hφ 1
    · exact (hφ 0).mul (hφ 2)
  have hH : ∀ (i : Fin 3) u u', twistedSphere.shadowHessian a u u' i =
      second (fun y => (!₂[φ 0 y, φ 1 y, φ 0 y * φ 2 y] : EuclideanSpace ℝ (Fin 3)) i) z u u' :=
    fun i u u' => by
      rw [shadowHessian_apply twistedSphere a hK]
      simp only [hF]
      rfl
  have hA : twistedSphere.shadowHessian a v v 2 = 0 := by
    rw [hH]
    simp [second_mul (hφ 0) (hφ 2), hd, hz, h0, h2, hv]
  have hB : twistedSphere.shadowHessian a v w 2 = 1 := by
    rw [hH]
    simp [second_mul (hφ 0) (hφ 2), hd, hz, h0, h2, hv, hw]
  have hone : second (fun y => φ 1 y * φ 1 y + φ 0 y * φ 0 y + φ 2 y * φ 2 y) z v v = 0 := by
    have : (fun y => φ 1 y * φ 1 y + φ 0 y * φ 0 y + φ 2 y * φ 2 y) = fun _ => (1 : ℝ) :=
      funext fun y => by linarith [sum_sq ((extChartAt (𝓡 2) a).symm y)]
    simp [second, this]
  have hadd : ∀ {f g : EuclideanSpace ℝ (Fin 2) → ℝ}, ContDiffAt ℝ ∞ f z → ContDiffAt ℝ ∞ g z →
      second (fun y => f y + g y) z v v = second f z v v + second g z v v := by
    intro f g hf hg
    have hf' : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y :=
      ((hf.of_le (m := 1) (by simp)).eventually (by simp)).mono
        fun y h => h.differentiableAt one_ne_zero
    have hg' : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ g y :=
      ((hg.of_le (m := 1) (by simp)).eventually (by simp)).mono
        fun y h => h.differentiableAt one_ne_zero
    have he : (fun y => fderiv ℝ (fun y => f y + g y) y v) =ᶠ[𝓝 z]
        fun y => fderiv ℝ f y v + fderiv ℝ g y v := by
      filter_upwards [hf', hg'] with y p q
      simp [fderiv_fun_add p q]
    unfold second
    rw [he.fderiv_eq, fderiv_fun_add (differentiableAt_fderiv_apply hf v)
      (differentiableAt_fderiv_apply hg v)]
    rfl
  rw [hadd (((hφ 1).mul (hφ 1)).add ((hφ 0).mul (hφ 0))) ((hφ 2).mul (hφ 2)),
    hadd ((hφ 1).mul (hφ 1)) ((hφ 0).mul (hφ 0)), second_mul (hφ 1) (hφ 1),
    second_mul (hφ 0) (hφ 0), second_mul (hφ 2) (hφ 2)] at hone
  simp [hd, hz, h0, h2, hv] at hone
  have hC : twistedSphere.shadowHessian a v v 1 ≠ 0 := by
    rw [hH]
    intro e
    simp at e
    rw [e] at hone
    norm_num at hone
  refine ⟨v, w, ?_, ?_⟩
  · rw [shadowDeriv_twistedSphere, hv]
    ext i
    fin_cases i <;> simp [h0]
  · rw [shadowDeriv_twistedSphere, hw, Fintype.linearIndependent_iff]
    intro c hc
    have h' := fun i => congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x i) hc
    have e2 := h' 2
    simp [Fin.sum_univ_three, hA, hB, h2] at e2
    have e1 := h' 1
    simp [Fin.sum_univ_three, e2, hC] at e1
    have e0 := h' 0
    simp [Fin.sum_univ_three, e2, e1] at e0
    intro i
    fin_cases i <;> assumption

/-- The double segment of the twisted sphere: the normals of the two sheets are independent. -/
theorem double_twistedSphere (a b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hab : a ≠ b)
    (h : twistedSphere.shadow a = twistedSphere.shadow b) :
    a.1 0 = 0 ∧ a.1 1 = b.1 1 ∧ a.1 2 = -b.1 2 ∧ a.1 2 ≠ 0 := by
  rw [shadow_twistedSphere, shadow_twistedSphere] at h
  have h' := fun i => congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z i) h
  have e0 : a.1 0 = b.1 0 := by simpa using h' 0
  have e1 : a.1 1 = b.1 1 := by simpa using h' 1
  have e2 : a.1 0 * a.1 2 = b.1 0 * b.1 2 := by simpa using h' 2
  have hne : a.1 2 ≠ b.1 2 := fun e => hab (Subtype.ext (PiLp.ext fun i => by
    fin_cases i
    · exact e0
    · exact e1
    · exact e))
  have ha : a.1 0 = 0 := by
    rw [← e0, ← sub_eq_zero, ← mul_sub, mul_eq_zero, sub_eq_zero] at e2
    exact e2.resolve_right hne
  have hsq : (a.1 2 - b.1 2) * (a.1 2 + b.1 2) = 0 := by
    have p := sum_sq a
    have q := sum_sq b
    rw [← e0, ← e1] at q
    linear_combination p - q
  have hsum := (mul_eq_zero.1 hsq).resolve_left (sub_ne_zero.2 hne)
  refine ⟨ha, e1, eq_neg_of_add_eq_zero_left hsum, fun e => hne ?_⟩
  linarith

/-- The projection of the twisted sphere is generic. -/
theorem hasGenericProjection_twistedSphere : twistedSphere.HasGenericProjection := by
  intro x
  have htwo : ∀ a b c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, a ≠ b → b ≠ c → a ≠ c →
      twistedSphere.shadow a = twistedSphere.shadow b →
        twistedSphere.shadow b ≠ twistedSphere.shadow c := by
    intro a b c hab hbc hac h1 h2
    obtain ⟨ha, -, hz, hn⟩ := double_twistedSphere a b hab h1
    obtain ⟨-, -, hz', -⟩ := double_twistedSphere b c hbc h2
    obtain ⟨-, -, hz'', -⟩ := double_twistedSphere a c hac (h1.trans h2)
    exact hn (by linarith)
  constructor
  · intro a _
    by_cases h : a.1 0 ≠ 0 ∨ a.1 2 ≠ 0
    · exact .inl (injective_shadowDeriv_twistedSphere a h)
    · simp only [not_or, not_not] at h
      exact .inr (isWhitneyUmbrella_twistedSphere a h.1 h.2)
  · intro a b ha hb hni
    by_contra hba
    obtain ⟨-, -, -, hn⟩ := double_twistedSphere a b (Ne.symm hba) (ha.trans hb.symm)
    exact hni (injective_shadowDeriv_twistedSphere a (.inr hn))
  · intro a b hab ha hb
    have h := ha.trans hb.symm
    obtain ⟨a0, e1, e2, hn⟩ := double_twistedSphere a b hab h
    obtain ⟨b0, -, -, hn'⟩ := double_twistedSphere b a (Ne.symm hab) h.symm
    have key : ∀ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, c.1 0 = 0 → c.1 2 ≠ 0 →
        ∃ l : ℝ, l ≠ 0 ∧ twistedSphere.normal c = l • !₂[-c.1 2, 0, 1] := by
      intro c c0 c2
      obtain ⟨v, hv⟩ := exists_dIncl_eq c (EuclideanSpace.single 0 1)
        (by simp [EuclideanSpace.inner_single_right, c0])
      obtain ⟨w, hw⟩ := exists_dIncl_eq c !₂[0, c.1 2, -c.1 1]
        (by simp [PiLp.inner_apply, Fin.sum_univ_three, c0]; ring)
      have p := inner_normal_shadowDeriv twistedSphere c v
      have q := inner_normal_shadowDeriv twistedSphere c w
      rw [shadowDeriv_twistedSphere, hv] at p
      rw [shadowDeriv_twistedSphere, hw] at q
      simp [PiLp.inner_apply, Fin.sum_univ_three, c0] at p q
      refine ⟨twistedSphere.normal c 2, fun e => normal_ne_zero twistedSphere c
        (injective_shadowDeriv_twistedSphere c (.inr c2)) ?_, ?_⟩
      · ext i
        fin_cases i <;> simp_all
      · ext i
        fin_cases i <;> simp_all
        linarith
    obtain ⟨l, hl, hla⟩ := key a a0 hn
    obtain ⟨m, hm, hmb⟩ := key b b0 hn'
    rw [hla, hmb, LinearIndependent.pair_iff]
    intro r t hrt
    have h' := fun i => congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z i) hrt
    have p := h' 0
    have q := h' 2
    simp [show b.1 2 = -a.1 2 by linarith] at p q
    have hm' : t * m = 0 := by
      have : 2 * (t * m) * a.1 2 = 0 := by linear_combination p + a.1 2 * q
      simpa [hn] using this
    refine ⟨?_, (mul_eq_zero.1 hm').resolve_right hm⟩
    rw [hm', add_zero] at q
    exact (mul_eq_zero.1 q).resolve_right hl
  · intro a b c hab hbc hac ha hb hc
    exact absurd (hb.trans hc.symm) (htwo a b c hab hbc hac (ha.trans hb.symm))
  · intro p hp h
    exact htwo (p 0) (p 1) (p 2) (hp.ne (by decide)) (hp.ne (by decide)) (hp.ne (by decide))
      ((h 0).trans (h 1).symm) ((h 1).trans (h 2).symm)

/-- The points of the twisted sphere below others are those of the lower half of the double
segment. -/
theorem mem_underPoints_twistedSphere (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    a ∈ twistedSphere.underPoints ↔ a.1 0 = 0 ∧ a.1 2 < 0 := by
  constructor
  · rintro ⟨b, hb, hlt⟩
    rw [height_twistedSphere, height_twistedSphere] at hlt
    have hab : a ≠ b := fun e => lt_irrefl _ (e ▸ hlt)
    obtain ⟨ha, -, hz, -⟩ := double_twistedSphere a b hab hb.symm
    exact ⟨ha, by linarith⟩
  · rintro ⟨h0, h2⟩
    refine ⟨⟨!₂[a.1 0, a.1 1, -a.1 2], ?_⟩, ?_, ?_⟩
    · simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, ← pow_two]
      have := sum_sq a
      nlinarith [this]
    · rw [shadow_twistedSphere, shadow_twistedSphere]
      ext i
      fin_cases i <;> simp [h0]
    · rw [height_twistedSphere, height_twistedSphere]
      have : a.1 2 < -a.1 2 := by linarith
      simpa using this

/-! ### A projection that is not generic -/

/-- The round sphere turned into the hyperplane `x₀ = 0`. -/
def foldedSphere : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  orientation := sphereOrientation 2
  toFun a := !₂[0, a.1 0, a.1 1, a.1 2]
  contMDiff := by
    have h : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
        (!₂[0, p 0, p 1, p 2] : EuclideanSpace ℝ (Fin 4)) := by
      refine contDiff_euclidean.2 fun i => ?_
      fin_cases i <;> simp <;> fun_prop
    exact h.contMDiff.comp contMDiff_coe_sphere
  injective a b h := by
    have h' := fun i => congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z i) h
    ext i
    fin_cases i
    · simpa using h' 1
    · simpa using h' 2
    · simpa using h' 3
  mfderiv_injective a := by
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x => !₂[0, x 0, x 1, x 2]
          map_add' := fun x y => by ext i; fin_cases i <;> simp
          map_smul' := fun r x => by ext i; fin_cases i <;> simp }
    rw [show (fun a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (!₂[0, a.1 0, a.1 1, a.1 2] : EuclideanSpace ℝ (Fin 4))) = fun a => L a.1 from rfl,
      mfderiv_comp_coe_sphere (n := 2) (fun x => L x) a L.differentiableAt, L.fderiv]
    refine Function.Injective.comp (g := ⇑L) (fun u w huw => ?_)
      (injective_mvfderiv_subtypeVal_sphere a)
    have h' := fun i => congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z i) huw
    ext i
    fin_cases i
    · simpa [L] using h' 1
    · simpa [L] using h' 2
    · simpa [L] using h' 3

/-- The sheets of the folded sphere over the origin touch. -/
theorem false_of_isGenericOver_foldedSphere (h : foldedSphere.IsGenericOver 0) : False := by
  let a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 2 1, by simp⟩
  let b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 2 (-1), by simp⟩
  have hab : a ≠ b := fun e => by
    have := congrArg (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => z.1 2) e
    norm_num [a, b] at this
  have hs : ∀ c, foldedSphere.shadow c = !₂[0, c.1 0, c.1 1] := fun c => by
    rw [shadow, projection_apply]
    ext i
    fin_cases i <;> rfl
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => !₂[0, x 0, x 1]
        map_add' := fun x y => by ext i; fin_cases i <;> simp
        map_smul' := fun r x => by ext i; fin_cases i <;> simp }
  have key : ∀ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, c.1 0 = 0 → c.1 1 = 0 →
      ∃ l : ℝ, foldedSphere.normal c = l • EuclideanSpace.single 0 1 := by
    intro c c0 c1
    obtain ⟨v, hv⟩ := exists_dIncl_eq c (EuclideanSpace.single 0 1)
      (by simp [EuclideanSpace.inner_single_right, c0])
    obtain ⟨w, hw⟩ := exists_dIncl_eq c (EuclideanSpace.single 1 1)
      (by simp [EuclideanSpace.inner_single_right, c1])
    have p := inner_normal_shadowDeriv foldedSphere c v
    have q := inner_normal_shadowDeriv foldedSphere c w
    rw [shadowDeriv_eq _ L hs c L.differentiableAt, L.fderiv, hv] at p
    rw [shadowDeriv_eq _ L hs c L.differentiableAt, L.fderiv, hw] at q
    simp [L, PiLp.inner_apply, Fin.sum_univ_three] at p q
    refine ⟨foldedSphere.normal c 0, ?_⟩
    ext i
    fin_cases i <;> simp [p, q]
  obtain ⟨l, hl⟩ := key a (by simp [a]) (by simp [a])
  obtain ⟨m, hm⟩ := key b (by simp [b]) (by simp [b])
  have hi := h.double a b hab (by ext i; fin_cases i <;> simp [hs, a]) (by ext i; fin_cases i <;> simp [hs, b])
  rw [hl, hm, LinearIndependent.pair_iff] at hi
  by_cases hl0 : l = 0
  · exact one_ne_zero (hi 1 0 (by simp [hl0])).1
  · exact hl0 (hi (-m) l (by rw [smul_smul, smul_smul, ← add_smul]; simp [mul_comm])).2

/-- The folded sphere has no generic projection. -/
theorem not_hasGenericProjection_foldedSphere : ¬ foldedSphere.HasGenericProjection := fun h =>
  false_of_isGenericOver_foldedSphere (h 0)

/-- General position holds over the origin for the round sphere and fails there for the folded
sphere. -/
theorem isGenericOver_origin (c : ℝ) : (flatSphere c).IsGenericOver 0 ∧
    ¬ foldedSphere.IsGenericOver 0 := by
  refine ⟨hasGenericProjection_flatSphere c 0, fun h => ?_⟩
  apply false_of_isGenericOver_foldedSphere h

/-- The sphere cubed in its third direction: one-to-one over `ℝ³`, with a circle of singular
points that are no umbrellas. -/
theorem not_hasGenericProjection_cubedSphere
    (K : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hK : K.toFun = fun a => !₂[a.1 0, a.1 1, a.1 2 ^ 3, a.1 2]) :
    ¬ K.HasGenericProjection := by
  intro h
  let a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p => !₂[p 0, p 1, p 2 ^ 3]
  have hs : ∀ c, K.shadow c = g c.1 := fun c => by
    rw [shadow, projection_apply, hK]
    ext i
    fin_cases i <;> rfl
  have hd : DifferentiableAt ℝ g a.1 := by
    refine differentiableAt_euclidean.2 fun i => ?_
    fin_cases i <;> simp [g] <;> fun_prop
  have h2 : ∀ v, (K.shadowDeriv a v) 2 = 0 := by
    intro v
    rw [shadowDeriv_eq K g hs a hd]
    generalize dIncl a v = u
    have e : fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) ∘ g) a.1 = 0 := by
      have hh : (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) ∘ g) =
          fun p => (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) p) ^ 3 := by
        funext p; simp [g]
      rw [hh, fderiv_fun_pow 3 (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt]
      simp [a]
    rw [fderiv_comp _ (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt hd,
      ContinuousLinearMap.fderiv] at e
    exact DFunLike.congr_fun e u
  have hz : ((extChartAt (𝓡 2) a).symm (extChartAt (𝓡 2) a a)).1 2 = 0 := by
    rw [extChartAt_to_inv]; simp [a]
  rcases (h (K.shadow a)).immersed_or_umbrella a rfl with hi | ⟨v, w, -, hli⟩
  · obtain ⟨v, hv⟩ := exists_dIncl_eq a (EuclideanSpace.single 2 1)
      (by simp [a, EuclideanSpace.inner_single_right])
    have h0 : K.shadowDeriv a v = K.shadowDeriv a 0 := by
      rw [map_zero]
      ext i
      fin_cases i
      all_goals
        rw [shadowDeriv_eq K g hs a hd, hv, ← hd.lineDeriv_eq_fderiv, lineDeriv]
        have hf : (fun t : ℝ => g (a.1 + t • EuclideanSpace.single 2 1)) = fun t =>
            g a.1 + t ^ 3 • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) := by
          funext t
          ext j
          fin_cases j <;> simp [g, a]
        rw [hf, (((hasDerivAt_pow 3 (0 : ℝ)).smul_const _).const_add (g a.1)).deriv]
        simp
    have := hi h0
    rw [this, map_zero] at hv
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) hv
  · have hK' : ContDiffAt ℝ ∞ (K.localShadow a) (extChartAt (𝓡 2) a a) := by
      have := (contMDiffAt_iff.1 (K.contMDiff a)).2
      have hP : ContDiffAt ℝ ∞ (K.toFun ∘ (extChartAt (𝓡 2) a).symm) (extChartAt (𝓡 2) a a) := by
        simpa [chartAt_self_eq, contDiffWithinAt_univ, Function.comp_def] using this
      exact projection.contDiff.contDiffAt.comp _ hP
    have hH : ∀ u u', K.shadowHessian a u u' 2 = 0 := by
      intro u u'
      rw [shadowHessian_apply K a hK']
      have hσ : ContDiffAt ℝ ∞ (fun y => ((extChartAt (𝓡 2) a).symm y).1 2)
          (extChartAt (𝓡 2) a a) := by
        have h1 := (contMDiffAt_iff.1 (contMDiff_coe_sphere (m := ∞) (n := 2) a)).2
        refine contDiffAt_euclidean.1 ?_ 2
        simpa [chartAt_self_eq, contDiffWithinAt_univ, Function.comp_def] using h1
      have hl : (fun y => K.localShadow a y 2) = fun y =>
          ((extChartAt (𝓡 2) a).symm y).1 2 *
            (((extChartAt (𝓡 2) a).symm y).1 2 * ((extChartAt (𝓡 2) a).symm y).1 2) := by
        funext y
        show K.shadow _ 2 = _
        rw [hs]
        simp [g]
        ring
      rw [hl, second_mul hσ (hσ.mul hσ), fderiv_fun_mul (hσ.differentiableAt (by simp))
        (hσ.differentiableAt (by simp))]
      simp only [hz, zero_smul, add_zero, zero_mul, zero_add, ContinuousLinearMap.zero_apply, mul_zero]
    have hdep : ¬ LinearIndependent ℝ
        ![K.shadowDeriv a w, K.shadowHessian a v v, K.shadowHessian a v w] := by
      intro hli'
      have hspan := hli'.span_eq_top_of_card_eq_finrank' (by simp)
      have hker : Submodule.span ℝ (Set.range
          ![K.shadowDeriv a w, K.shadowHessian a v v, K.shadowHessian a v w]) ≤
            LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toLinearMap := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact h2 w
        · exact hH v v
        · exact hH v w
      rw [hspan] at hker
      have := hker (Submodule.mem_top (x := EuclideanSpace.single 2 1))
      simp at this
    exact hdep hli

/-- There is no generic projection on any surface-knot shaped as the cubed sphere. -/
theorem cubedSphere_not_generic : ∀ K : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
    K.toFun = (fun a => !₂[a.1 0, a.1 1, a.1 2 ^ 3, a.1 2]) → ¬ K.HasGenericProjection :=
  not_hasGenericProjection_cubedSphere

/-- The normal of every surface-knot shaped as the round sphere, with the outward orientation,
points outwards at `(1, 0, 0)`. -/
theorem normal_round_outward : ∀ K : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
    K.toFun = (fun a => !₂[a.1 0, a.1 1, a.1 2, 0]) → K.orientation = sphereOrientation 2 →
      ∀ a, a.1 0 = 1 → 0 < K.normal a 0 := by
  intro K hf ho a ha
  have hK : K = flatSphere 0 := by
    obtain ⟨o, f, _, _, _⟩ := K
    have e : (flatSphere 0).toFun = f := by
      change f = _ at hf
      rw [hf]
      funext b
      exact flatSphere_apply 0 b
    cases ho
    subst e
    rfl
  subst hK
  have h1 : a.1 1 = 0 ∧ a.1 2 = 0 := by
    have := sum_sq a
    rw [ha] at this
    constructor <;> nlinarith [mul_self_nonneg (a.1 1), mul_self_nonneg (a.1 2)]
  simpa [PiLp.inner_apply, Fin.sum_univ_three, ha, h1.1, h1.2] using normal_flatSphere 0 a

/-- Over the twisted sphere the upper point of the double segment lies over the lower one. -/
theorem overPoints_twisted : ∀ K : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
    K.toFun = (fun a => !₂[a.1 0, a.1 1, a.1 0 * a.1 2, a.1 2]) →
      ∀ a b, a.1 = EuclideanSpace.single 2 (-1) → b.1 = EuclideanSpace.single 2 1 →
        b ∈ K.overPoints a := by
  intro K hf a b ha hb
  refine ⟨?_, ?_⟩
  · rw [shadow, shadow, projection_apply, projection_apply, hf]
    ext i
    fin_cases i <;> simp [ha, hb]
  · rw [height, height, hf]
    simp [ha, hb]

/-! ### Points with three and with four sheets over them -/

/-- A surface-knot given by a map of three-space with a differentiable left inverse. -/
def ofSmoothMap (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4))
    (L : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3)) (hf : ContDiff ℝ ∞ f)
    (hL' : Differentiable ℝ L) (hL : ∀ p, L (f p) = p) :
    SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  orientation := sphereOrientation 2
  toFun a := f a
  contMDiff := hf.contMDiff.comp contMDiff_coe_sphere
  injective a b h := Subtype.ext (by rw [← hL a.1, ← hL b.1]; exact congrArg L h)
  mfderiv_injective a := by
    have hd : DifferentiableAt ℝ f a.1 := (hf.differentiable (by simp)).differentiableAt
    have e := fderiv_comp a.1 (hL' (f a.1)) hd
    rw [show L ∘ f = id from funext hL, fderiv_id] at e
    rw [mfderiv_comp_coe_sphere (n := 2) f a hd]
    refine Function.Injective.comp (g := ⇑(fderiv ℝ f a.1)) (fun u w huw => ?_)
      (injective_mvfderiv_subtypeVal_sphere a)
    exact (DFunLike.congr_fun e u).trans
      ((congrArg (fderiv ℝ L (f a.1)) huw).trans (DFunLike.congr_fun e w).symm)

/-- The sphere with three sheets over the origin exists. -/
theorem exists_threeSheets :
    ∃ K : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      K.toFun = fun a => !₂[a.1 0 + a.1 2 ^ 2 - 1, a.1 1, a.1 0 * a.1 2, a.1 2] :=
  ⟨ofSmoothMap (fun p => !₂[p 0 + p 2 ^ 2 - 1, p 1, p 0 * p 2, p 2])
    (fun y => !₂[y 0 - y 3 ^ 2 + 1, y 1, y 3])
    (contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop)
    (differentiable_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop)
    (fun p => by ext i; fin_cases i <;> simp <;> ring), rfl⟩

/-- Three sheets with normals in one plane do not make a triple point in general position: here
`(0, 0, ±1)` and `(1, 0, 0)` lie over the origin, and their tangent planes share a line. -/
theorem threeSheets_not_generic :
    ∀ K : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      K.toFun = (fun a => !₂[a.1 0 + a.1 2 ^ 2 - 1, a.1 1, a.1 0 * a.1 2, a.1 2]) →
        ¬ K.IsGenericOver 0 := by
  intro K hK h
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun p => !₂[p 0 + p 2 ^ 2 - 1, p 1, p 0 * p 2]
  have hs : ∀ c, K.shadow c = g c.1 := fun c => by
    rw [shadow, projection_apply, hK]
    ext i
    fin_cases i <;> rfl
  have hn : ∀ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, c.1 1 = 0 →
      K.normal c 1 = 0 := by
    intro c hc
    obtain ⟨v, hv⟩ := exists_dIncl_eq c (EuclideanSpace.single 1 1)
      (by simp [EuclideanSpace.inner_single_right, hc])
    have hd : DifferentiableAt ℝ g c.1 := by
      refine differentiableAt_euclidean.2 fun i => ?_
      fin_cases i <;> simp [g] <;> fun_prop
    have he : (fun t : ℝ => g (c.1 + t • EuclideanSpace.single 1 1)) =
        fun t => g c.1 + t • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) := by
      funext t
      ext i
      fin_cases i <;> simp [g]
    have p := inner_normal_shadowDeriv K c v
    have hderiv : HasDerivAt
        (fun t : ℝ => g c.1 + t • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)))
        (EuclideanSpace.single 1 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add (g c.1)
    rw [shadowDeriv_eq K g hs c hd, hv, ← hd.lineDeriv_eq_fderiv, lineDeriv, he,
      hderiv.deriv] at p
    simpa [EuclideanSpace.inner_single_right] using p
  let a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 2 1, by simp⟩
  let b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 2 (-1), by simp⟩
  let c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hne : ∀ {p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}, p.1 2 ≠ q.1 2 → p ≠ q :=
    fun hpq e => hpq (by rw [e])
  have hli := h.triple a b c (hne (by simp [a, b]; norm_num)) (hne (by simp [b, c]))
    (hne (by simp [a, c])) (by ext i; fin_cases i <;> simp [hs, g, a])
    (by ext i; fin_cases i <;> simp [hs, g, b]) (by ext i; fin_cases i <;> simp [hs, g, c])
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hker : Submodule.span ℝ (Set.range ![K.normal a, K.normal b, K.normal c]) ≤
      LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hn a (by simp [a])
    · exact hn b (by simp [b])
    · exact hn c (by simp [c])
  rw [hspan] at hker
  have := hker (Submodule.mem_top (x := EuclideanSpace.single 1 1))
  simp at this

/-- The sphere with four sheets over the origin exists. -/
theorem exists_fourSheets :
    ∃ K : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      K.toFun = fun a => !₂[a.1 0 + (a.1 2 ^ 2 - 1) * (1 - 5 / 3 * a.1 2),
        a.1 1 + 25 / 12 * a.1 2 * (a.1 2 ^ 2 - 1),
        a.1 0 * a.1 2 + a.1 1 * (5 * a.1 2 - 3), a.1 2] :=
  ⟨ofSmoothMap (fun p => !₂[p 0 + (p 2 ^ 2 - 1) * (1 - 5 / 3 * p 2),
      p 1 + 25 / 12 * p 2 * (p 2 ^ 2 - 1), p 0 * p 2 + p 1 * (5 * p 2 - 3), p 2])
    (fun y => !₂[y 0 - (y 3 ^ 2 - 1) * (1 - 5 / 3 * y 3),
      y 1 - 25 / 12 * y 3 * (y 3 ^ 2 - 1), y 3])
    (contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop)
    (differentiable_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop)
    (fun p => by ext i; fin_cases i <;> simp), rfl⟩

/-- Four sheets over one point are not in general position, though any three of them cross
transversely: here `(0, 0, ±1)`, `(1, 0, 0)` and `(0, 4/5, 3/5)` lie over the origin. -/
theorem fourSheets_not_generic :
    ∀ K : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      K.toFun = (fun a => !₂[a.1 0 + (a.1 2 ^ 2 - 1) * (1 - 5 / 3 * a.1 2),
        a.1 1 + 25 / 12 * a.1 2 * (a.1 2 ^ 2 - 1),
        a.1 0 * a.1 2 + a.1 1 * (5 * a.1 2 - 3), a.1 2]) → ¬ K.IsGenericOver 0 := by
  intro K hK h
  let P : Fin 4 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ![⟨EuclideanSpace.single 2 1, by simp⟩, ⟨EuclideanSpace.single 2 (-1), by simp⟩,
      ⟨EuclideanSpace.single 0 1, by simp⟩,
      ⟨!₂[0, 4 / 5, 3 / 5], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num⟩]
  refine h.no_quadruple P (fun i j e => ?_) fun i => ?_
  · have := congrArg (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => z.1 2) e
    fin_cases i <;> fin_cases j <;> simp [P] at this <;> (try norm_num at this) <;> rfl
  · rw [shadow, projection_apply, hK]
    ext j
    fin_cases i <;> fin_cases j <;> simp [P] <;> norm_num

/-! ### A transverse triple point -/

section TriplePoint

open ThreeSpheres (S Three centre pt level threeSpheres)

/-- A vector orthogonal to all vectors orthogonal to a point of the sphere is a multiple of it;
in particular the normal at a point of the three spheres is one of the point on its sphere. -/
theorem exists_normal_threeSpheres (a : Three) :
    ∃ l : ℝ, l ≠ 0 ∧ threeSpheres.normal a = l • (pt a).1 := by
  obtain ⟨N, hN⟩ : ∃ N, threeSpheres.normal a = N := ⟨_, rfl⟩
  have hi : Function.Injective (threeSpheres.shadowDeriv a) := fun u v h => by
    rw [ThreeSpheres.shadowDeriv_threeSpheres, ThreeSpheres.shadowDeriv_threeSpheres] at h
    exact dIncl_injective _ h
  have hperp : ∀ w, ⟪(pt a).1, w⟫ = 0 → ⟪N, w⟫ = 0 := fun w hw => by
    obtain ⟨v, hv⟩ := exists_dIncl_eq (pt a) w hw
    rw [← hN, ← hv, ← ThreeSpheres.shadowDeriv_threeSpheres]
    exact inner_normal_shadowDeriv _ _ _
  have ha : ⟪(pt a).1, (pt a).1⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  have h0 : ⟪(pt a).1, N - ⟪(pt a).1, N⟫ • (pt a).1⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, ha, mul_one, sub_self]
  have hz : N = ⟪(pt a).1, N⟫ • (pt a).1 := by
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_left, real_inner_smul_left,
      h0, mul_zero, sub_zero]
    exact hperp _ h0
  refine ⟨⟪(pt a).1, N⟫, fun e => normal_ne_zero _ _ hi ?_, hN.trans hz⟩
  rw [hN, hz, e, zero_smul]

/-- The number of the sphere of a point: `2`, `1` or `0` from the bottom, as its centre is
`-e₂`, `-e₁` or `-e₀`. -/
def sphereIndex : Three → Fin 3
  | .inl _ => 2
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

/-- The centres are the negated unit vectors. -/
theorem centre_eq (a : Three) : centre a = -EuclideanSpace.single (sphereIndex a) 1 := by
  rcases a with a | a | a <;> rfl

/-- A point lies over a point of `ℝ³` on at most one point of each sphere. -/
theorem eq_of_sphereIndex_eq {a b : Three} (h : sphereIndex a = sphereIndex b)
    (hs : threeSpheres.shadow a = threeSpheres.shadow b) : a = b := by
  rw [ThreeSpheres.shadow_threeSpheres, ThreeSpheres.shadow_threeSpheres, centre_eq, centre_eq,
    h, add_right_inj] at hs
  rcases a with a | a | a <;> rcases b with b | b | b <;>
    simp [sphereIndex] at h <;> simp [pt] at hs <;> rw [Subtype.ext hs]

/-- A point over `x` satisfies the equation of its sphere. -/
theorem sphere_equation {a : Three} {x : EuclideanSpace ℝ (Fin 3)}
    (ha : threeSpheres.shadow a = x) :
    (pt a).1 = x + EuclideanSpace.single (sphereIndex a) 1 ∧
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 2 * x (sphereIndex a) = 0 := by
  have hp : (pt a).1 = x + EuclideanSpace.single (sphereIndex a) 1 := by
    rw [← ha, ThreeSpheres.shadow_threeSpheres, centre_eq]
    abel
  refine ⟨hp, ?_⟩
  have h := sum_sq (pt a)
  rw [hp] at h
  rcases a with a | a | a <;> simp [sphereIndex] at h ⊢ <;> linarith

/-- The projection of the three spheres through the origin is generic: they meet pairwise
transversely in circles and all three in two transverse triple points. -/
theorem isGenericOver_threeSpheres (x : EuclideanSpace ℝ (Fin 3)) :
    threeSpheres.IsGenericOver x := by
  have hinj : ∀ a, Function.Injective (threeSpheres.shadowDeriv a) := fun a u v h => by
    rw [ThreeSpheres.shadowDeriv_threeSpheres, ThreeSpheres.shadowDeriv_threeSpheres] at h
    exact dIncl_injective _ h
  have hidx : ∀ {a b}, a ≠ b → threeSpheres.shadow a = x → threeSpheres.shadow b = x →
      sphereIndex a ≠ sphereIndex b := fun hab ha hb e =>
    hab (eq_of_sphereIndex_eq e (ha.trans hb.symm))
  refine ⟨fun a _ => .inl (hinj a), fun a b _ _ h => absurd (hinj a) h, ?_, ?_, ?_⟩
  · intro a b hab ha hb
    have hij := hidx hab ha hb
    obtain ⟨pa, ea⟩ := sphere_equation ha
    obtain ⟨pb, eb⟩ := sphere_equation hb
    obtain ⟨l, hl, na⟩ := exists_normal_threeSpheres a
    obtain ⟨m, hm, nb⟩ := exists_normal_threeSpheres b
    rw [LinearIndependent.pair_iff, na, nb, pa, pb]
    intro s t h
    have h' := fun i => congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z i) h
    have h0 := h' 0
    have h1 := h' 1
    have h2 := h' 2
    generalize sphereIndex a = i at hij ea h0 h1 h2
    generalize sphereIndex b = j at hij eb h0 h1 h2
    suffices s * l = 0 ∧ t * m = 0 from
      ⟨(mul_eq_zero.1 this.1).resolve_right hl, (mul_eq_zero.1 this.2).resolve_right hm⟩
    have key : ∀ u v p q r : ℝ, u + (u + v) * p = 0 → v + (u + v) * q = 0 → (u + v) * r = 0 →
        p ^ 2 + q ^ 2 + r ^ 2 + 2 * p = 0 → p = q → u = 0 ∧ v = 0 := by
      rintro u v p _ r hu hv hr he rfl
      obtain rfl : u = v := by linarith
      rcases mul_eq_zero.1 (show u * (1 + 2 * p) = 0 by linarith) with h | h
      · exact ⟨h, h⟩
      · obtain rfl : p = -(1 / 2) := by linarith
        have : u = 0 := by linear_combination r * hr - 2 * u * he
        exact ⟨this, this⟩
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp at h0 h1 h2 ea eb
    · exact key _ _ (x 0) (x 1) (x 2) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith)
    · exact key _ _ (x 0) (x 2) (x 1) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith)
    · exact key _ _ (x 1) (x 0) (x 2) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith)
    · exact key _ _ (x 1) (x 2) (x 0) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith)
    · exact key _ _ (x 2) (x 0) (x 1) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith)
    · exact key _ _ (x 2) (x 1) (x 0) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith)
  · intro a b c hab hbc hac ha hb hc
    have hij := hidx hab ha hb
    have hjk := hidx hbc hb hc
    have hik := hidx hac ha hc
    obtain ⟨pa, ea⟩ := sphere_equation ha
    obtain ⟨pb, eb⟩ := sphere_equation hb
    obtain ⟨pc, ec⟩ := sphere_equation hc
    obtain ⟨l, hl, na⟩ := exists_normal_threeSpheres a
    obtain ⟨m, hm, nb⟩ := exists_normal_threeSpheres b
    obtain ⟨n, hn, nc⟩ := exists_normal_threeSpheres c
    rw [Fintype.linearIndependent_iff]
    intro g h
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, na, nb, nc, pa, pb, pc] at h
    have h' := fun i => congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z i) h
    have h0 := h' 0
    have h1 := h' 1
    have h2 := h' 2
    generalize sphereIndex a = i at hij hik ea h0 h1 h2
    generalize sphereIndex b = j at hij hjk eb h0 h1 h2
    generalize sphereIndex c = k at hik hjk ec h0 h1 h2
    suffices g 0 * l = 0 ∧ g 1 * m = 0 ∧ g 2 * n = 0 by
      intro i
      fin_cases i
      exacts [(mul_eq_zero.1 this.1).resolve_right hl, (mul_eq_zero.1 this.2.1).resolve_right hm,
        (mul_eq_zero.1 this.2.2).resolve_right hn]
    fin_cases i <;> fin_cases j <;> simp at hij <;> fin_cases k <;> simp at hik hjk <;>
      simp at h0 h1 h2 ea eb ec <;>
      (have hx0 : x 0 = x 2 := by linarith
       have hx1 : x 1 = x 2 := by linarith
       rw [hx0] at h0
       rw [hx1] at h1
       simp only [hx0, hx1] at ea
       have hx : x 2 * (3 * x 2 + 2) = 0 := by linarith
       rcases mul_eq_zero.1 hx with hz | hz
       · rw [hz] at h0 h1 h2
         refine ⟨?_, ?_, ?_⟩ <;> linarith
       · rw [show x 2 = -(2 / 3) by linarith] at h0 h1 h2
         refine ⟨?_, ?_, ?_⟩ <;> linarith)
  · intro p hp h
    refine absurd (Fintype.card_le_of_injective (fun i => sphereIndex (p i)) fun i j e =>
      hp (eq_of_sphereIndex_eq e ((h i).trans (h j).symm))) (by simp)

/-- A surface-knot whose projection has transverse triple points may have a generic one: over the
origin the three spheres have three points, and the projection is generic. -/
theorem hasGenericProjection_threeSpheres :
    ∃ K : SurfaceKnot Three, K.HasGenericProjection ∧
      ∃ a b c : Three, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
        K.shadow a = 0 ∧ K.shadow b = 0 ∧ K.shadow c = 0 := by
  let e : Fin 3 → S := fun i => ⟨EuclideanSpace.single i 1, by simp⟩
  refine ⟨threeSpheres, isGenericOver_threeSpheres, Sum.inl (e 2), Sum.inr (Sum.inl (e 1)),
    Sum.inr (Sum.inr (e 0)), by simp, by simp, by simp, ?_, ?_, ?_⟩ <;>
    simp [ThreeSpheres.shadow_threeSpheres, centre, pt, e]

/-- General position over a point allows three transverse sheets there. -/
theorem exists_isGenericOver_triple :
    ∃ (K : SurfaceKnot Three) (a b c : Three), a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ K.IsGenericOver 0 ∧
      K.shadow a = 0 ∧ K.shadow b = 0 ∧ K.shadow c = 0 :=
  let ⟨K, hK, a, b, c, hab, hbc, hac, h⟩ := hasGenericProjection_threeSpheres
  ⟨K, a, b, c, hab, hbc, hac, hK 0, h⟩

end TriplePoint

end ProjectionSanity

end SurfaceKnot

end
