import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ChartOrientation
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Parametrisations of a level which bound the sublevel

A parametrised zero level is outward when a vector on which the function increases completes a
positive frame of the surface to a positive one. This is seen in a chart with the function
increasing along the first coordinate, and survives a change of the function by a positive factor.

## Main results

* `Canon.SphereHandle.isOutward_chart_iff`
* `Canon.SphereHandle.isOutward_comp`
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff

namespace Canon.SphereHandle

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane and the height, the height first. -/
def planeHeight : E2 × ℝ →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ !₂[q.2, q.1 0, q.1 1]
      map_add' := fun q q' ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c q ↦ by ext i; fin_cases i <;> simp }

lemma planeHeight_apply (q : E2 × ℝ) : planeHeight q = !₂[q.2, q.1 0, q.1 1] := rfl

/-- The slice at height zero. -/
def slice : E2 →L[ℝ] E3 := planeHeight.comp (ContinuousLinearMap.inl ℝ E2 ℝ)

lemma slice_apply (x : E2) : slice x = !₂[0, x 0, x 1] := rfl

lemma slice_injective : Injective slice := fun x y h ↦ by
  rw [slice_apply, slice_apply] at h
  have h1 := congrArg (fun z : E3 ↦ z 1) h
  have h2 := congrArg (fun z : E3 ↦ z 2) h
  ext i
  fin_cases i <;> simpa using by assumption

lemma preservesOrientation_planeHeight :
    PreservesOrientation planeHeight.toLinearMap
      (prodOrientation (euclideanOrientation 2) realOrientation) (euclideanOrientation 3) := by
  let A : E2 × ℝ →ₗ[ℝ] E3 :=
    { toFun := fun q ↦ !₂[q.1 0, q.1 1, q.2]
      map_add' := fun q q' ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c q ↦ by ext i; fin_cases i <;> simp }
  let P : E3 →ₗ[ℝ] E3 :=
    { toFun := fun w ↦ !₂[w 2, w 0, w 1]
      map_add' := fun w w' ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c w ↦ by ext i; fin_cases i <;> simp }
  have h : planeHeight.toLinearMap = P ∘ₗ A := by
    refine LinearMap.ext fun q ↦ PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp [P, A, planeHeight_apply]
  rw [h]
  refine (Skein.preservesOrientation_plane_line one_pos A fun x t ↦ by simp [A]).comp ?_
  rw [preservesOrientation_self_iff_det_pos,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, P]

/-- Whether a vector completes the plane to a positive frame depends only on the side of the
plane on which it lies. -/
lemma preservesOrientation_coprod_of_pos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {o : Orientation ℝ E2 (Fin (finrank ℝ E2))}
    {oF : Orientation ℝ F (Fin (finrank ℝ F))} {A : E2 →L[ℝ] F} (hA : Injective A)
    {φ : F →L[ℝ] ℝ} (hφA : ∀ x, φ (A x) = 0) {v₀ v : F} (h₀ : 0 < φ v₀) (hv : 0 < φ v)
    (h : PreservesOrientation (A.coprod (ContinuousLinearMap.toSpanSingleton ℝ v₀)).toLinearMap
      (prodOrientation o realOrientation) oF) :
    PreservesOrientation (A.coprod (ContinuousLinearMap.toSpanSingleton ℝ v)).toLinearMap
      (prodOrientation o realOrientation) oF := by
  set T : F → E2 × ℝ →L[ℝ] F := fun w ↦ A.coprod (ContinuousLinearMap.toSpanSingleton ℝ w)
  have hT : Continuous T :=
    (continuous_const (y := A.comp (ContinuousLinearMap.fst ℝ E2 ℝ))).add
      (((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := F)).continuous).clm_comp
        (continuous_const (y := ContinuousLinearMap.snd ℝ E2 ℝ))) |>.congr fun w ↦ rfl
  have hb : ∀ w, 0 < φ w → Bijective (T w).toLinearMap := fun w hw ↦ by
    have hi : Injective (T w).toLinearMap := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨x, s⟩ e
      have e' : A x + s • w = 0 := by simpa [T] using e
      have hs : s = 0 := by
        have := congrArg φ e'
        simpa [hφA, hw.ne'] using this
      rw [hs, zero_smul, add_zero] at e'
      simp [hs, hA (e'.trans (map_zero A).symm)]
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h.finrank_eq.symm).1 hi⟩
  by_contra hn
  obtain ⟨w, -, hw, hw'⟩ := (convex_halfSpace_gt φ.toLinearMap.isLinear 0).isPreconnected
    (T ⁻¹' {B | PreservesOrientation B.toLinearMap (prodOrientation o realOrientation) oF})
    (T ⁻¹' {B | PreservesOrientation B.toLinearMap (prodOrientation o realOrientation) (-oF)})
    ((isOpen_setOf_preservesOrientation _ _).preimage hT)
    ((isOpen_setOf_preservesOrientation _ _).preimage hT)
    (fun w hw ↦ preservesOrientation_or_neg (hb w hw) _ _)
    ⟨v₀, h₀, h⟩ ⟨v, hv, (preservesOrientation_or_neg (hb v hv) _ _).resolve_left hn⟩
  exact (show PreservesOrientation _ _ _ from hw).not_neg hw'

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
  {S : Type*} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S]

/-- Vectors at `e y` on which `g` increases complete the surface to positive frames. -/
def IsOutward (oS : ManifoldOrientation (𝓡 2) S) (o : ManifoldOrientation (𝓡 3) N) (g : N → ℝ)
    (e : S → N) (y : S) : Prop :=
  ∀ v, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) g (e y) v →
    PreservesOrientation
      ((differential (𝓡 2) (𝓡 3) e y).coprod (ContinuousLinearMap.toSpanSingleton ℝ v)).toLinearMap
      (prodOrientation (oS.orient y) realOrientation) (o.orient (e y))

omit [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 2) ∞ S] in
lemma differential_apply_eq_zero {g : N → ℝ} {e : S → N} {y : S}
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (e y)) (he : MDifferentiableAt (𝓡 2) (𝓡 3) e y)
    (h : g ∘ e =ᶠ[𝓝 y] fun _ ↦ 0) (u : E2) :
    differential (𝓡 3) 𝓘(ℝ, ℝ) g (e y) (differential (𝓡 2) (𝓡 3) e y u) = 0 := by
  have h' : differential (𝓡 2) 𝓘(ℝ, ℝ) (g ∘ e) y = 0 := by
    show mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (g ∘ e) y = 0
    rw [h.mfderiv_eq, mfderiv_const]
    rfl
  rw [differential_comp hg he] at h'
  exact DFunLike.congr_fun h' u

/-- In a chart of space which has the level as its slice and the function increasing with the
height, the level is outward just when the chart is positive. -/
theorem isOutward_chart_iff {oS : ManifoldOrientation (𝓡 2) S} {o : ManifoldOrientation (𝓡 3) N}
    {g : N → ℝ} {e : S → N} {y : S} {F : E3 → N} {χ : S → E2}
    (hF : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F (slice (χ y)))
    (hχ : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ χ y)
    (hχo : PreservesOrientationAt oS (standardOrientation 2) χ y)
    (he : e =ᶠ[𝓝 y] fun z ↦ F (slice (χ z)))
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (e y)) (hzero : g ∘ e =ᶠ[𝓝 y] fun _ ↦ 0)
    (hpos : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) g (e y)
      (differential (𝓡 3) (𝓡 3) F (slice (χ y)) (planeHeight (0, 1)))) :
    Injective (differential (𝓡 2) (𝓡 3) e y) ∧
      (IsOutward oS o g e y ↔
        PreservesOrientationAt (standardOrientation 3) o F (slice (χ y))) := by
  have hFd := hF.mdifferentiableAt (by simp)
  have hχd := hχ.mdifferentiableAt (by simp)
  have hsd : MDifferentiableAt (𝓡 2) (𝓡 3) slice (χ y) :=
    slice.differentiableAt.mdifferentiableAt
  set dF := differential (𝓡 3) (𝓡 3) F (slice (χ y))
  set dχ := differential (𝓡 2) (𝓡 2) χ y
  have hde : differential (𝓡 2) (𝓡 3) e y = dF.comp (slice.comp dχ) := by
    show mfderiv (𝓡 2) (𝓡 3) e y = _
    rw [he.mfderiv_eq]
    refine (mfderiv_comp y hFd (hsd.comp y hχd)).trans ?_
    congr 1
    refine (mfderiv_comp y hsd hχd).trans ?_
    congr 1
    rw [mfderiv_eq_fderiv]
    exact slice.fderiv
  have hinj : Injective (differential (𝓡 2) (𝓡 3) e y) := by
    rw [hde]
    exact (bijective_differential hF (by simp)).1.comp
      (slice_injective.comp (bijective_differential hχ (by simp)).1)
  refine ⟨hinj, ?_⟩
  have hed : MDifferentiableAt (𝓡 2) (𝓡 3) e y :=
    (hFd.comp y (hsd.comp y hχd)).congr_of_eventuallyEq he
  have hy : e y = F (slice (χ y)) := he.self_of_nhds
  set v₀ := dF (planeHeight (0, 1))
  have key : ((differential (𝓡 2) (𝓡 3) e y).coprod
      (ContinuousLinearMap.toSpanSingleton ℝ v₀)).toLinearMap =
      dF.toLinearMap ∘ₗ (planeHeight.toLinearMap ∘ₗ dχ.toLinearMap.prodMap LinearMap.id) := by
    refine LinearMap.ext fun q ↦ ?_
    show differential (𝓡 2) (𝓡 3) e y q.1 + q.2 • v₀ = dF (planeHeight (dχ q.1, q.2))
    rw [hde, show (dχ q.1, q.2) = (dχ q.1, (0 : ℝ)) + q.2 • ((0 : E2), (1 : ℝ)) by simp, map_add,
      map_smul, map_add, map_smul]
    rfl
  have hplane : PreservesOrientation
      (planeHeight.toLinearMap ∘ₗ dχ.toLinearMap.prodMap LinearMap.id)
      (prodOrientation (oS.orient y) realOrientation) (euclideanOrientation 3) :=
    (PreservesOrientation.prodMap hχo (preservesOrientation_id _)).comp
      preservesOrientation_planeHeight
  refine ⟨fun h ↦ ?_, fun h v hv ↦ preservesOrientation_coprod_of_pos hinj
    (differential_apply_eq_zero hg hed hzero) hpos hv ?_⟩
  · have h' := h v₀ hpos
    rw [key, hy] at h'
    exact hplane.of_comp_right h'
  · rw [key, hy]
    exact hplane.comp h

/-- A level outward for `f`, moved by a positive local diffeomorphism which carries a positive
multiple of `f` to `g` and reparametrised positively, is outward for `g`. -/
theorem isOutward_comp {P : Type*} [TopologicalSpace P] [ChartedSpace E3 P]
    [IsManifold (𝓡 3) ∞ P] {T : Type*} [TopologicalSpace T] [ChartedSpace E2 T]
    [IsManifold (𝓡 2) ∞ T] {oS : ManifoldOrientation (𝓡 2) S} {oT : ManifoldOrientation (𝓡 2) T}
    {o : ManifoldOrientation (𝓡 3) N} {oP : ManifoldOrientation (𝓡 3) P} {f W : P → ℝ}
    {g : N → ℝ} {e : S → P} {ψ : P → N} {a : T → S} {e' : T → N} {y : T}
    (ha : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ a y) (hao : PreservesOrientationAt oT oS a y)
    (hψ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ (e (a y)))
    (hψo : PreservesOrientationAt oP o ψ (e (a y)))
    (he : ContMDiffAt (𝓡 2) (𝓡 3) ∞ e (a y))
    (hinj : Injective (differential (𝓡 2) (𝓡 3) e (a y)))
    (hout : IsOutward oS oP f e (a y)) (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (e (a y)))
    (hf0 : f (e (a y)) = 0) (hfd : differential (𝓡 3) 𝓘(ℝ, ℝ) f (e (a y)) ≠ 0)
    (hW : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) W (e (a y))) (hW0 : 0 < W (e (a y)))
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (ψ (e (a y))))
    (hgψ : g ∘ ψ =ᶠ[𝓝 (e (a y))] fun q ↦ W q * f q)
    (he' : e' =ᶠ[𝓝 y] fun z ↦ ψ (e (a z))) :
    ContMDiffAt (𝓡 2) (𝓡 3) ∞ e' y ∧ Injective (differential (𝓡 2) (𝓡 3) e' y) ∧
      differential (𝓡 3) 𝓘(ℝ, ℝ) g (e' y) ≠ 0 ∧ IsOutward oT o g e' y := by
  refine ⟨((hψ.contMDiffAt.comp (a y) he).comp y ha.contMDiffAt).congr_of_eventuallyEq he', ?_⟩
  have hy : e' y = ψ (e (a y)) := he'.self_of_nhds
  set dψ := differential (𝓡 3) (𝓡 3) ψ (e (a y))
  set de := differential (𝓡 2) (𝓡 3) e (a y)
  set da := differential (𝓡 2) (𝓡 2) a y
  have hde : differential (𝓡 2) (𝓡 3) e' y = dψ.comp (de.comp da) := by
    show mfderiv (𝓡 2) (𝓡 3) e' y = _
    rw [he'.mfderiv_eq]
    exact (mfderiv_comp y (hψ.mdifferentiableAt (by simp))
      ((he.mdifferentiableAt (by simp)).comp y (ha.mdifferentiableAt (by simp)))).trans
      (congrArg _ (mfderiv_comp y (he.mdifferentiableAt (by simp))
        (ha.mdifferentiableAt (by simp))))
  have hdg : (differential (𝓡 3) 𝓘(ℝ, ℝ) g (ψ (e (a y)))).comp dψ =
      W (e (a y)) • differential (𝓡 3) 𝓘(ℝ, ℝ) f (e (a y)) := by
    rw [← differential_comp hg (hψ.mdifferentiableAt (by simp))]
    show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (g ∘ ψ) (e (a y)) = _
    rw [hgψ.mfderiv_eq]
    refine ((hW.hasMFDerivAt.mul hf.hasMFDerivAt).mfderiv).trans ?_
    rw [hf0]
    exact (congrArg _ (zero_smul ℝ _)).trans (add_zero _)
  refine ⟨?_, fun h ↦ hfd ?_, fun v hv ↦ ?_⟩
  · rw [hde]
    exact (bijective_differential hψ (by simp)).1.comp
      (hinj.comp (bijective_differential ha (by simp)).1)
  · rw [hy] at h
    rw [h, ContinuousLinearMap.zero_comp] at hdg
    exact (smul_eq_zero.1 hdg.symm).resolve_left hW0.ne'
  · rw [hy] at hv ⊢
    obtain ⟨u, rfl⟩ := (bijective_differential hψ (by simp)).2 v
    have hu := DFunLike.congr_fun hdg u
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hu
    have h1 := hout u (by
      rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) g _ (dψ u) = _ from hu] at hv
      exact pos_of_mul_pos_right hv hW0.le)
    have key : ((differential (𝓡 2) (𝓡 3) e' y).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (dψ u))).toLinearMap =
        dψ.toLinearMap ∘ₗ (de.coprod (ContinuousLinearMap.toSpanSingleton ℝ u)).toLinearMap ∘ₗ
          da.toLinearMap.prodMap LinearMap.id := by
      refine LinearMap.ext fun q ↦ ?_
      show differential (𝓡 2) (𝓡 3) e' y q.1 + q.2 • dψ u = dψ (de (da q.1) + q.2 • u)
      rw [hde, map_add, map_smul]
      rfl
    rw [key]
    exact (((PreservesOrientation.prodMap hao (preservesOrientation_id _)).comp h1).comp hψo)

end Canon.SphereHandle

end
