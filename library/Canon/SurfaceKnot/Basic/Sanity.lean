/-
Tests for surface-knots, their reversal, isotopy and equivalence.
-/
import Canon.SurfaceKnot.Basic
import Canon.Algebra.Quandle.DihedralCocycle.Sanity
import Canon.Lemmas.Surface.PlaneIsotopy
import Canon.Lemmas.SurfaceKnot.GenericReparam
import Canon.Lemmas.SurfaceKnot.TwistSpun.Coordinates
import Canon.Lemmas.SurfaceKnot.TwistSpun.Outer
import Canon.Lemmas.SurfaceKnot.TwistSpun.ProfileExists
import Canon.Lemmas.SurfaceKnot.TwistSpun.StateSum
import Canon.Lemmas.SurfaceKnot.RectangleKnot
import Canon.Manifold.Orientation.Sanity
import Canon.Manifold.Orientation.Sphere.Sanity
import Canon.Lemmas.Manifold.SphereIsometry
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Tests for surface-knots

* The round sphere in a horizontal hyperplane of `ℝ⁴` is a surface-knot.
* Reversal changes the orientation alone and is an involution.
* Horizontal round spheres at different heights are isotopic and equivalent; the round sphere is
  invertible.
* Equivalent surface-knots have diffeomorphic surfaces, so a sphere is not equivalent to the empty
  surface-knot.
* An ambient isotopy ends in an equivalence.
* The model of the 2-twist-spun trefoil is neither invertible nor ambient isotopic to its reverse.
-/

noncomputable section

namespace SurfaceKnot

namespace BasicSanity

open scoped Manifold ContDiff Topology
open Manifold Filter

attribute [local instance] fact_finrank_euclideanSpace_succ

/-- The inclusion of `ℝ³` as the horizontal hyperplane of height `0`. -/
def incl : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x 0, x 1, x 2, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun r x => by ext i; fin_cases i <;> simp }

/-- The inclusion, written out. -/
theorem incl_apply (x : EuclideanSpace ℝ (Fin 3)) : incl x = !₂[x 0, x 1, x 2, 0] := rfl

/-- The inclusion is injective. -/
theorem incl_injective : Function.Injective incl := fun x y h => by
  have h' := fun i => congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z i) h
  ext i
  fin_cases i
  · simpa [incl_apply] using h' 0
  · simpa [incl_apply] using h' 1
  · simpa [incl_apply] using h' 2

/-- The round unit sphere at the height `c`, with its outward orientation. -/
def flatSphere (c : ℝ) : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  orientation := sphereOrientation 2
  toFun a := incl a + c • EuclideanSpace.single 3 1
  contMDiff := by
    have h : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) =>
        incl x + c • EuclideanSpace.single (3 : Fin 4) (1 : ℝ) :=
      incl.contDiff.add contDiff_const
    exact h.contMDiff.comp contMDiff_coe_sphere
  injective _ _ h := Subtype.ext (incl_injective (add_right_cancel h))
  mfderiv_injective a := by
    rw [mfderiv_comp_coe_sphere (n := 2)
      (fun x : EuclideanSpace ℝ (Fin 3) => incl x + c • EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
      a (incl.differentiableAt.add_const _), fderiv_add_const, incl.fderiv]
    exact incl_injective.comp (injective_mvfderiv_subtypeVal_sphere a)

/-- The values of the round sphere. -/
theorem flatSphere_apply (c : ℝ) (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (flatSphere c).toFun a = !₂[a.1 0, a.1 1, a.1 2, c] := by
  ext i
  fin_cases i <;> simp [flatSphere, incl_apply]

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
  [IsManifold (𝓡 2) ∞ N] [CompactSpace N] [T2Space N]

/-- Reversal leaves the map alone. -/
theorem reverse_toFun (K : SurfaceKnot M) : K.reverse.toFun = K.toFun := rfl

/-- Reversing twice gives the surface-knot back. -/
theorem reverse_reverse (K : SurfaceKnot M) : K.reverse.reverse = K := by
  cases K
  simp only [reverse, Orientation.neg_neg_self]

/-- Reversal changes a nonempty surface-knot. -/
theorem reverse_ne [Nonempty M] (K : SurfaceKnot M) : K.reverse ≠ K := fun h =>
  Orientation.neg_ne_self K.orientation (congrArg SurfaceKnot.orientation h)

/-- A surface-knot is equivalent to itself. -/
theorem equivalent_refl (K : SurfaceKnot M) : K.Equivalent K :=
  ⟨Diffeomorph.refl _ _ _, Diffeomorph.refl _ _ _,
    fun x => by
      rw [show (⇑(Diffeomorph.refl (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞) :
        EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) = id from rfl, fderiv_id]
      simp [ContinuousLinearMap.det],
    Orientation.preserves_id_self _, rfl⟩

/-- Equivalent surface-knots have diffeomorphic surfaces. -/
theorem equivalent_nonempty_diffeomorph (K : SurfaceKnot M) (K' : SurfaceKnot N)
    (h : K.Equivalent K') : Nonempty (M ≃ₘ⟮𝓡 2, 𝓡 2⟯ N) :=
  let ⟨_, g, _⟩ := h
  ⟨g⟩

/-- A nonempty surface-knot is equivalent to no empty one. -/
theorem not_equivalent_of_isEmpty [Nonempty M] [IsEmpty N] (K : SurfaceKnot M)
    (K' : SurfaceKnot N) : ¬ K.Equivalent K' := fun ⟨_, g, _⟩ =>
  ‹Nonempty M›.elim fun a => isEmptyElim (g a)

/-- Surface-knots related by an ambient isotopy are equivalent: at the end of the isotopy the
determinant of the derivative is still positive. -/
theorem equivalent_of_ambientIsotopic (K : SurfaceKnot M) (K' : SurfaceKnot N)
    (h : K.AmbientIsotopic K') : K.Equivalent K' := by
  obtain ⟨g, hg, -, -, ψ, hψ, h0, h1⟩ := h
  refine ⟨ψ 1, g, fun x => ?_, hg, h1⟩
  have hs : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) => ψ p.1 p.2 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hψ
    exact contMDiff_iff_contDiff.1 hψ
  have hc : Continuous fun t : ℝ => (fderiv ℝ (ψ t) x).det := by
    refine ContinuousLinearMap.continuous_det.comp ?_
    exact (ContDiff.fderiv (m := 1) (n := 0) (f := fun t y => ψ t y) (g := fun _ => x)
      (hs.of_le (WithTop.coe_le_coe.mpr le_top)) contDiff_const (by simp)).continuous
  have hne : ∀ t, (fderiv ℝ (ψ t) x).det ≠ 0 := fun t => by
    have e := ((ψ t).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv.isUnit_det'
    rw [← mfderiv_eq_fderiv]
    exact e.ne_zero
  have h00 : 0 < (fderiv ℝ (ψ 0) x).det := by
    rw [h0, show (⇑(Diffeomorph.refl (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞) :
      EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) = id from rfl, fderiv_id]
    simp [ContinuousLinearMap.det]
  by_contra hlt
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (zero_le_one (α := ℝ)) hc.continuousOn
    ⟨not_lt.1 hlt, h00.le⟩
  exact hne t ht

/-- A nonempty surface-knot is ambient isotopic to no empty one. -/
theorem not_ambientIsotopic_of_isEmpty [Nonempty M] [IsEmpty N] (K : SurfaceKnot M)
    (K' : SurfaceKnot N) : ¬ K.AmbientIsotopic K' := fun h =>
  not_equivalent_of_isEmpty K K' (equivalent_of_ambientIsotopic K K' h)

end General

/-- Reversal changes every surface-knot whose surface is the sphere. -/
theorem sphere_reverse_ne :
    ∀ K : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), K.reverse ≠ K :=
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  fun K => reverse_ne K

/-- The translation of `ℝ⁴` by a vector. -/
def translate (w : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) ≃ₘ⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4) where
  toEquiv := Equiv.addRight w
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

/-- The identity preserves the orientation of `ℝ⁴`. -/
theorem isOrientationPreserving_id :
    IsOrientationPreserving (fun x : EuclideanSpace ℝ (Fin 4) => x) := fun x => by
  rw [fderiv_fun_id]
  simp [ContinuousLinearMap.det]

/-- No surface-knot is a sphere with a cusp: the differential is injective everywhere. -/
theorem ne_cuspSphere (K : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    K.toFun ≠ fun a => !₂[a.1 0 ^ 3, a.1 1, a.1 2, 0] := by
  intro h
  let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
  let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) :=
    fun y => !₂[y 0 ^ 3, y 1, y 2, 0]
  have hf : ContDiff ℝ 1 f := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp only [f] <;> simp <;> fun_prop
  have hd : DifferentiableAt ℝ f (x : EuclideanSpace ℝ (Fin 3)) :=
    (hf.differentiable one_ne_zero).differentiableAt
  obtain ⟨u, hu⟩ := exists_mfderiv_coe_sphere_eq (n := 2) x
    (w := EuclideanSpace.single 0 1) (by simp [x, EuclideanSpace.inner_single_left])
  have hz : fderiv ℝ f (x : EuclideanSpace ℝ (Fin 3)) (EuclideanSpace.single 0 1) = 0 := by
    rw [← hd.lineDeriv_eq_fderiv]
    ext i
    have hs : ∀ t : ℝ, f ((x : EuclideanSpace ℝ (Fin 3)) + t • EuclideanSpace.single 0 1) =
        !₂[t ^ 3, 1, 0, 0] := fun t => by
      ext j
      fin_cases j <;> simp [f, x]
    have hc : HasDerivAt (fun t : ℝ => (!₂[t ^ 3, 1, 0, 0] : EuclideanSpace ℝ (Fin 4))) 0 0 := by
      have hfun : (fun t : ℝ => (!₂[t ^ 3, 1, 0, 0] : EuclideanSpace ℝ (Fin 4))) = fun t =>
          t ^ 3 • EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 := by
        funext t; ext j; fin_cases j <;> simp
      rw [hfun]
      simpa using ((hasDerivAt_pow 3 (0 : ℝ)).smul_const
        (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))).add_const (EuclideanSpace.single 1 1)
    simp only [lineDeriv, hs, hc.deriv]
  have hi := K.mfderiv_injective x
  have e : mfderiv (𝓡 2) (𝓡 4) K.toFun x u = 0 := by
    rw [show K.toFun = fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => f y from h, mfderiv_comp_coe_sphere (n := 2) f x hd]
    change fderiv ℝ f _ (mfderiv (𝓡 2) (𝓡 3) Subtype.val x u) = 0
    rw [hu, hz]
  have u0 : u = 0 := hi (e.trans (map_zero _).symm)
  rw [u0] at hu
  have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) (hu.symm.trans (map_zero _))
  simp at this
  exact one_ne_zero (show (1 : ℝ) = (0 : EuclideanSpace ℝ (Fin 3)) 0 from this)

/-- No surface-knot is Whitney's sphere, which has a double point. -/
theorem ne_whitneySphere (K : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    K.toFun ≠ fun a => !₂[a.1 0, a.1 1, a.1 0 * a.1 2, a.1 1 * a.1 2] := by
  intro h
  have e := K.injective (a₁ := ⟨EuclideanSpace.single 2 1, by simp⟩)
    (a₂ := ⟨EuclideanSpace.single 2 (-1), by simp⟩) (by simp [h])
  have := congrArg (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => z.1 2) e
  norm_num at this

/-- A translation adds the vector. -/
theorem translate_apply (w x : EuclideanSpace ℝ (Fin 4)) : translate w x = x + w := rfl

/-- Horizontal round spheres at two heights are ambient isotopic. -/
theorem flatSphere_ambientIsotopic (c d : ℝ) : (flatSphere c).AmbientIsotopic (flatSphere d) := by
  refine ⟨Diffeomorph.refl _ _ _, Orientation.preserves_id_self _, inferInstance, inferInstance,
    fun t => translate ((t * (d - c)) • EuclideanSpace.single 3 1), ?_, ?_, ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    exact contDiff_snd.add ((contDiff_fst.mul contDiff_const).smul contDiff_const)
  · ext x : 1
    simp [translate_apply]
  · funext a
    ext i
    fin_cases i <;> simp [translate_apply, flatSphere_apply]

/-- The reflection of `ℝ³` in the plane `x₀ = 0`. -/
def flip₃ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 3) (1 : ℝ)})ᗮ.reflection

/-- The reflection of `ℝ⁴` in the hyperplane `x_i = 0`. -/
def flip₄ (i : Fin 4) : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (Submodule.span ℝ {EuclideanSpace.single i (1 : ℝ)})ᗮ.reflection

/-- A coordinate reflection changes the sign of one coordinate. -/
theorem reflection_single_apply {n : ℕ} (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    (Submodule.span ℝ {EuclideanSpace.single i (1 : ℝ)})ᗮ.reflection x j =
      if j = i then -x j else x j := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  split_ifs with h
  · subst h
    simp [EuclideanSpace.inner_single_left]
    ring
  · simp [EuclideanSpace.inner_single_left, h]

/-- A coordinate reflection of `ℝ⁴` has determinant `-1`. -/
theorem det_flip₄ (i : Fin 4) :
    LinearMap.det ((flip₄ i).toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = -1 := by
  have h1 := (Submodule.span ℝ {EuclideanSpace.single i (1 : ℝ)})ᗮ.det_reflection
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp), pow_one] at h1
  exact h1

/-- A reflection does not preserve the orientation of `ℝ⁴`. -/
theorem not_isOrientationPreserving_flip :
    ¬ IsOrientationPreserving (fun x : EuclideanSpace ℝ (Fin 4) =>
      (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 4) (1 : ℝ)})ᗮ.reflection x) := fun h => by
  have e : fderiv ℝ (⇑(flip₄ 0).toContinuousLinearEquiv) 0 =
      ((flip₄ 0).toContinuousLinearEquiv : _ →L[ℝ] _) := ContinuousLinearEquiv.fderiv _
  have h0 := h 0
  change 0 < (fderiv ℝ (⇑(flip₄ 0).toContinuousLinearEquiv) 0).det at h0
  rw [e] at h0
  have d : LinearMap.det ((flip₄ 0).toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = -1 := det_flip₄ 0
  exact absurd (h0.trans_eq d) (by norm_num)

/-- The reflection of the sphere in the plane `x₀ = 0`. -/
def sphereFlip : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toEquiv := sphereEquiv flip₃
  contMDiff_toFun := (contMDiff_sphereEquiv flip₃).of_le le_top
  contMDiff_invFun := (contMDiff_sphereEquiv flip₃.symm).of_le le_top

/-- The reflection of the sphere is the restriction of the reflection of `ℝ³`. -/
theorem coe_sphereFlip (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (sphereFlip a : EuclideanSpace ℝ (Fin 3)) = flip₃ a := rfl

/-- The round sphere is invertible: the reflections in `x₀` and `x₃` together preserve the
orientation of `ℝ⁴` and reverse that of the sphere. -/
theorem flatSphere_isInvertible : (flatSphere 0).IsInvertible := by
  refine ⟨((flip₄ 0).trans (flip₄ 3)).toContinuousLinearEquiv.toDiffeomorph,
    sphereFlip, fun x => ?_, ?_, ?_⟩
  · rw [show (⇑((flip₄ 0).trans (flip₄ 3)).toContinuousLinearEquiv.toDiffeomorph :
      EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) =
      ⇑((flip₄ 0).trans (flip₄ 3)).toContinuousLinearEquiv from rfl,
      ContinuousLinearEquiv.fderiv]
    show 0 < LinearMap.det
      (((flip₄ 3).toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).comp
        ((flip₄ 0).toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)))
    rw [LinearMap.det_comp, det_flip₄, det_flip₄]
    norm_num
  · exact sphereOrientation_reverses_reflection 2 (EuclideanSpace.single 0 1) (by simp)
  · funext a
    ext j
    fin_cases j <;>
      simp [reverse_toFun, flatSphere_apply, coe_sphereFlip, flip₃, flip₄, reflection_single_apply]

/-- Moving a surface-knot upwards gives an ambient isotopic surface-knot. -/
theorem raised_ambientIsotopic :
    ∀ K K' : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      K.toFun = (fun a => !₂[a.1 0, a.1 1, a.1 2, 0]) →
      K'.toFun = (fun a => !₂[a.1 0, a.1 1, a.1 2, 1]) → K'.orientation = K.orientation →
        K.AmbientIsotopic K' := by
  intro K K' h h' ho
  refine ⟨Diffeomorph.refl _ _ _, ?_, inferInstance, inferInstance,
    fun t => translate (t • EuclideanSpace.single 3 1), ?_, ?_, ?_⟩
  · rw [ho]
    exact Orientation.preserves_id_self _
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    exact contDiff_snd.add (contDiff_fst.smul contDiff_const)
  · ext x : 1
    simp [translate_apply]
  · funext a
    ext i
    fin_cases i <;> simp [translate_apply, h, h']

/-- Whatever parametrizes the round sphere with its outward orientation is invertible. -/
theorem round_isInvertible :
    ∀ K : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      K.toFun = (fun a => !₂[a.1 0, a.1 1, a.1 2, 0]) → K.orientation = sphereOrientation 2 →
        K.IsInvertible := by
  intro K hf ho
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
  rw [hK]
  exact flatSphere_isInvertible

open TwistSpun RoundedRectangle Quandle in
/-- Some sphere is not invertible: the model of the 2-twist-spun trefoil and its reverse have
different state sums. -/
theorem exists_not_isInvertible :
    ∃ K : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), ¬ K.IsInvertible := by
  have : Finite (Quandle.Dihedral 3) := inferInstanceAs (Finite (ZMod 3))
  have : Nonempty (Quandle.Dihedral 3) := inferInstanceAs (Nonempty (ZMod 3))
  let c : TwistSpinArc :=
    { knot := rectangleKnot 0 0
      arc_pos := rectangle_pos 0 le_rfl
      closing_neg := rectangle_neg 0 le_rfl
      vertical := rectangle_vertical 0 0
      mem_ball := rectangle_mem_ball (by norm_num) 0
      not_mem_ball := rectangle_not_mem_ball 0 0
      planar := rectangle_planar 0 0
      pole_neg := rectangle_pole_neg 0 0
      pole_pos := rectangle_pole_pos 0 0
      axial := rectangle_axial 0 0 }
  obtain ⟨γ, hγ⟩ := exists_isProfile c (σ := 1) (one_pow 2)
  set P := modelCoordinates
  let G := hγ.isSpinProfile.spunKnot (Manifold.sphereOrientation 2)
  let L : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    { orientation := Manifold.sphereOrientation 2
      toFun := fun u => P (G.toFun u)
      contMDiff := P.contDiff.contMDiff.comp G.contMDiff
      injective := P.injective.comp G.injective
      mfderiv_injective := fun a => by
        rw [show (fun u => P (G.toFun u)) = ⇑P ∘ G.toFun from rfl,
          mfderiv_comp a (P.differentiableAt.mdifferentiableAt)
            (G.contMDiff.mdifferentiable (by simp) a), mfderiv_eq_fderiv, P.fderiv]
        exact P.injective.comp (G.mfderiv_injective a) }
  have h₁ : IsModel L 1 := ⟨Or.inl rfl, by simp [L, signedOrientation],
    IsProfile.toFun_sheetPoint L hγ rfl, hγ.outer L rfl⟩
  have h₂ : IsModel L.reverse (-1) :=
    ⟨Or.inr rfl, by simp [L, signedOrientation, SurfaceKnot.reverse],
      IsProfile.toFun_sheetPoint L.reverse hγ rfl, hγ.outer L.reverse rfl⟩
  refine ⟨L, fun hinv => ?_⟩
  have hplus := h₁.stateSum_eq (pos := true) (by simp)
  have hminus := h₂.stateSum_eq (pos := false) (by simp)
  simp only [if_true, Bool.false_eq_true, if_false] at hplus hminus
  obtain ⟨h, g, hh, hg, hhg⟩ := hinv
  obtain ⟨F, hF, hFs, hF0, hF1⟩ := Surface.Plane.exists_smooth_isotopy_refl h.toHomeomorph
    (contMDiff_iff_contDiff.1 h.contMDiff) (contMDiff_iff_contDiff.1 h.symm.contMDiff) hh
  let ψ : ℝ → EuclideanSpace ℝ (Fin 4) ≃ₘ⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4) := fun t =>
    { toEquiv := (F (1 - t)).toEquiv
      contMDiff_toFun := (hF (1 - t)).1.contMDiff
      contMDiff_invFun := (hF (1 - t)).2.1.contMDiff }
  have hψ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) => ψ p.1 p.2 :=
    hFs.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  have h0 : ψ 0 = Diffeomorph.refl (𝓡 4) _ ∞ := by
    ext x : 1
    show F (1 - 0) x = x
    rw [sub_zero, hF1]
    rfl
  have hend : ψ 1 ∘ L.toFun = L.reverse.toFun ∘ g := by
    rw [← hhg]
    funext a
    show F (1 - 1) (L.toFun a) = h (L.toFun a)
    rw [sub_self, hF0]
    rfl
  have hθ := DihedralCocycleSanity.isThreeCocycle
  have heq := stateSum_eq_of_moving hψ hθ h0 hg hend
    h₁.hasGenericProjection h₂.hasGenericProjection
  rw [hplus, hminus] at heq
  have h1 := congrArg (fun f : MonoidAlgebra ℤ (Multiplicative (ZMod 3)) =>
    f.coeff (Multiplicative.ofAdd (1 : ZMod 3))) heq
  simp [show Multiplicative.ofAdd (1 : ZMod 3) ^ 2 ≠ Multiplicative.ofAdd (1 : ZMod 3) by decide]
    at h1

/-- Some sphere is not ambient isotopic to the same sphere with the opposite orientation. -/
theorem exists_not_ambientIsotopic_reverse :
    ∃ K : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ¬ K.AmbientIsotopic K.reverse :=
  exists_not_isInvertible.imp fun K hK h => hK (equivalent_of_ambientIsotopic K K.reverse h)

end BasicSanity

end SurfaceKnot

end
